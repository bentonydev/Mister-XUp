#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Telegram Uploader Pro — Backend completo em Pyrogram (master.py)
Compatível com static/index.html e static/style.css.
Otimizado para baixo uso de RAM, partições secundárias (NTFS/exFAT) e envio em lotes de 100 no Organizar.
"""

import asyncio
import gc
import html as _html
import inspect
import json
import logging
import os
import re
import secrets
import shutil
import sqlite3
import subprocess
import time
import unicodedata
from pathlib import Path
from typing import Dict, List, Optional, Tuple

from aiohttp import web
from PIL import Image
from pyrogram import Client, enums
from pyrogram.errors import (
    FloodWait,
    PasswordHashInvalid,
    SessionPasswordNeeded,
)
from pyrogram.raw.functions.account import UpdateStatus
from pyrogram.raw.functions.channels import (
    CreateChannel,
    EditAdmin,
    InviteToChannel,
    ToggleForum,
)
from pyrogram.raw.functions.messages import MigrateChat
from pyrogram.raw.types import ChatAdminRights

try:
    from pyrogram.raw.functions.messages import CreateForumTopic, GetForumTopics
except ImportError:
    from pyrogram.raw.functions.channels import CreateForumTopic, GetForumTopics

# ======================== CONFIGURAÇÃO GLOBAL ========================

BASE_DIR = Path(__file__).resolve().parent
STATIC_DIR = BASE_DIR / "static"
SESSIONS_DIR = BASE_DIR / "sessoes" / "pyrogram"
TEMP_DIR = BASE_DIR / "temp_uploader"
CONFIG_FILE = BASE_DIR / "config.json"
LOG_FILE = BASE_DIR / "erros.log"

# Mantém o SQLite na pasta pessoal (ext4) para evitar travamentos/locks em NTFS/exFAT
DB_FILE = Path.home() / ".tg_uploader_progresso.db"

SESSIONS_DIR.mkdir(parents=True, exist_ok=True)
TEMP_DIR.mkdir(parents=True, exist_ok=True)

VIDEO_EXTS = {".mp4", ".mkv", ".mov", ".avi", ".webm", ".m4v", ".ts", ".flv", ".wmv"}
PDF_EXTS = {".pdf"}
IMAGE_EXTS = {".jpg", ".jpeg", ".png", ".webp", ".gif", ".bmp"}

LOTE_ENCAMINHAMENTO_ORG = 100
LIMITE_NOVAS_MENSAGENS_ORG: Optional[int] = None

FORUM_USES_PEER = "peer" in inspect.signature(GetForumTopics.__init__).parameters
CREATE_TOPIC_SIG_PARAMS = inspect.signature(CreateForumTopic.__init__).parameters
CREATE_TOPIC_USES_PEER = "peer" in CREATE_TOPIC_SIG_PARAMS
CREATE_TOPIC_NEEDS_RANDOM_ID = "random_id" in CREATE_TOPIC_SIG_PARAMS

CHANNEL_LIKE_TYPES = tuple(
    t
    for t in (
        getattr(enums.ChatType, "CHANNEL", None),
        getattr(enums.ChatType, "SUPERGROUP", None),
        getattr(enums.ChatType, "FORUM", None),
    )
    if t is not None
)

SPEED_PROFILES = {
    "seguro": {"connections": 2, "delay": 2.2, "batch": 12, "batch_pause": 6.0},
    "equilibrado": {"connections": 4, "delay": 1.0, "batch": 25, "batch_pause": 4.0},
    "turbo": {"connections": 6, "delay": 0.4, "batch": 45, "batch_pause": 3.0},
}

DEFAULT_PRESETS = [
    {
        "id": "didatico_modular",
        "nome": "Didático Modular",
        "enviar_nome_subpasta_antes": True,
        "pasta_icon": "📂",
        "pasta_template": "{icon} **{pasta}**\n━━━━━━━━━━━━━━━",
        "pasta_block_format": "none",
        "usar_figurinha_invisivel": True,
        "figurinha_posicao": "antes",
        "sticker_modo": "auto",
        "sticker_altura": 120,
        "sticker_ref": "",
        "video_icon": "🎬",
        "video_template": "{icon} **{indice:02d} — {nome}**\n⏱ {duracao} • 📐 {resolucao}",
        "video_block_format": "none",
        "pdf_icon": "📄",
        "pdf_template": "{icon} **{indice:02d} — {nome}** (PDF • {tamanho})",
        "pdf_block_format": "none",
        "outros_icon": "📎",
        "outros_template": "{icon} **{nome}** ({tamanho})",
        "outros_block_format": "none",
    },
    {
        "id": "limpo_minimalista",
        "nome": "Limpo Minimalista",
        "enviar_nome_subpasta_antes": True,
        "pasta_icon": "▸",
        "pasta_template": "{icon} **{pasta}**",
        "pasta_block_format": "none",
        "usar_figurinha_invisivel": False,
        "figurinha_posicao": "antes",
        "sticker_modo": "auto",
        "sticker_altura": 100,
        "sticker_ref": "",
        "video_icon": "▶",
        "video_template": "{icon} {nome}",
        "video_block_format": "none",
        "pdf_icon": "📑",
        "pdf_template": "{icon} {nome}",
        "pdf_block_format": "none",
        "outros_icon": "📎",
        "outros_template": "{icon} {nome}",
        "outros_block_format": "none",
    },
]

logging.basicConfig(
    filename=str(LOG_FILE),
    level=logging.WARNING,
    format="%(asctime)s [%(levelname)s] %(message)s",
)

# ======================== UTILITÁRIOS ========================


class _NamedBinaryStream:
    """Wrapper de arquivo binário com .name gravável sem mutar _io.BufferedReader."""

    def __init__(self, fp, name: str):
        self._fp = fp
        self._name = str(name)

    @property
    def name(self) -> str:
        return self._name

    @name.setter
    def name(self, value: str):
        self._name = str(value)

    def read(self, size: int = -1):
        return self._fp.read(size)

    def seek(self, offset: int, whence: int = 0):
        return self._fp.seek(offset, whence)

    def tell(self):
        return self._fp.tell()

    def readable(self):
        return True

    def seekable(self):
        return self._fp.seekable()

    def close(self):
        return self._fp.close()

    def __enter__(self):
        self._fp.__enter__()
        return self

    def __exit__(self, exc_type, exc_val, exc_tb):
        return self._fp.__exit__(exc_type, exc_val, exc_tb)


def natural_sort_key(texto: str):
    return [
        int(tok) if tok.isdigit() else tok.lower()
        for tok in re.split(r"(\d+)", str(texto or ""))
    ]


def formatar_tamanho(n_bytes: int) -> str:
    valor = float(max(0, int(n_bytes or 0)))
    for unidade in ("B", "KB", "MB", "GB", "TB"):
        if valor < 1024.0 or unidade == "TB":
            return f"{valor:.2f} {unidade}"
        valor /= 1024.0
    return f"{valor:.2f} TB"


def formatar_duracao(segundos: float) -> str:
    s = max(0, int(round(segundos or 0)))
    h, resto = divmod(s, 3600)
    m, seg = divmod(resto, 60)
    return f"{h:02d}:{m:02d}:{seg:02d}" if h else f"{m:02d}:{seg:02d}"


def _texto_canonico(texto: str) -> str:
    decomp = unicodedata.normalize("NFKD", texto or "")
    sem_acentos = "".join(ch for ch in decomp if not unicodedata.combining(ch))
    return re.sub(r"[^a-z0-9]+", " ", sem_acentos.lower()).strip()


def _normalizar_nome_arquivo(nome: str) -> Tuple[str, str, str]:
    limpo = (nome or "").strip()
    limpo = re.sub(r"^reproc_\d+_", "", limpo, flags=re.IGNORECASE)
    limpo = re.sub(r"\.part\d+$", "", limpo, flags=re.IGNORECASE)
    p = Path(limpo)
    return limpo.lower(), p.stem.strip().lower(), _texto_canonico(p.stem)


def _categoria_ext(ext: str) -> str:
    ext = (ext or "").lower()
    if ext in VIDEO_EXTS:
        return "video"
    if ext in PDF_EXTS:
        return "pdf"
    if ext in IMAGE_EXTS:
        return "image"
    return "other"


def eh_pdf_ou_mp4_path(caminho: str) -> bool:
    return Path(caminho or "").suffix.lower() in {".pdf", ".mp4"}


def _extrair_info_midia_pyro(msg) -> Optional[dict]:
    if not msg or getattr(msg, "sticker", None):
        return None
    for attr in ("video", "document", "audio", "photo", "animation", "voice", "video_note"):
        media_obj = getattr(msg, attr, None)
        if media_obj:
            file_name = getattr(media_obj, "file_name", None)
            file_size = int(getattr(media_obj, "file_size", 0) or 0)
            mime_type = (getattr(media_obj, "mime_type", "") or "").lower()
            ext = Path(file_name).suffix.lower() if file_name else ""
            if not ext:
                if attr == "photo":
                    ext = ".jpg"
                elif attr == "video" or mime_type == "video/mp4":
                    ext = ".mp4"
                elif mime_type == "application/pdf":
                    ext = ".pdf"
            return {
                "kind": attr,
                "name": file_name,
                "size": file_size,
                "mime": mime_type,
                "ext": ext,
            }
    return None


def eh_pdf_ou_mp4_msg(msg) -> bool:
    info = _extrair_info_midia_pyro(msg)
    if not info:
        return False
    return info["ext"] in {".pdf", ".mp4"} or info["mime"] in {
        "application/pdf",
        "video/mp4",
    }


def _aplicar_bloco_html(texto: str, fmt: str = "none") -> str:
    txt = re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", texto or "")
    if not txt or not fmt or fmt == "none":
        return txt
    if fmt == "blockquote-expandable":
        return f"<blockquote expandable>{txt}</blockquote>"
    return f"<{fmt}>{txt}</{fmt}>"


def _render_template_html(template: str, variaveis: dict, block_fmt: str = "none") -> str:
    def _sub(match):
        chave = match.group(1)
        espec = match.group(2)
        val = variaveis.get(chave, match.group(0))
        if espec:
            try:
                return format(val, espec)
            except Exception:
                return str(val)
        return str(val)

    preenchido = re.sub(r"\{(\w+)(?::([^}]+))?\}", _sub, template or "")
    return _aplicar_bloco_html(preenchido, block_fmt)


def detectar_encoder() -> str:
    if not shutil.which("ffmpeg"):
        return "Sem FFmpeg"
    try:
        out = subprocess.check_output(
            ["ffmpeg", "-hide_banner", "-encoders"],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=5,
        )
        if "h264_nvenc" in out:
            return "NVENC (GPU)"
        return "CPU (FFmpeg)"
    except Exception:
        return "FFmpeg"


def limpar_temporarios():
    for item in TEMP_DIR.glob("*"):
        try:
            if item.is_file():
                item.unlink()
        except Exception:
            pass


def criar_status_limpo(phase: str = "idle") -> dict:
    return {
        "running": False,
        "current_file": "",
        "phase": phase,
        "file_pct": 0.0,
        "speed_mb": 0.0,
        "done": 0,
        "skipped": 0,
        "failed": 0,
        "total": 0,
    }


def _link_mensagem(chat_obj, msg_id: int) -> str:
    uname = getattr(chat_obj, "username", None)
    if uname:
        return f"https://t.me/{uname}/{msg_id}"
    cid = str(getattr(chat_obj, "id", 0))
    if cid.startswith("-100"):
        cid = cid[4:]
    elif cid.startswith("-"):
        cid = cid[1:]
    return f"https://t.me/c/{cid}/{msg_id}"


def _thread_kwargs(method, topic_id: Optional[int]) -> dict:
    if topic_id is None:
        return {}
    tid = int(topic_id)
    if tid <= 0:
        return {}
    sig = inspect.signature(method).parameters
    if "message_thread_id" in sig:
        return {"message_thread_id": tid}
    if "reply_to_message_id" in sig:
        return {"reply_to_message_id": tid}
    return {}


def _chat_id_from_raw(raw_chat) -> int:
    cid = int(getattr(raw_chat, "id", 0))
    cls_name = type(raw_chat).__name__.lower()
    if "channel" in cls_name:
        return int(f"-100{cid}")
    return -cid if cid > 0 else cid


def _build_pyro_client(
    session_name: str,
    api_id: int,
    api_hash: str,
    bot_token: Optional[str] = None,
    parallel_conns: int = 2,
    in_memory: bool = False,
) -> Client:
    kwargs = {
        "name": session_name,
        "api_id": int(api_id),
        "api_hash": str(api_hash),
        "workdir": str(SESSIONS_DIR),
        "no_updates": True,
        "in_memory": in_memory,
    }
    if bot_token:
        kwargs["bot_token"] = str(bot_token)
    return Client(**kwargs)


async def _garantir_me_pyro(client: Client):
    if not getattr(client, "is_connected", False):
        await asyncio.wait_for(client.start(), timeout=20.0)
    if getattr(client, "me", None) is None:
        try:
            await asyncio.wait_for(client.get_me(), timeout=10.0)
        except Exception:
            pass


# ======================== CONFIGURAÇÃO JSON ========================


def carregar_config() -> dict:
    padrao = {
        "api_id": "",
        "api_hash": "",
        "session_name": "conta_principal",
        "ghost_mode": True,
        "use_progress_db": True,
        "enable_tables": True,
        "enable_topics": True,
        "tag_style": "letras000",
        "tag_prefix": "AA",
        "pin_general_table": True,
        "tag_blockquote": True,
        "active_preset_id": DEFAULT_PRESETS[0]["id"],
        "presets": json.loads(json.dumps(DEFAULT_PRESETS)),
        "bots": [],
    }
    if CONFIG_FILE.is_file():
        try:
            dados = json.loads(CONFIG_FILE.read_text(encoding="utf-8"))
            padrao.update(dados)
        except Exception:
            pass
    if not padrao.get("presets"):
        padrao["presets"] = json.loads(json.dumps(DEFAULT_PRESETS))
        padrao["active_preset_id"] = DEFAULT_PRESETS[0]["id"]
    return padrao


def salvar_config(cfg: dict):
    tmp = CONFIG_FILE.with_suffix(".tmp")
    tmp.write_text(json.dumps(cfg, indent=2, ensure_ascii=False), encoding="utf-8")
    tmp.replace(CONFIG_FILE)


# ======================== BANCO DE PROGRESSO (SQLITE) ========================


class ProgressDB:
    def __init__(self, db_path: Path):
        self.db_path = Path(db_path)
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self.conn = sqlite3.connect(str(self.db_path), timeout=15.0)
        self.conn.row_factory = sqlite3.Row
        self.conn.execute("PRAGMA busy_timeout = 15000;")
        self.conn.execute("PRAGMA journal_mode = DELETE;")
        self.conn.execute("PRAGMA synchronous = NORMAL;")
        self.conn.execute("PRAGMA temp_store = MEMORY;")
        self._init_schema()

    def _init_schema(self):
        self.conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS uploads (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                dest_id INTEGER NOT NULL,
                rel_path TEXT NOT NULL,
                file_size INTEGER DEFAULT 0,
                msg_id INTEGER DEFAULT 0,
                topic_id INTEGER,
                module_key TEXT DEFAULT '',
                module_title TEXT DEFAULT '',
                lesson_tag TEXT DEFAULT '',
                seq_order INTEGER DEFAULT 0,
                created_at REAL DEFAULT 0,
                UNIQUE(dest_id, rel_path)
            );
            CREATE TABLE IF NOT EXISTS topics (
                dest_id INTEGER NOT NULL,
                topic_name TEXT NOT NULL,
                topic_id INTEGER NOT NULL,
                PRIMARY KEY(dest_id, topic_name)
            );
            CREATE INDEX IF NOT EXISTS idx_uploads_dest ON uploads(dest_id);
            """
        )
        self.conn.commit()

    def ja_enviado(self, dest_id: int, rel_path: str) -> Optional[dict]:
        row = self.conn.execute(
            "SELECT * FROM uploads WHERE dest_id = ? AND rel_path = ?",
            (int(dest_id), rel_path),
        ).fetchone()
        return dict(row) if row else None

    def registrar_upload(
        self,
        dest_id: int,
        rel_path: str,
        file_size: int,
        msg_id: int,
        topic_id: Optional[int],
        module_key: str,
        module_title: str,
        lesson_tag: str,
        seq_order: int,
        commit: bool = True,
    ):
        self.conn.execute(
            """
            INSERT INTO uploads (
                dest_id, rel_path, file_size, msg_id, topic_id,
                module_key, module_title, lesson_tag, seq_order, created_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(dest_id, rel_path) DO UPDATE SET
                file_size = excluded.file_size,
                msg_id = excluded.msg_id,
                topic_id = excluded.topic_id,
                module_key = excluded.module_key,
                module_title = excluded.module_title,
                lesson_tag = excluded.lesson_tag,
                seq_order = excluded.seq_order
            """,
            (
                int(dest_id),
                rel_path,
                int(file_size or 0),
                int(msg_id or 0),
                topic_id,
                module_key or "",
                module_title or "",
                lesson_tag or "",
                int(seq_order),
                time.time(),
            ),
        )
        if commit:
            self.conn.commit()

    def registrar_lote(self, registros: List[tuple]):
        if not registros:
            return
        self.conn.executemany(
            """
            INSERT INTO uploads (
                dest_id, rel_path, file_size, msg_id, topic_id,
                module_key, module_title, lesson_tag, seq_order, created_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
            ON CONFLICT(dest_id, rel_path) DO UPDATE SET
                file_size = excluded.file_size,
                msg_id = excluded.msg_id,
                topic_id = excluded.topic_id,
                module_key = excluded.module_key,
                module_title = excluded.module_title,
                lesson_tag = excluded.lesson_tag,
                seq_order = excluded.seq_order
            """,
            registros,
        )
        self.conn.commit()

    def obter_topico(self, dest_id: int, topic_name: str) -> Optional[int]:
        row = self.conn.execute(
            "SELECT topic_id FROM topics WHERE dest_id = ? AND lower(topic_name) = lower(?)",
            (int(dest_id), topic_name),
        ).fetchone()
        return int(row["topic_id"]) if row else None

    def salvar_topico(self, dest_id: int, topic_name: str, topic_id: int):
        self.conn.execute(
            """
            INSERT INTO topics (dest_id, topic_name, topic_id)
            VALUES (?, ?, ?)
            ON CONFLICT(dest_id, topic_name) DO UPDATE SET topic_id = excluded.topic_id
            """,
            (int(dest_id), topic_name, int(topic_id)),
        )
        self.conn.commit()

    def listar_uploads_por_destino(self, dest_id: int) -> List[dict]:
        rows = self.conn.execute(
            "SELECT * FROM uploads WHERE dest_id = ? ORDER BY seq_order ASC, msg_id ASC",
            (int(dest_id),),
        ).fetchall()
        return [dict(r) for r in rows]

    def stats(self) -> dict:
        u = self.conn.execute("SELECT COUNT(*) FROM uploads").fetchone()[0]
        t = self.conn.execute("SELECT COUNT(*) FROM topics").fetchone()[0]
        return {"uploads": int(u), "topics": int(t)}

    def limpar(self):
        self.conn.execute("DELETE FROM uploads")
        self.conn.execute("DELETE FROM topics")
        self.conn.commit()

    def close(self):
        try:
            self.conn.close()
        except Exception:
            pass


# ======================== MODO FANTASMA & ANTI-BAN ========================


class GhostManager:
    def __init__(self, client: Client, enabled: bool = True):
        self.client = client
        self.enabled = enabled
        self._last_ts = 0.0

    async def forcar_offline(self):
        if not self.enabled or not getattr(self.client, "is_connected", False):
            return
        agora = time.monotonic()
        if agora - self._last_ts < 4.0:
            return
        self._last_ts = agora
        try:
            await asyncio.wait_for(self.client.invoke(UpdateStatus(offline=True)), timeout=4.0)
        except Exception:
            pass


class AntiBanManager:
    def __init__(self, profile: dict, log_fn, cancel_event: asyncio.Event):
        self.delay = float(profile.get("delay", 1.0))
        self.batch = int(profile.get("batch", 25))
        self.batch_pause = float(profile.get("batch_pause", 4.0))
        self.log = log_fn
        self.cancel_event = cancel_event
        self.contador = 0

    async def aguardar(self):
        self.contador += 1
        espera = self.batch_pause if (self.contador % self.batch == 0) else self.delay
        if espera <= 0:
            return
        fim = time.monotonic() + espera
        while time.monotonic() < fim:
            if self.cancel_event.is_set():
                raise asyncio.CancelledError()
            await asyncio.sleep(min(0.25, max(0.0, fim - time.monotonic())))


# ======================== POOL DE ENVIO PYROGRAM ========================


class PyrogramWorkerPool:
    """
    Gerencia trabalhadores Pyrogram (bots em rotação + conta principal)
    com fallback automático para a conta principal caso algum bot falhe.
    """

    def __init__(self, workers: List[dict]):
        self.workers = workers
        self.bot_workers = [w for w in workers if w["is_bot"]]
        self.user_worker = next(w for w in workers if not w["is_bot"])
        self._rot_idx = 0

    def escolher_worker(self, file_size: int, limite_bot_bytes: int) -> dict:
        if self.bot_workers and file_size <= limite_bot_bytes:
            w = self.bot_workers[self._rot_idx % len(self.bot_workers)]
            self._rot_idx += 1
            return w
        return self.user_worker


# ======================== METADADOS DE VÍDEO, THUMB & FIGURINHA ========================


def inspecionar_video(caminho: Path) -> dict:
    info = {"duration": 0, "width": 0, "height": 0}
    if not shutil.which("ffprobe"):
        return info
    try:
        out = subprocess.check_output(
            [
                "ffprobe",
                "-v",
                "error",
                "-select_streams",
                "v:0",
                "-show_entries",
                "stream=width,height:format=duration",
                "-of",
                "json",
                str(caminho),
            ],
            stderr=subprocess.DEVNULL,
            text=True,
            timeout=10,
        )
        data = json.loads(out)
        streams = data.get("streams") or []
        if streams:
            info["width"] = int(streams[0].get("width") or 0)
            info["height"] = int(streams[0].get("height") or 0)
        fmt = data.get("format") or {}
        if fmt.get("duration"):
            info["duration"] = int(float(fmt["duration"]))
    except Exception:
        pass
    return info


def _imagem_valida(caminho: Optional[Path]) -> bool:
    if not caminho or not caminho.is_file() or caminho.stat().st_size <= 0:
        return False
    try:
        with Image.open(caminho) as im:
            im.verify()
        return True
    except Exception:
        return False


def extrair_frame_video(video_path: Path, segundo: int, destino: Path) -> Optional[Path]:
    if not shutil.which("ffmpeg"):
        return None
    try:
        subprocess.run(
            [
                "ffmpeg",
                "-y",
                "-ss",
                str(max(0, int(segundo))),
                "-i",
                str(video_path),
                "-frames:v",
                "1",
                "-vf",
                "scale='min(320,iw)':-1",
                "-q:v",
                "4",
                str(destino),
            ],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=15,
            check=False,
        )
        return destino if _imagem_valida(destino) else None
    except Exception:
        return None


def preparar_imagem_thumb(origem: Path, destino: Path) -> Optional[Path]:
    try:
        with Image.open(origem) as im:
            im = im.convert("RGB")
            im.thumbnail((320, 320))
            im.save(destino, "JPEG", quality=85)
        return destino if _imagem_valida(destino) else None
    except Exception:
        return None


def gerar_figurinha_invisivel(altura: int = 120) -> Path:
    alt = max(32, min(512, int(altura or 120)))
    destino = TEMP_DIR / f"invisible_sticker_{alt}.webp"
    if not destino.is_file():
        img = Image.new("RGBA", (512, alt), (0, 0, 0, 0))
        img.save(destino, "WEBP", lossless=True)
    return destino


async def _preparar_thumb_fixa(params: dict) -> dict:
    modo = params.get("thumb_mode", "video_auto")
    segundo = int(params.get("thumb_second", 5) or 5)
    raw_path = (params.get("thumb_path") or "").strip().strip('"')
    fixed_path: Optional[Path] = None

    if modo == "imagem" and raw_path:
        p = Path(raw_path).expanduser()
        if p.is_file():
            fixed_path = await asyncio.to_thread(
                preparar_imagem_thumb, p, TEMP_DIR / "fixed_thumb.jpg"
            )
    elif modo == "video_fixo" and raw_path:
        p = Path(raw_path).expanduser()
        if p.is_file():
            fixed_path = await asyncio.to_thread(
                extrair_frame_video, p, segundo, TEMP_DIR / "fixed_video_thumb.jpg"
            )

    return {"mode": modo, "second": segundo, "fixed_path": fixed_path}


# ======================== ESTADO DA APLICAÇÃO ========================


class AppState:
    def __init__(self):
        self.cfg = carregar_config()
        self.encoder = detectar_encoder()
        self.tokens: set = set()
        self.ws_clients: set = set()
        self._bg_tasks: set = set()
        self.logs: List[dict] = []
        self.user_client: Optional[Client] = None
        self.pending_auth_client: Optional[Client] = None
        self.pending_phone: str = ""
        self.pending_phone_code_hash: str = ""
        self.ghost: Optional[GhostManager] = None
        self.account_info: Optional[dict] = None
        self.upload_task: Optional[asyncio.Task] = None
        self.cancel_event = asyncio.Event()
        self.active_run_id = 0
        self.upload_status = criar_status_limpo("idle")
        self._last_status_emit = 0.0

    def _schedule_bg(self, coro):
        try:
            loop = asyncio.get_running_loop()
        except RuntimeError:
            coro.close()
            return
        task = loop.create_task(coro)
        self._bg_tasks.add(task)
        task.add_done_callback(self._bg_tasks.discard)

    def emit(self, ev_type: str, data, force: bool = False):
        if ev_type == "status" and not force:
            agora = time.monotonic()
            if agora - self._last_status_emit < 0.25:
                return
            self._last_status_emit = agora
        if not self.ws_clients:
            return
        payload = json.dumps({"type": ev_type, "data": data}, ensure_ascii=False)
        for ws in list(self.ws_clients):
            if ws.closed:
                self.ws_clients.discard(ws)
                continue
            self._schedule_bg(self._safe_ws_send(ws, payload))

    async def _safe_ws_send(self, ws: web.WebSocketResponse, payload: str):
        try:
            await ws.send_str(payload)
        except Exception:
            self.ws_clients.discard(ws)

    def log(self, msg: str, level: str = "info"):
        item = {"msg": msg, "level": level}
        self.logs.append(item)
        if len(self.logs) > 200:
            self.logs = self.logs[-150:]
        self.emit("log", item, force=True)

    async def garantir_user_client(self, parallel_conns: int = 2) -> Client:
        if self.user_client and getattr(self.user_client, "is_connected", False):
            try:
                await asyncio.wait_for(self.user_client.get_me(), timeout=10.0)
                return self.user_client
            except Exception:
                try:
                    await self.user_client.stop()
                except Exception:
                    pass
                self.user_client = None

        api_id = self.cfg.get("api_id")
        api_hash = self.cfg.get("api_hash")
        session_name = self.cfg.get("session_name") or "conta_principal"
        if not api_id or not api_hash:
            raise RuntimeError("Conta Telegram não configurada.")

        session_file = SESSIONS_DIR / f"{session_name}.session"
        if not session_file.is_file():
            raise RuntimeError(
                "Sessão Pyrogram não encontrada. Faça login novamente na aba Conta."
            )

        self.user_client = _build_pyro_client(
            session_name=session_name,
            api_id=int(api_id),
            api_hash=str(api_hash),
            parallel_conns=parallel_conns,
        )
        await asyncio.wait_for(self.user_client.start(), timeout=25.0)
        self.ghost = GhostManager(self.user_client, bool(self.cfg.get("ghost_mode", True)))
        return self.user_client

    async def atualizar_diagnostico_conta(self) -> Optional[dict]:
        client = await self.garantir_user_client()
        me = await asyncio.wait_for(client.get_me(), timeout=15.0)
        is_premium = bool(getattr(me, "is_premium", False))
        nome = " ".join(x for x in [me.first_name, me.last_name] if x).strip() or "Usuário"
        username = f"@{me.username}" if me.username else f"ID {me.id}"
        self.account_info = {
            "id": me.id,
            "nome": nome,
            "username": username,
            "is_premium": is_premium,
            "max_file_bytes": (4000 if is_premium else 2000) * 1024 * 1024,
        }
        return self.account_info


state = AppState()

# ======================== SCANNER LOCAL E TAGS ========================


def escanear_por_topicos(
    raiz: Path, modo: str = "subpastas"
) -> List[Tuple[Optional[str], List[Tuple[str, List[Path]]]]]:
    if not raiz.is_dir():
        raise FileNotFoundError(f"Pasta não encontrada: {raiz}")

    if modo == "linha_unica":
        secoes_map: Dict[str, List[Path]] = {}
        for dirpath, dirnames, filenames in os.walk(raiz):
            dirnames.sort(key=natural_sort_key)
            arqs = [
                Path(dirpath) / f
                for f in sorted(filenames, key=natural_sort_key)
                if not f.startswith(".")
            ]
            if not arqs:
                continue
            rel_dir = str(Path(dirpath).relative_to(raiz))
            sec_nome = raiz.name if rel_dir == "." else rel_dir.replace("\\", "/")
            secoes_map[sec_nome] = arqs
        secoes = sorted(secoes_map.items(), key=lambda x: natural_sort_key(x[0]))
        return [(None, secoes)] if secoes else []

    plano: List[Tuple[Optional[str], List[Tuple[str, List[Path]]]]] = []

    soltos = [
        p
        for p in sorted(raiz.iterdir(), key=lambda x: natural_sort_key(x.name))
        if p.is_file() and not p.name.startswith(".")
    ]
    if soltos:
        plano.append((None, [(raiz.name or "Geral", soltos)]))

    subdirs = [
        p
        for p in sorted(raiz.iterdir(), key=lambda x: natural_sort_key(x.name))
        if p.is_dir() and not p.name.startswith(".")
    ]
    for top_dir in subdirs:
        secoes_top: List[Tuple[str, List[Path]]] = []
        for dirpath, dirnames, filenames in os.walk(top_dir):
            dirnames.sort(key=natural_sort_key)
            arqs = [
                Path(dirpath) / f
                for f in sorted(filenames, key=natural_sort_key)
                if not f.startswith(".")
            ]
            if not arqs:
                continue
            rel_sub = str(Path(dirpath).relative_to(top_dir))
            sec_nome = (
                top_dir.name
                if rel_sub == "."
                else rel_sub.replace("\\", " / ").replace("/", " / ")
            )
            secoes_top.append((sec_nome, arqs))
        if secoes_top:
            plano.append((top_dir.name, secoes_top))

    return plano


def _gerar_tag_por_indice(
    idx: int, style: str, prefix: str, mod_idx: int = 1, aula_idx: int = 1
) -> str:
    pref = (prefix or "AA").strip().upper()
    if style == "prefixo_num":
        clean = re.sub(r"[^A-Z0-9_]", "", pref) or "A"
        return f"#{clean}{idx + 1:03d}"
    if style == "modulo_aula":
        clean = re.sub(r"[^A-Z]", "", pref)[:3] or "M"
        return f"#{clean}{mod_idx:02d}A{aula_idx:02d}"
    clean = (re.sub(r"[^A-Z]", "", pref) or "AA")[-2:].rjust(2, "A")
    base = (ord(clean[0]) - 65) * 26 + (ord(clean[1]) - 65) + idx
    bloco, resto = divmod(base, 676)
    return f"#{chr(65 + resto // 26)}{chr(65 + resto % 26)}{bloco:03d}"


def _gerar_mapa_tags(
    plano_topicos, raiz: Path, tag_style: str, tag_prefix: str
) -> Dict[str, str]:
    mapa: Dict[str, str] = {}
    global_idx = 0
    mod_idx = 0
    for _, secoes in plano_topicos:
        for _, arqs in secoes:
            mod_idx += 1
            for aula_idx, arq in enumerate(arqs, start=1):
                rel = str(arq.relative_to(raiz))
                mapa[rel] = _gerar_tag_por_indice(
                    global_idx, tag_style, tag_prefix, mod_idx, aula_idx
                )
                global_idx += 1
    return mapa


# ======================== TÓPICOS E SCANNER REMOTO ========================


async def listar_topicos_forum(user_client: Client, chat_obj) -> List[dict]:
    peer = await user_client.resolve_peer(chat_obj.id)
    kw = {"peer": peer} if FORUM_USES_PEER else {"channel": peer}
    topicos: List[dict] = []

    try:
        res = await asyncio.wait_for(
            user_client.invoke(
                GetForumTopics(
                    **kw,
                    offset_date=0,
                    offset_id=0,
                    offset_topic=0,
                    limit=100,
                )
            ),
            timeout=15.0,
        )
        for t in getattr(res, "topics", []):
            tid = getattr(t, "id", None)
            title = getattr(t, "title", None)
            if tid is not None and title:
                topicos.append({"id": int(tid), "title": str(title)})
    except Exception as e:
        logging.warning(f"Falha ao listar tópicos do fórum: {e}")

    topicos.sort(key=lambda x: (0 if x["id"] == 1 else 1, natural_sort_key(x["title"])))
    return topicos


def _gerar_random_id_topico(user_client: Client) -> int:
    if hasattr(user_client, "rnd_id") and callable(user_client.rnd_id):
        try:
            return int(user_client.rnd_id())
        except Exception:
            pass
    return int(secrets.randbits(63)) or 1


async def obter_ou_criar_topico(
    user_client: Client,
    chat_obj,
    dest_id: int,
    nome_topico: Optional[str],
    db: Optional[ProgressDB],
    cache_topicos: Dict[str, int],
    forcar_forum: bool = False,
) -> Optional[int]:
    if not getattr(chat_obj, "is_forum", False) and not forcar_forum:
        return None
    if not nome_topico:
        return 1

    chave = _texto_canonico(nome_topico)
    if chave in cache_topicos:
        return cache_topicos[chave]

    if db:
        salvo = db.obter_topico(dest_id, nome_topico)
        if salvo:
            cache_topicos[chave] = salvo
            return salvo

    existentes = await listar_topicos_forum(user_client, chat_obj)
    for t in existentes:
        tk = _texto_canonico(t["title"])
        cache_topicos[tk] = t["id"]
        if tk == chave:
            if db:
                db.salvar_topico(dest_id, nome_topico, t["id"])
            return t["id"]

    peer = await user_client.resolve_peer(chat_obj.id)
    kw = {"peer": peer} if CREATE_TOPIC_USES_PEER else {"channel": peer}
    if CREATE_TOPIC_NEEDS_RANDOM_ID:
        kw["random_id"] = _gerar_random_id_topico(user_client)
    res = await user_client.invoke(CreateForumTopic(**kw, title=nome_topico[:128]))

    novo_id = None
    for upd in getattr(res, "updates", []):
        msg = getattr(upd, "message", None)
        if msg and getattr(msg, "id", None):
            novo_id = int(msg.id)
            break
    if novo_id is None:
        for t in await listar_topicos_forum(user_client, chat_obj):
            if _texto_canonico(t["title"]) == chave:
                novo_id = t["id"]
                break

    if novo_id:
        cache_topicos[chave] = novo_id
        if db:
            db.salvar_topico(dest_id, nome_topico, novo_id)
        state.log(f"Tópico criado no Fórum: '{nome_topico}' (ID {novo_id})", "ok")
        return novo_id

    state.log(
        f"Aviso: não foi possível obter ID do tópico '{nome_topico}'; enviando no Geral.",
        "warn",
    )
    return 1


async def escanear_arquivos_no_destino(
    user_client: Client,
    dest_id: int,
    raiz: Path,
    modo: str,
    max_messages: Optional[int] = None,
) -> dict:
    chat_obj = await user_client.get_chat(dest_id)
    eh_forum = bool(getattr(chat_obj, "is_forum", False))
    validar_por_topico = eh_forum and modo == "subpastas"

    plano = escanear_por_topicos(raiz, modo)
    arquivos_com_topico: List[Tuple[Optional[str], Path]] = [
        (nome_topico, arq)
        for nome_topico, secoes in plano
        for _, arqs in secoes
        for arq in arqs
    ]

    mapa_topicos: Dict[int, str] = {}
    titulos_tg: List[str] = []
    if validar_por_topico:
        for t in await listar_topicos_forum(user_client, chat_obj):
            mapa_topicos[t["id"]] = _texto_canonico(t["title"])
            titulos_tg.append(f"{t['title']} (ID {t['id']})")
        if titulos_tg:
            state.log("Tópicos detectados no Telegram: " + ", ".join(titulos_tg), "info")
        else:
            state.log(
                "Nenhum tópico retornado pela API do Fórum; usando modo de comparação global.",
                "warn",
            )
            validar_por_topico = False

    nomes_remotos: Dict[Tuple[str, str], dict] = {}
    stems_canonicos: Dict[Tuple[str, str, str], dict] = {}
    tamanhos_remotos: Dict[Tuple[str, int, str], dict] = {}
    legendas_por_topico: Dict[Tuple[str, str], List[Tuple[str, dict]]] = {}

    global_nomes: Dict[str, dict] = {}
    global_stems: Dict[Tuple[str, str], dict] = {}
    global_tamanhos: Dict[Tuple[int, str], dict] = {}
    global_legendas: Dict[str, List[Tuple[str, dict]]] = {}

    scanned_messages = 0
    midias_encontradas = 0

    state.upload_status["phase"] = "pré-scanner do destino"
    state.upload_status["current_file"] = f"Verificando: {getattr(chat_obj, 'title', dest_id)}"
    state.emit("status", state.upload_status, force=True)

    def _resolver_chave_topico_msg(msg) -> Tuple[str, Optional[int]]:
        if not validar_por_topico:
            return "__all__", None
        top_id = getattr(msg, "message_thread_id", None) or getattr(
            msg, "reply_to_top_message_id", None
        )
        msg_ref = getattr(msg, "reply_to_message_id", None)
        if top_id in mapa_topicos:
            return mapa_topicos[top_id], top_id
        if msg_ref in mapa_topicos:
            return mapa_topicos[msg_ref], msg_ref
        return "__general__", 1

    try:
        hist_kwargs = {"limit": max_messages} if max_messages is not None else {}
        async for msg in user_client.get_chat_history(chat_obj.id, **hist_kwargs):
            scanned_messages += 1
            if scanned_messages % 40 == 0:
                state.upload_status["current_file"] = (
                    f"Pré-scanner: {scanned_messages} msgs lidas ({midias_encontradas} mídias)..."
                )
                state.emit("status", state.upload_status)
                await asyncio.sleep(0.02)

            minfo = _extrair_info_midia_pyro(msg)
            if not minfo:
                continue

            midias_encontradas += 1
            topic_key, topic_id_msg = _resolver_chave_topico_msg(msg)
            f_size = minfo["size"]
            info_remota = {
                "msg_id": msg.id,
                "size": f_size,
                "topic_id": topic_id_msg,
            }

            raw_name = minfo["name"]
            cat = _categoria_ext(minfo["ext"])

            if raw_name:
                norm_full, _, canon_stem = _normalizar_nome_arquivo(raw_name)
                nomes_remotos.setdefault((topic_key, norm_full), info_remota)
                global_nomes.setdefault(norm_full, info_remota)
                if canon_stem:
                    stems_canonicos.setdefault((topic_key, canon_stem, cat), info_remota)
                    global_stems.setdefault((canon_stem, cat), info_remota)

            if f_size >= 4096:
                tamanhos_remotos.setdefault((topic_key, f_size, cat), info_remota)
                global_tamanhos.setdefault((f_size, cat), info_remota)

            legenda_txt = getattr(msg, "caption", None) or getattr(msg, "text", None) or ""
            legenda_canon = _texto_canonico(legenda_txt)
            if len(legenda_canon) >= 6:
                legendas_por_topico.setdefault((topic_key, cat), []).append(
                    (legenda_canon, info_remota)
                )
                global_legendas.setdefault(cat, []).append((legenda_canon, info_remota))
    except FloodWait as e:
        wait_s = int(getattr(e, "value", 5) or 5)
        state.log(
            f"FloodWait ({wait_s}s) no scanner do destino. Resultado parcial retornado.",
            "warn",
        )
    finally:
        state.upload_status["phase"] = "idle"
        state.upload_status["current_file"] = ""
        state.emit("status", state.upload_status, force=True)

    if state.ghost:
        await state.ghost.forcar_offline()

    chaves_tg_disponiveis = set(mapa_topicos.values())

    def _chave_topico_para_pasta(nome_topico: Optional[str]) -> Tuple[str, bool]:
        if not validar_por_topico:
            return "__all__", True
        if not nome_topico:
            return "__general__", True
        canon = _texto_canonico(nome_topico)
        if canon in chaves_tg_disponiveis:
            return canon, True
        for k_tg in chaves_tg_disponiveis:
            if canon and k_tg and (canon in k_tg or k_tg in canon):
                return k_tg, True
        return canon, False

    def _buscar_em_legendas(lista: List[Tuple[str, dict]], canon_stem: str) -> Optional[dict]:
        if len(canon_stem) < 8:
            return None
        for leg_canon, info in lista:
            if canon_stem in leg_canon:
                return info
        return None

    existentes: List[dict] = []
    existing_map: Dict[str, dict] = {}
    resumo_topicos: Dict[str, dict] = {}
    amostra_faltantes: Dict[str, List[str]] = {}

    for nome_topico, arq in arquivos_com_topico:
        rotulo_topico = nome_topico or (raiz.name or "Geral")
        st_top = resumo_topicos.setdefault(
            rotulo_topico, {"topic": rotulo_topico, "existing": 0, "total": 0}
        )
        st_top["total"] += 1

        rel_path = str(arq.relative_to(raiz))
        norm_full, _, canon_stem = _normalizar_nome_arquivo(arq.name)
        cat = _categoria_ext(arq.suffix)
        tam_local = arq.stat().st_size

        chave_topico, topico_casado = _chave_topico_para_pasta(nome_topico)

        match = (
            nomes_remotos.get((chave_topico, norm_full))
            or stems_canonicos.get((chave_topico, canon_stem, cat))
            or (tamanhos_remotos.get((chave_topico, tam_local, cat)) if tam_local >= 4096 else None)
            or _buscar_em_legendas(legendas_por_topico.get((chave_topico, cat), []), canon_stem)
        )

        if not match and (not topico_casado or len(canon_stem) >= 16 or tam_local >= 50 * 1024):
            match = (
                global_nomes.get(norm_full)
                or (global_stems.get((canon_stem, cat)) if len(canon_stem) >= 12 else None)
                or (global_tamanhos.get((tam_local, cat)) if tam_local >= 50 * 1024 else None)
                or (
                    _buscar_em_legendas(global_legendas.get(cat, []), canon_stem)
                    if len(canon_stem) >= 16
                    else None
                )
            )

        if match:
            st_top["existing"] += 1
            existing_map[rel_path] = match
            existentes.append(
                {
                    "rel_path": rel_path,
                    "name": arq.name,
                    "msg_id": match["msg_id"],
                    "topic_id": match.get("topic_id"),
                    "size": formatar_tamanho(tam_local),
                }
            )
        else:
            lista_falt = amostra_faltantes.setdefault(rotulo_topico, [])
            if len(lista_falt) < 4:
                lista_falt.append(arq.name)

    topics_summary = []
    for st_top in resumo_topicos.values():
        st_top["missing"] = st_top["total"] - st_top["existing"]
        topics_summary.append(st_top)
        falt_sample = amostra_faltantes.get(st_top["topic"], [])
        if st_top["missing"] > 0 and falt_sample:
            state.log(
                f"  • {st_top['topic']}: {st_top['existing']}/{st_top['total']} no destino "
                f"(faltam {st_top['missing']} — ex: {', '.join(falt_sample[:2])})",
                "info",
            )
        else:
            state.log(
                f"  • {st_top['topic']}: COMPLETO ({st_top['existing']}/{st_top['total']})",
                "ok",
            )

    return {
        "dest_name": getattr(chat_obj, "title", str(dest_id)),
        "scanned_messages": scanned_messages,
        "media_messages": midias_encontradas,
        "topics_detected": len(mapa_topicos),
        "topics_summary": topics_summary,
        "total_local": len(arquivos_com_topico),
        "existing_count": len(existentes),
        "new_count": len(arquivos_com_topico) - len(existentes),
        "existing_rel_paths": list(existing_map.keys()),
        "existing_map": existing_map,
        "existing_sample": existentes[:80],
    }


# ======================== CONEXÃO E PROMOÇÃO DE BOTS ========================


async def _conectar_bot_com_recuperacao(
    cfg: dict,
    idx: int,
    bot_info: dict,
    parallel_conns: int,
    cancel_event: asyncio.Event,
) -> Optional[Tuple[dict, Client]]:
    safe_name = re.sub(r"[^a-zA-Z0-9_-]", "_", bot_info["nome"])
    session_base = f"bot_{idx}_{safe_name}"
    session_path = SESSIONS_DIR / f"{session_base}.session"

    async def _tentar_iniciar(in_mem: bool = False) -> Tuple[dict, Client]:
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        cli = _build_pyro_client(
            session_name=session_base,
            api_id=int(cfg["api_id"]),
            api_hash=str(cfg["api_hash"]),
            bot_token=bot_info["token"],
            parallel_conns=parallel_conns,
            in_memory=in_mem,
        )
        try:
            await asyncio.wait_for(cli.start(), timeout=20.0)
            me = await asyncio.wait_for(cli.get_me(), timeout=10.0)
            info_atualizada = dict(bot_info)
            if getattr(me, "username", None):
                info_atualizada["username"] = f"@{me.username}"
            return info_atualizada, cli
        except Exception:
            try:
                await asyncio.wait_for(cli.stop(), timeout=3.0)
            except Exception:
                pass
            raise

    try:
        return await _tentar_iniciar(in_mem=False)
    except asyncio.TimeoutError:
        state.log(
            f"Timeout (20s) ao conectar bot '{bot_info['nome']}'. Tentando em memória...", "warn"
        )
        try:
            return await _tentar_iniciar(in_mem=True)
        except Exception:
            return None
    except asyncio.CancelledError:
        raise
    except Exception as e:
        msg_err = str(e).lower()
        state.log(
            f"Bot '{bot_info['nome']}' teve falha na sessão ({e}). Limpando e refazendo login...",
            "warn",
        )
        for ext in ("", "-journal", "-wal", "-shm"):
            arq_lock = Path(f"{session_path}{ext}")
            if arq_lock.exists():
                try:
                    arq_lock.unlink()
                except Exception:
                    pass
        await asyncio.sleep(0.5)
        try:
            return await _tentar_iniciar(in_mem=False)
        except Exception:
            try:
                return await _tentar_iniciar(in_mem=True)
            except Exception as e2:
                if "locked" in msg_err or "database" in msg_err:
                    state.log(
                        f"Database ainda bloqueada para '{bot_info['nome']}': {e2}", "error"
                    )
                else:
                    state.log(
                        f"Falha ao refazer login do bot '{bot_info['nome']}': {e2}", "error"
                    )
                return None


async def conectar_bots_ativos(
    cfg: dict, cancel_event: asyncio.Event, parallel_conns: int = 2
) -> List[Tuple[dict, Client]]:
    ativos = [b for b in cfg.get("bots", []) if b.get("ativo", True)]
    conectados: List[Tuple[dict, Client]] = []
    for idx, bot_info in enumerate(ativos):
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        state.log(f"Conectando bot '{bot_info['nome']}'...", "info")
        res = await _conectar_bot_com_recuperacao(
            cfg, idx, bot_info, parallel_conns, cancel_event
        )
        if res:
            info_ok, cli_ok = res
            bot_info["username"] = info_ok.get("username", bot_info.get("username", ""))
            conectados.append((bot_info, cli_ok))
            state.log(
                f"Bot conectado e pronto: {bot_info['nome']} ({bot_info.get('username', '')})",
                "ok",
            )
    salvar_config(cfg)
    return conectados


async def resolver_chat_para_bot(
    user_client: Client,
    user_chat,
    bot_info: dict,
    bot_client: Client,
    target_id: int,
    eh_forum: bool,
):
    async def tentar():
        await _garantir_me_pyro(bot_client)
        await asyncio.wait_for(bot_client.resolve_peer(target_id), timeout=8.0)
        return await asyncio.wait_for(bot_client.get_chat(target_id), timeout=8.0)

    try:
        return await tentar()
    except Exception:
        pass

    username = bot_info.get("username", "")
    try:
        ping_txt = f". {username}".strip()
        tkw = _thread_kwargs(user_client.send_message, 1 if eh_forum else None)
        ping_msg = await asyncio.wait_for(
            user_client.send_message(user_chat.id, ping_txt, **tkw),
            timeout=10.0,
        )
        await asyncio.sleep(1.2)
        try:
            await asyncio.wait_for(
                user_client.delete_messages(user_chat.id, [ping_msg.id]), timeout=8.0
            )
        except Exception:
            pass
        return await tentar()
    except Exception:
        return None


async def _promover_bots_no_destino(
    user_client: Client,
    chat_obj,
    bots_conectados: List[Tuple[dict, Client]],
    cancel_event: asyncio.Event,
):
    if getattr(chat_obj, "type", None) not in CHANNEL_LIKE_TYPES:
        return

    peer_channel = await user_client.resolve_peer(chat_obj.id)
    direitos = ChatAdminRights(
        post_messages=True,
        edit_messages=True,
        delete_messages=True,
        manage_topics=True,
        pin_messages=True,
    )
    for b_info, _ in bots_conectados:
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        uname = b_info.get("username")
        if not uname:
            continue
        try:
            bot_user = await user_client.resolve_peer(uname)
            try:
                await user_client.invoke(
                    InviteToChannel(channel=peer_channel, users=[bot_user])
                )
            except Exception:
                pass
            await user_client.invoke(
                EditAdmin(
                    channel=peer_channel,
                    user_id=bot_user,
                    admin_rights=direitos,
                    rank="Uploader",
                )
            )
            state.log(f"Bot {uname} promovido a admin no destino.", "ok")
        except Exception as e:
            state.log(f"Aviso ao promover {uname}: {e}", "warn")


async def _toggle_forum_compativel(
    client_obj: Client, chat_id: int, enabled: bool = True, layout: str = "list"
):
    await client_obj.get_chat(chat_id)
    peer_channel = await client_obj.resolve_peer(chat_id)
    sig_params = inspect.signature(ToggleForum.__init__).parameters
    kwargs = {"channel": peer_channel, "enabled": bool(enabled)}
    if "tabs" in sig_params:
        kwargs["tabs"] = layout == "tabs"
    if "sidebar" in sig_params:
        kwargs["sidebar"] = False
    await client_obj.invoke(ToggleForum(**kwargs))


async def _criar_supergrupo_forum(
    user_client: Client, titulo: str, desc: str, layout: str
):
    res = await user_client.invoke(
        CreateChannel(title=titulo, about=desc, megagroup=True, broadcast=False)
    )
    new_id = _chat_id_from_raw(res.chats[0])
    await asyncio.sleep(1.2)
    chat_obj = await user_client.get_chat(new_id)
    if not getattr(chat_obj, "is_forum", False):
        await _toggle_forum_compativel(
            user_client, new_id, enabled=True, layout=layout
        )
        await asyncio.sleep(1.2)
        chat_obj = await user_client.get_chat(new_id)
    state.log(f"Fórum criado: '{chat_obj.title}'", "ok")
    state.emit("dialogs_refresh", {})
    return chat_obj


async def _resolver_ou_criar_destino(
    user_client: Client,
    params: dict,
    raiz: Path,
    bots_conectados: List[Tuple[dict, Client]],
    forum_layout: str,
    cancel_event: asyncio.Event,
):
    dest_mode = params.get("dest_mode", "existing")
    quer_topicos = bool(
        params.get("enable_topics")
        or params.get("convert_existing_forum")
        or params.get("use_topics")
        or (dest_mode == "create_forum")
    )

    if dest_mode == "existing":
        chat_obj = await user_client.get_chat(int(params["dest_id"]))
        if quer_topicos:
            ctype = getattr(chat_obj, "type", None)
            if ctype == enums.ChatType.GROUP:
                res = await user_client.invoke(MigrateChat(chat_id=abs(int(chat_obj.id))))
                new_id = _chat_id_from_raw(res.chats[0])
                chat_obj = await user_client.get_chat(new_id)
                ctype = getattr(chat_obj, "type", None)

            if ctype == enums.ChatType.CHANNEL:
                state.log(
                    f"'{chat_obj.title}' é um Canal (canais não suportam tópicos). "
                    "Criando um Supergrupo com Tópicos equivalente...",
                    "warn",
                )
                titulo = (getattr(chat_obj, "title", None) or raiz.name or "Acervo")[:128]
                desc = (getattr(chat_obj, "description", None) or "Acervo organizado")[:255]
                chat_obj = await _criar_supergrupo_forum(
                    user_client, titulo, desc, forum_layout
                )
            else:
                try:
                    await _toggle_forum_compativel(
                        user_client, chat_obj.id, enabled=True, layout=forum_layout
                    )
                    await asyncio.sleep(1.0)
                    chat_obj = await user_client.get_chat(chat_obj.id)
                    state.log(f"Tópicos ativados em '{chat_obj.title}'.", "ok")
                except Exception as e:
                    state.log(
                        f"Aviso ao ativar tópicos em '{getattr(chat_obj, 'title', chat_obj.id)}': {e}",
                        "warn",
                    )
    elif dest_mode == "create_forum" or quer_topicos:
        titulo = (params.get("new_title") or raiz.name or "Acervo").strip()[:128]
        desc = (params.get("new_desc") or "Acervo organizado automaticamente").strip()[:255]
        chat_obj = await _criar_supergrupo_forum(user_client, titulo, desc, forum_layout)
    else:
        titulo = (params.get("new_title") or raiz.name or "Acervo").strip()[:128]
        desc = (params.get("new_desc") or "Acervo organizado automaticamente").strip()[:255]
        res = await user_client.invoke(
            CreateChannel(title=titulo, about=desc, broadcast=True, megagroup=False)
        )
        new_id = _chat_id_from_raw(res.chats[0])
        chat_obj = await user_client.get_chat(new_id)
        state.log(f"Canal criado: '{chat_obj.title}'", "ok")
        state.emit("dialogs_refresh", {})

    if params.get("promote_bots", True) and bots_conectados:
        await _promover_bots_no_destino(user_client, chat_obj, bots_conectados, cancel_event)

    target_id = int(chat_obj.id)
    eh_forum = bool(getattr(chat_obj, "is_forum", False)) or (
        quer_topicos and getattr(chat_obj, "type", None) != enums.ChatType.CHANNEL
    )
    return chat_obj, target_id, eh_forum


async def _preparar_workers(
    user_client: Client,
    chat_obj,
    target_id: int,
    eh_forum: bool,
    bots_conectados: List[Tuple[dict, Client]],
    use_bots: bool,
    cancel_event: asyncio.Event,
) -> List[dict]:
    workers: List[dict] = []
    if use_bots and bots_conectados:
        for b_info, b_client in bots_conectados:
            if cancel_event.is_set():
                raise asyncio.CancelledError()
            b_chat = await resolver_chat_para_bot(
                user_client, chat_obj, b_info, b_client, target_id, eh_forum
            )
            if b_chat:
                workers.append(
                    {
                        "nome": f"Bot:{b_info['nome']}",
                        "client": b_client,
                        "chat_id": b_chat.id,
                        "is_bot": True,
                    }
                )
                state.log(f"Bot {b_info['nome']} pronto para envio no destino.", "ok")

    workers.append(
        {
            "nome": "ContaPrincipal",
            "client": user_client,
            "chat_id": chat_obj.id,
            "is_bot": False,
        }
    )
    return workers


# ======================== TAREFA DE UPLOAD ========================

_UPLOAD_SEMAPHORE: Optional[asyncio.Semaphore] = None


def _get_upload_semaphore() -> asyncio.Semaphore:
    global _UPLOAD_SEMAPHORE
    if _UPLOAD_SEMAPHORE is None:
        _UPLOAD_SEMAPHORE = asyncio.Semaphore(2)
    return _UPLOAD_SEMAPHORE


async def _executar_com_floodwait(
    coro_factory, cancel_event: asyncio.Event, rotulo: str = "envio"
):
    for tentativa in range(4):
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        try:
            return await coro_factory()
        except FloodWait as e:
            wait_s = int(getattr(e, "value", 5) or 5)
            espera = wait_s + 2
            state.log(f"FloodWait ({wait_s}s) em {rotulo}. Aguardando {espera}s...", "warn")
            for _ in range(espera):
                if cancel_event.is_set():
                    raise asyncio.CancelledError()
                await asyncio.sleep(1.0)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            if tentativa >= 3:
                raise
            state.log(f"Falha temporária em {rotulo} ({e}). Tentando novamente...", "warn")
            await asyncio.sleep(1.5)


async def _enviar_figurinha_invisivel(
    client: Client,
    chat_id: int,
    preset: dict,
    reply_to: Optional[int],
    cancel_event: asyncio.Event,
):
    if not preset.get("usar_figurinha_invisivel"):
        return
    await _garantir_me_pyro(client)
    modo = preset.get("sticker_modo", "auto")
    tkw = _thread_kwargs(client.send_sticker, reply_to)
    try:
        if modo == "arquivo" and preset.get("sticker_ref"):
            p = Path(preset["sticker_ref"]).expanduser()
            if p.is_file():
                await _executar_com_floodwait(
                    lambda: client.send_sticker(chat_id, str(p), **tkw),
                    cancel_event,
                    "figurinha",
                )
                return
        webp = await asyncio.to_thread(
            gerar_figurinha_invisivel, int(preset.get("sticker_altura", 120) or 120)
        )
        await _executar_com_floodwait(
            lambda: client.send_sticker(chat_id, str(webp), **tkw),
            cancel_event,
            "figurinha invisível",
        )
    except Exception as e:
        state.log(f"Aviso ao enviar figurinha invisível: {e}", "warn")


async def _enviar_com_client_especifico(
    client: Client,
    chat_id: int,
    arquivo: Path,
    eh_video: bool,
    caption_html: str,
    reply_to: Optional[int],
    thumb_path: Optional[Path],
    vinfo: dict,
    cb,
    cancel_event: asyncio.Event,
):
    if not arquivo.exists() or not arquivo.is_file():
        raise FileNotFoundError(f"Arquivo não encontrado: {arquivo}")

    await _garantir_me_pyro(client)
    await asyncio.wait_for(client.resolve_peer(chat_id), timeout=10.0)

    has_thumb = _imagem_valida(thumb_path)

    async def _disparar(usar_thumb: bool, usar_stream: bool):
        if eh_video:
            tkw = _thread_kwargs(client.send_video, reply_to)
            vid_kwargs = {
                "chat_id": chat_id,
                "caption": caption_html[:1024] if caption_html else None,
                "parse_mode": enums.ParseMode.HTML if caption_html else None,
                "duration": int(vinfo.get("duration") or 0),
                "width": int(vinfo.get("width") or 1280),
                "height": int(vinfo.get("height") or 720),
                "file_name": arquivo.name,
                "supports_streaming": True,
                "progress": cb,
                **tkw,
            }
            if usar_thumb and has_thumb:
                vid_kwargs["thumb"] = str(thumb_path)

            if usar_stream:
                with open(arquivo, "rb") as raw_fp:
                    with _NamedBinaryStream(raw_fp, arquivo.name) as stream_fp:
                        return await client.send_video(video=stream_fp, **vid_kwargs)
            return await client.send_video(video=str(arquivo), **vid_kwargs)

        tkw = _thread_kwargs(client.send_document, reply_to)
        doc_kwargs = {
            "chat_id": chat_id,
            "caption": caption_html[:1024] if caption_html else None,
            "parse_mode": enums.ParseMode.HTML if caption_html else None,
            "file_name": arquivo.name,
            "force_document": True,
            "progress": cb,
            **tkw,
        }
        if usar_thumb and has_thumb:
            doc_kwargs["thumb"] = str(thumb_path)

        if usar_stream:
            with open(arquivo, "rb") as raw_fp:
                with _NamedBinaryStream(raw_fp, arquivo.name) as stream_fp:
                    return await client.send_document(document=stream_fp, **doc_kwargs)
        return await client.send_document(document=str(arquivo), **doc_kwargs)

    async def _tentativa_segura():
        try:
            return await _disparar(usar_thumb=has_thumb, usar_stream=False)
        except AttributeError as ae:
            msg_err = str(ae)
            if any(k in msg_err for k in ("write", "writable", "is_premium")):
                await _garantir_me_pyro(client)
                return await _disparar(usar_thumb=False, usar_stream=True)
            raise

    async with _get_upload_semaphore():
        return await _executar_com_floodwait(
            _tentativa_segura,
            cancel_event,
            arquivo.name,
        )


async def _upload_unico_arquivo(
    worker: dict,
    fallback_client: Optional[Client],
    fallback_chat_id: Optional[int],
    arquivo: Path,
    caption_html: str,
    reply_to: Optional[int],
    thumb_cfg: dict,
    cancel_event: asyncio.Event,
):
    client: Client = worker["client"]
    chat_id: int = worker["chat_id"]
    ext = arquivo.suffix.lower()
    eh_video = ext in VIDEO_EXTS

    inicio = time.monotonic()
    ultimo_ts = inicio
    ultimo_bytes = 0

    def cb(atual: int, total: int):
        nonlocal ultimo_ts, ultimo_bytes
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        agora = time.monotonic()
        dt = agora - ultimo_ts
        if dt >= 0.35 or atual >= total:
            vel_mb = ((atual - ultimo_bytes) / max(dt, 0.001)) / (1024 * 1024)
            ultimo_ts = agora
            ultimo_bytes = atual
            state.upload_status["file_pct"] = round((atual / max(1, total)) * 100.0, 1)
            state.upload_status["speed_mb"] = max(0.0, vel_mb)
            state.emit("status", state.upload_status)

    thumb_path: Optional[Path] = None
    temp_thumb_criada: Optional[Path] = None
    vinfo = {"duration": 0, "width": 0, "height": 0}

    if eh_video:
        vinfo = await asyncio.to_thread(inspecionar_video, arquivo)
        tmode = thumb_cfg.get("mode", "video_auto")
        if tmode in ("imagem", "video_fixo"):
            thumb_path = thumb_cfg.get("fixed_path")
        elif tmode == "video_auto":
            sec = min(int(thumb_cfg.get("second", 5)), max(0, vinfo["duration"] - 1))
            temp_thumb_criada = TEMP_DIR / f"th_{secrets.token_hex(4)}.jpg"
            thumb_path = await asyncio.to_thread(
                extrair_frame_video, arquivo, sec, temp_thumb_criada
            )

    try:
        try:
            return await _enviar_com_client_especifico(
                client,
                chat_id,
                arquivo,
                eh_video,
                caption_html,
                reply_to,
                thumb_path,
                vinfo,
                cb,
                cancel_event,
            )
        except asyncio.CancelledError:
            raise
        except Exception as e:
            if (
                fallback_client is not None
                and fallback_chat_id is not None
                and client is not fallback_client
            ):
                state.log(
                    f"Falha no worker {worker['nome']} ({e}). Tentando conta principal...",
                    "warn",
                )
                return await _enviar_com_client_especifico(
                    fallback_client,
                    fallback_chat_id,
                    arquivo,
                    eh_video,
                    caption_html,
                    reply_to,
                    thumb_path,
                    vinfo,
                    cb,
                    cancel_event,
                )
            raise
    finally:
        if temp_thumb_criada and temp_thumb_criada.is_file():
            try:
                temp_thumb_criada.unlink()
            except Exception:
                pass


async def executar_tarefa_upload(params: dict, run_id: int):
    cancel_event = state.cancel_event
    limpar_temporarios()

    state.cfg = carregar_config()
    cfg_snapshot = json.loads(json.dumps(state.cfg))

    bots_conectados: List[Tuple[dict, Client]] = []
    db: Optional[ProgressDB] = None

    try:
        profile = SPEED_PROFILES.get(
            params.get("speed_profile", "equilibrado"), SPEED_PROFILES["equilibrado"]
        )
        parallel_conns = max(
            1, min(4, int(params.get("parallel_conns", profile["connections"])))
        )

        user_client = await state.garantir_user_client(parallel_conns=parallel_conns)
        limits = await state.atualizar_diagnostico_conta()
        assert limits is not None

        use_progress_db = bool(params.get("use_progress_db", True))
        reuse_mode = (params.get("reuse_mode") or "").strip().lower()
        remote_existing_map: Dict[str, dict] = params.get("remote_existing_map") or {}
        force_reupload = bool(params.get("force_reupload", False)) or (reuse_mode == "reupload")

        if force_reupload:
            skip_rel_paths = set()
            remote_existing_map = {}
        else:
            skip_rel_paths = set(params.get("skip_rel_paths") or []) | set(
                remote_existing_map.keys()
            )

        enable_tables = bool(params.get("enable_tables", True))
        enable_topics = bool(
            params.get(
                "enable_topics",
                params.get("convert_existing_forum", state.cfg.get("enable_topics", True)),
            )
        )
        tag_style = params.get("tag_style", "letras000")
        tag_prefix = (params.get("tag_prefix") or "AA").strip()
        pin_general_table = bool(params.get("pin_general_table", True))
        tag_blockquote = bool(params.get("tag_blockquote", True))

        state.cfg.update(
            {
                "use_progress_db": use_progress_db,
                "enable_tables": enable_tables,
                "enable_topics": enable_topics,
                "tag_style": tag_style,
                "tag_prefix": tag_prefix,
                "pin_general_table": pin_general_table,
                "tag_blockquote": tag_blockquote,
            }
        )
        salvar_config(state.cfg)

        raiz = Path(params["root_path"].strip('"')).resolve()
        modo = params.get("org_mode", "subpastas")
        plano_topicos = escanear_por_topicos(raiz, modo)
        total_arquivos = sum(
            len(arqs) for _, secoes in plano_topicos for _, arqs in secoes
        )

        state.upload_status = {
            "running": True,
            "current_file": "Preparando destino e fila...",
            "phase": "preparando",
            "file_pct": 0.0,
            "speed_mb": 0.0,
            "done": 0,
            "skipped": 0,
            "failed": 0,
            "total": total_arquivos,
        }
        state.emit("status", state.upload_status, force=True)

        if total_arquivos == 0:
            state.log("Nenhum arquivo encontrado na raiz informada.", "warn")
            return

        mapa_tags = _gerar_mapa_tags(plano_topicos, raiz, tag_style, tag_prefix)

        selected_topics = params.get("selected_topics")
        if selected_topics is not None:
            permitidos = {str(t) for t in selected_topics}
            plano_topicos = [
                (t, sec)
                for t, sec in plano_topicos
                if (t or (raiz.name or "Geral")) in permitidos
            ]
            total_arquivos = sum(
                len(arqs) for _, secoes in plano_topicos for _, arqs in secoes
            )
            state.upload_status["total"] = total_arquivos
            state.emit("status", state.upload_status, force=True)
            if total_arquivos == 0:
                state.log("Nenhum tópico marcado para envio.", "warn")
                return

        preset_id = params.get("preset_id") or cfg_snapshot.get("active_preset_id")
        preset = next(
            (p for p in cfg_snapshot["presets"] if p["id"] == preset_id),
            cfg_snapshot["presets"][0],
        )
        antiban = AntiBanManager(profile, state.log, cancel_event)
        forum_layout = params.get("forum_layout", "list")

        if params.get("use_bots", True):
            bots_conectados = await conectar_bots_ativos(
                state.cfg, cancel_event, parallel_conns=parallel_conns
            )
        if use_progress_db:
            db = ProgressDB(DB_FILE)

        thumb_cfg = await _preparar_thumb_fixa(params)
        chat_obj, target_id, eh_forum = await _resolver_ou_criar_destino(
            user_client, params, raiz, bots_conectados, forum_layout, cancel_event
        )
        if state.ghost:
            await state.ghost.forcar_offline()

        workers = await _preparar_workers(
            user_client,
            chat_obj,
            target_id,
            eh_forum,
            bots_conectados,
            params.get("use_bots", True),
            cancel_event,
        )
        pool_workers = PyrogramWorkerPool(workers)

        state.log(
            f"Iniciando envio (Pyrogram): {total_arquivos} arquivo(s) | {len(plano_topicos)} tópico(s) | "
            f"DB: {'ATIVADO' if use_progress_db else 'DESATIVADO'} | "
            f"Pulando {len(skip_rel_paths)} remoto(s)",
            "info",
        )

        cache_topicos: Dict[str, int] = {}
        tabela_geral_entradas: List[dict] = []
        seq_global = 0
        limite_bot_bytes = 1950 * 1024 * 1024
        max_conta_bytes = limits["max_file_bytes"]

        for nome_topico, secoes in plano_topicos:
            if cancel_event.is_set():
                raise asyncio.CancelledError()

            for sec_idx, (sec_nome, arqs) in enumerate(secoes, start=1):
                if cancel_event.is_set():
                    raise asyncio.CancelledError()

                if eh_forum:
                    if modo == "subpastas":
                        nome_topico_alvo = (
                            f"{nome_topico} • {sec_nome}"
                            if nome_topico
                            and _texto_canonico(sec_nome) != _texto_canonico(nome_topico)
                            else (sec_nome or nome_topico)
                        )
                    else:
                        nome_topico_alvo = nome_topico or sec_nome
                    reply_topico = await obter_ou_criar_topico(
                        user_client,
                        chat_obj,
                        target_id,
                        nome_topico_alvo,
                        db,
                        cache_topicos,
                        forcar_forum=True,
                    )
                else:
                    nome_topico_alvo = nome_topico or sec_nome
                    reply_topico = None

                pendentes: List[Tuple[int, Path, str, str]] = []
                lote_db_pulados: List[tuple] = []

                for i_arq, arq in enumerate(arqs, start=1):
                    seq_global += 1
                    rel = str(arq.relative_to(raiz))
                    tag_aula = mapa_tags.get(rel, f"#A{seq_global:03d}")

                    ja_no_db = (
                        db.ja_enviado(target_id, rel)
                        if (db and not force_reupload)
                        else None
                    )
                    if ja_no_db:
                        state.upload_status["skipped"] += 1
                        continue

                    if rel in skip_rel_paths:
                        info_rem = remote_existing_map.get(rel) or {}
                        state.upload_status["skipped"] += 1
                        if db and info_rem.get("msg_id"):
                            lote_db_pulados.append(
                                (
                                    int(target_id),
                                    rel,
                                    arq.stat().st_size,
                                    int(info_rem["msg_id"]),
                                    info_rem.get("topic_id") or reply_topico,
                                    nome_topico or sec_nome,
                                    sec_nome,
                                    tag_aula,
                                    seq_global,
                                    time.time(),
                                )
                            )
                        continue

                    pendentes.append((i_arq, arq, rel, tag_aula))

                if db and lote_db_pulados:
                    db.registrar_lote(lote_db_pulados)

                if not pendentes:
                    state.emit("status", state.upload_status)
                    continue

                if preset.get("usar_figurinha_invisivel") and preset.get("figurinha_posicao") in (
                    "antes",
                    "ambos",
                ):
                    await _enviar_figurinha_invisivel(
                        user_client, chat_obj.id, preset, reply_topico, cancel_event
                    )

                mini_msg_id = None
                if enable_tables:
                    linhas_mini = "\n".join(
                        f"{tg} - {_html.escape(a.stem)}" for _, a, _, tg in pendentes
                    )
                    titulo_mod = (
                        f"{nome_topico} • {sec_nome}"
                        if nome_topico and nome_topico != sec_nome
                        else sec_nome
                    )
                    mini_html = (
                        f"➥ <b>{_html.escape(titulo_mod)}</b>\n\n"
                        f"<blockquote>{linhas_mini}</blockquote>"
                    )
                    tkw_msg = _thread_kwargs(user_client.send_message, reply_topico)
                    mini_msg = await _executar_com_floodwait(
                        lambda: user_client.send_message(
                            chat_obj.id,
                            mini_html[:4000],
                            parse_mode=enums.ParseMode.HTML,
                            **tkw_msg,
                        ),
                        cancel_event,
                        f"Mini Tabela {sec_nome}",
                    )
                    mini_msg_id = mini_msg.id
                    state.log(
                        f"Mini Tabela enviada: {titulo_mod} ({pendentes[0][3]} → {pendentes[-1][3]})",
                        "info",
                    )
                    tabela_geral_entradas.append(
                        {
                            "titulo": titulo_mod,
                            "msg_id": mini_msg_id,
                            "qtd": len(pendentes),
                            "tag_ini": pendentes[0][3],
                            "tag_fim": pendentes[-1][3],
                        }
                    )
                elif preset.get("enviar_nome_subpasta_antes"):
                    cab_html = _render_template_html(
                        preset.get("pasta_template", "{icon} **{pasta}**"),
                        {
                            "icon": preset.get("pasta_icon", "📂"),
                            "pasta": _html.escape(sec_nome),
                            "subpasta": _html.escape(sec_nome),
                            "indice": sec_idx,
                            "total_pastas": len(secoes),
                            "total_arquivos": len(arqs),
                        },
                        preset.get("pasta_block_format", "none"),
                    )
                    tkw_msg = _thread_kwargs(user_client.send_message, reply_topico)
                    await _executar_com_floodwait(
                        lambda: user_client.send_message(
                            chat_obj.id,
                            cab_html[:4000],
                            parse_mode=enums.ParseMode.HTML,
                            **tkw_msg,
                        ),
                        cancel_event,
                        f"cabeçalho {sec_nome}",
                    )

                for idx_local, arq, rel, tag_aula in pendentes:
                    if cancel_event.is_set():
                        raise asyncio.CancelledError()

                    tam = arq.stat().st_size
                    if tam > max_conta_bytes:
                        state.upload_status["failed"] += 1
                        state.log(
                            f"Ignorado (> limite da conta): {arq.name} ({formatar_tamanho(tam)})",
                            "warn",
                        )
                        continue

                    worker = pool_workers.escolher_worker(tam, limite_bot_bytes)

                    ext = arq.suffix.lower()
                    cat = _categoria_ext(ext)
                    dur_txt = ""
                    res_txt = ""
                    if cat == "video":
                        vmeta = await asyncio.to_thread(inspecionar_video, arq)
                        dur_txt = formatar_duracao(vmeta["duration"])
                        res_txt = f"{vmeta['height']}p" if vmeta["height"] else ""
                        tpl = preset.get("video_template", "{icon} **{nome}**")
                        icon = preset.get("video_icon", "🎬")
                        bfmt = preset.get("video_block_format", "none")
                    elif cat == "pdf":
                        tpl = preset.get("pdf_template", "{icon} **{nome}**")
                        icon = preset.get("pdf_icon", "📄")
                        bfmt = preset.get("pdf_block_format", "none")
                    else:
                        tpl = preset.get("outros_template", "{icon} **{nome}**")
                        icon = preset.get("outros_icon", "📎")
                        bfmt = preset.get("outros_block_format", "none")

                    corpo_html = _render_template_html(
                        tpl,
                        {
                            "tag": tag_aula,
                            "icon": icon,
                            "nome": _html.escape(arq.stem),
                            "arquivo": _html.escape(arq.name),
                            "pasta": _html.escape(sec_nome),
                            "subpasta": _html.escape(sec_nome),
                            "topico": _html.escape(nome_topico_alvo or sec_nome),
                            "indice": idx_local,
                            "total": len(arqs),
                            "tamanho": formatar_tamanho(tam),
                            "duracao": dur_txt,
                            "resolucao": res_txt,
                        },
                        bfmt,
                    )

                    if enable_tables and "{tag}" not in tpl:
                        if tag_blockquote:
                            caption_html = (
                                f"<blockquote>{tag_aula}</blockquote>\n"
                                f"<blockquote>{corpo_html}</blockquote>"
                            )
                        else:
                            caption_html = f"{tag_aula}\n{corpo_html}"
                    else:
                        caption_html = corpo_html

                    state.upload_status["phase"] = f"enviando ({worker['nome']})"
                    state.upload_status["current_file"] = f"{tag_aula} • {rel}"
                    state.upload_status["file_pct"] = 0.0
                    state.emit("status", state.upload_status, force=True)

                    try:
                        msg_env = await _upload_unico_arquivo(
                            worker,
                            user_client,
                            chat_obj.id,
                            arq,
                            caption_html,
                            reply_topico,
                            thumb_cfg,
                            cancel_event,
                        )
                        state.upload_status["done"] += 1
                        state.upload_status["file_pct"] = 100.0
                        state.emit("status", state.upload_status)

                        if db and msg_env:
                            db.registrar_upload(
                                target_id,
                                rel,
                                tam,
                                msg_env.id,
                                reply_topico,
                                nome_topico_alvo or sec_nome,
                                sec_nome,
                                tag_aula,
                                seq_global,
                            )
                        state.log(
                            f"[{worker['nome']}] Enviado: {arq.name} ({formatar_tamanho(tam)})",
                            "ok",
                        )
                    except asyncio.CancelledError:
                        raise
                    except Exception as e:
                        state.upload_status["failed"] += 1
                        logging.exception(f"Falha ao enviar {rel}")
                        state.log(f"Erro em {arq.name}: {e}", "error")

                    if state.ghost:
                        await state.ghost.forcar_offline()
                    await antiban.aguardar()

                if preset.get("usar_figurinha_invisivel") and preset.get("figurinha_posicao") in (
                    "depois",
                    "ambos",
                ):
                    await _enviar_figurinha_invisivel(
                        user_client, chat_obj.id, preset, reply_topico, cancel_event
                    )
                gc.collect()

        if enable_tables and tabela_geral_entradas and not cancel_event.is_set():
            linhas = []
            for idx_g, ent_g in enumerate(tabela_geral_entradas, start=1):
                link = _link_mensagem(chat_obj, ent_g["msg_id"])
                linhas.append(
                    f'<b>{idx_g:02d}.</b> <a href="{link}">{_html.escape(ent_g["titulo"])}</a> — '
                    f'<code>{ent_g["qtd"]} arq.</code> ({ent_g["tag_ini"]} → {ent_g["tag_fim"]})'
                )
            texto_geral = (
                "📚 <b>TABELA GERAL — ÍNDICE COMPLETO</b>\n\n<blockquote>"
                + "\n".join(linhas)
                + "</blockquote>"
            )
            tkw_g = _thread_kwargs(user_client.send_message, 1 if eh_forum else None)
            msg_geral = await _executar_com_floodwait(
                lambda: user_client.send_message(
                    chat_obj.id,
                    texto_geral[:4000],
                    parse_mode=enums.ParseMode.HTML,
                    **tkw_g,
                ),
                cancel_event,
                "Tabela Geral",
            )
            if pin_general_table and msg_geral:
                try:
                    await user_client.pin_chat_message(
                        chat_obj.id, msg_geral.id, disable_notification=True
                    )
                except Exception:
                    pass

        state.log(
            f"Upload finalizado! Enviados: {state.upload_status['done']} | "
            f"Pulados: {state.upload_status['skipped']} | Falhas: {state.upload_status['failed']}",
            "ok",
        )
    except asyncio.CancelledError:
        state.log("Upload cancelado com segurança. Pronto para novas configurações.", "warn")
    except Exception as e:
        logging.exception("Erro em executar_tarefa_upload")
        state.log(f"Erro no upload: {e}", "error")
    finally:
        if db:
            db.close()
        for _, b_client in bots_conectados:
            try:
                await asyncio.wait_for(b_client.stop(), timeout=2.0)
            except Exception:
                pass
        if state.ghost:
            try:
                await state.ghost.forcar_offline()
            except Exception:
                pass
        limpar_temporarios()
        gc.collect()
        if run_id == state.active_run_id:
            state.upload_status["running"] = False
            state.upload_status["speed_mb"] = 0.0
            state.upload_status["phase"] = "cancelado" if cancel_event.is_set() else "concluido"
            state.emit("status", state.upload_status, force=True)
            state.upload_task = None


# ======================== ABA ORGANIZAR (LOTES DE 100) ========================


def _chave_ordem_item_organizacao(item: dict):
    rel = (item.get("rel_path") or item.get("name") or "").replace("\\", "/")
    partes = [p for p in rel.split("/") if p]
    if not partes:
        return [natural_sort_key(item.get("name") or "")]
    return [natural_sort_key(p) for p in partes]


async def coletar_modulos_origem(
    user_client: Client,
    source_id: int,
    topic_id: Optional[int] = None,
    only_pdf_mp4: bool = True,
) -> Tuple[object, List[dict], int]:
    source_chat = await user_client.get_chat(source_id)
    peer_id = int(source_chat.id)
    eh_forum = bool(getattr(source_chat, "is_forum", False))

    db = ProgressDB(DB_FILE)
    try:
        rows = db.listar_uploads_por_destino(peer_id)
        if not rows and peer_id != source_id:
            rows = db.listar_uploads_por_destino(source_id)
    finally:
        db.close()

    rows_by_msg_id: Dict[int, dict] = {r["msg_id"]: r for r in rows if r.get("msg_id")}
    modulos_mapa: Dict[str, dict] = {}
    ignorados = 0
    lidas = 0

    if topic_id is not None and eh_forum:
        topicos = await listar_topicos_forum(user_client, source_chat)
        mapa_topicos = {t["id"]: t["title"] for t in topicos}
        titulo_topico = mapa_topicos.get(topic_id, f"Tópico {topic_id}")

        mensagens_topico = []
        if topic_id == 1 or not hasattr(user_client, "get_discussion_replies"):
            async for msg in user_client.get_chat_history(source_chat.id):
                lidas += 1
                if lidas % 50 == 0:
                    await asyncio.sleep(0)
                top_ref = getattr(msg, "message_thread_id", None) or getattr(
                    msg, "reply_to_top_message_id", None
                )
                if topic_id == 1:
                    if top_ref not in (None, 1):
                        continue
                elif top_ref != topic_id:
                    continue
                mensagens_topico.append(msg)
        else:
            async for msg in user_client.get_discussion_replies(source_chat.id, topic_id):
                lidas += 1
                if lidas % 50 == 0:
                    await asyncio.sleep(0)
                mensagens_topico.append(msg)

        mensagens_topico.reverse()

        for msg in mensagens_topico:
            minfo = _extrair_info_midia_pyro(msg)
            if not minfo:
                continue
            if only_pdf_mp4 and not eh_pdf_ou_mp4_msg(msg):
                ignorados += 1
                continue

            db_info = rows_by_msg_id.get(msg.id)
            legenda_txt = getattr(msg, "caption", None) or getattr(msg, "text", None) or ""
            if db_info:
                rel_p = Path(db_info["rel_path"])
                parts = rel_p.parts
                if len(parts) > 2:
                    m_key = " / ".join(parts[1:-1])
                    m_title = m_key
                else:
                    m_key = f"topic_{topic_id}"
                    m_title = titulo_topico
                nome_arq = rel_p.stem
                rel_path_real = db_info["rel_path"]
                tag_salva = db_info.get("lesson_tag", "")
            else:
                m_key = f"topic_{topic_id}"
                m_title = titulo_topico
                if minfo["name"]:
                    nome_arq = Path(minfo["name"]).stem
                elif legenda_txt:
                    nome_arq = legenda_txt.splitlines()[0][:80]
                else:
                    nome_arq = f"Arquivo {msg.id}"
                rel_path_real = nome_arq
                tag_salva = ""

            modulos_mapa.setdefault(m_key, {"key": m_key, "title": m_title, "items": []})[
                "items"
            ].append(
                {
                    "msg_id": msg.id,
                    "name": nome_arq,
                    "rel_path": rel_path_real,
                    "tag": tag_salva,
                }
            )
    elif rows:
        for row in rows:
            if only_pdf_mp4 and not eh_pdf_ou_mp4_path(row["rel_path"]):
                ignorados += 1
                continue
            rel_p = Path(row["rel_path"])
            parts = rel_p.parts
            if row["module_key"]:
                m_key = row["module_key"]
                m_title = row["module_title"] or m_key
            elif len(parts) > 1:
                m_key = parts[0]
                m_title = parts[0]
            else:
                m_key = getattr(source_chat, "title", "Geral")
                m_title = m_key

            modulos_mapa.setdefault(m_key, {"key": m_key, "title": m_title, "items": []})[
                "items"
            ].append(
                {
                    "msg_id": row["msg_id"],
                    "name": rel_p.stem,
                    "rel_path": row["rel_path"],
                    "tag": row["lesson_tag"],
                }
            )
    else:
        topic_titles: Dict[int, str] = {}
        if eh_forum:
            for t in await listar_topicos_forum(user_client, source_chat):
                topic_titles[t["id"]] = t["title"]

        msgs_hist = []
        async for msg in user_client.get_chat_history(source_chat.id):
            lidas += 1
            if lidas % 50 == 0:
                await asyncio.sleep(0)
            msgs_hist.append(msg)
        msgs_hist.reverse()

        for msg in msgs_hist:
            minfo = _extrair_info_midia_pyro(msg)
            if not minfo:
                continue
            if only_pdf_mp4 and not eh_pdf_ou_mp4_msg(msg):
                ignorados += 1
                continue

            top_id = (
                getattr(msg, "message_thread_id", None)
                or getattr(msg, "reply_to_top_message_id", None)
                or getattr(msg, "reply_to_message_id", None)
            )
            if eh_forum and top_id and top_id in topic_titles:
                m_key = f"topic_{top_id}"
                m_title = topic_titles[top_id]
            else:
                m_key = getattr(source_chat, "title", "Acervo")
                m_title = m_key

            legenda_txt = getattr(msg, "caption", None) or getattr(msg, "text", None) or ""
            if minfo["name"]:
                nome_arq = Path(minfo["name"]).stem
            elif legenda_txt:
                nome_arq = legenda_txt.splitlines()[0][:80]
            else:
                nome_arq = f"Arquivo {msg.id}"

            modulos_mapa.setdefault(m_key, {"key": m_key, "title": m_title, "items": []})[
                "items"
            ].append(
                {
                    "msg_id": msg.id,
                    "name": nome_arq,
                    "rel_path": nome_arq,
                    "tag": "",
                }
            )

    if state.ghost:
        await state.ghost.forcar_offline()

    chaves_ordenadas = sorted(
        modulos_mapa.keys(),
        key=lambda k: natural_sort_key(modulos_mapa[k]["title"]),
    )

    modulos_lista: List[dict] = []
    for k in chaves_ordenadas:
        m = modulos_mapa[k]
        itens_ordenados = sorted(m["items"], key=_chave_ordem_item_organizacao)
        modulos_lista.append(
            {
                "key": m["key"],
                "title": m["title"],
                "count": len(itens_ordenados),
                "sampleLessons": [it["name"] for it in itens_ordenados[:4]],
                "items": itens_ordenados,
            }
        )

    return source_chat, modulos_lista, ignorados


async def _preparar_workers_organizar(
    user_client: Client,
    source_chat,
    dest_chat,
    use_bots: bool,
    cancel_event: asyncio.Event,
) -> Tuple[List[dict], List[Tuple[dict, Client]]]:
    workers = [
        {
            "nome": "ContaPrincipal",
            "client": user_client,
            "src_id": source_chat.id,
            "dest_id": dest_chat.id,
        }
    ]
    bots_conectados: List[Tuple[dict, Client]] = []
    if not use_bots:
        return workers, bots_conectados

    bots_conectados = await conectar_bots_ativos(state.cfg, cancel_event)
    if not bots_conectados:
        return workers, bots_conectados

    eh_forum_src = bool(getattr(source_chat, "is_forum", False))
    peer_dest = await user_client.resolve_peer(dest_chat.id)
    peer_src = await user_client.resolve_peer(source_chat.id)

    direitos_bot = ChatAdminRights(
        post_messages=True,
        edit_messages=True,
        delete_messages=True,
        invite_users=False,
    )

    for b_info, b_client in bots_conectados:
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        uname = b_info.get("username")
        if not uname:
            continue
        try:
            bot_user = await user_client.resolve_peer(uname)
            try:
                await user_client.invoke(
                    EditAdmin(
                        channel=peer_dest,
                        user_id=bot_user,
                        admin_rights=direitos_bot,
                        rank="Organizador",
                    )
                )
            except Exception:
                pass
            try:
                await user_client.invoke(
                    EditAdmin(
                        channel=peer_src,
                        user_id=bot_user,
                        admin_rights=direitos_bot,
                        rank="Leitor",
                    )
                )
            except Exception:
                pass

            b_dest = await resolver_chat_para_bot(
                user_client, dest_chat, b_info, b_client, dest_chat.id, False
            )
            b_src = await resolver_chat_para_bot(
                user_client, source_chat, b_info, b_client, source_chat.id, eh_forum_src
            )
            if b_dest and b_src:
                workers.append(
                    {
                        "nome": b_info["nome"],
                        "client": b_client,
                        "src_id": b_src.id,
                        "dest_id": b_dest.id,
                    }
                )
                state.log(f"Bot '{b_info['nome']}' pronto na rotação do Organizar.", "ok")
        except Exception as e:
            state.log(f"Bot '{b_info['nome']}' ignorado no Organizar: {e}", "warn")

    return workers, bots_conectados


ELEMENTOS_REMOVER_LEGENDA = [
    "Versão para impressão",
    "(QA)",
    "(QB)",
    "(PDF)",
    "PDF",
]


def _limpar_nome_topico(nome: str) -> str:
    txt = str(nome or "").strip()
    if "/" in txt:
        partes = [p.strip() for p in txt.split("/") if p.strip()]
        txt = partes[-1] if partes else txt

    txt = re.sub(r"\.(pdf|mp4|mkv|mov)$", "", txt, flags=re.IGNORECASE)
    txt = re.sub(
        r"\b(pdf|vers[aã]o\s+para\s+impress[aã]o)\b", "", txt, flags=re.IGNORECASE
    )
    txt = re.sub(r"\((?:qa|qb|pdf)\)", "", txt, flags=re.IGNORECASE)
    txt = txt.replace("_", " ")
    txt = re.sub(r"^\d+\s*[—\-–]\s*\d+\.?\s*", "", txt)
    txt = re.sub(r"^\d+[\.\-\s_]+", "", txt)
    txt = re.sub(r"\s{2,}", " ", txt).strip(" -—–.")
    return txt or "Tópico"


def _limpar_legenda_midia(legenda: str, eh_video: bool = False) -> str:
    if not legenda:
        return ""

    linhas_limpas = []
    for linha in legenda.splitlines():
        ln = linha.strip()
        if not ln:
            continue
        if re.fullmatch(r"#[A-Za-z0-9_]+", ln):
            continue
        if ln.startswith(("📂", "📁")) or " / " in ln:
            continue
        if ln.startswith("💾"):
            continue
        if eh_video and (ln.startswith(("⏱", "📐")) or ("⏱" in ln and "📐" in ln)):
            continue

        for termo in ELEMENTOS_REMOVER_LEGENDA:
            ln = re.sub(re.escape(termo), "", ln, flags=re.IGNORECASE)

        ln = ln.replace("_", " ")
        ln = re.sub(r"\s{2,}", " ", ln).strip(" -—–•")
        if ln:
            linhas_limpas.append(ln)

    return "\n".join(linhas_limpas)


async def _org_enviar_midia_limpa(
    user_client: Client,
    source_id: int,
    dest_id: int,
    orig_msg,
    nova_legenda_html: str,
    cancel_event: asyncio.Event,
    rotulo: str,
    reply_to: Optional[int] = None,
):
    try:
        tkw = _thread_kwargs(user_client.copy_message, reply_to)
        return await _executar_com_floodwait(
            lambda: user_client.copy_message(
                chat_id=dest_id,
                from_chat_id=source_id,
                message_id=orig_msg.id,
                caption=nova_legenda_html[:1024] if nova_legenda_html else "",
                parse_mode=enums.ParseMode.HTML if nova_legenda_html else None,
                **tkw,
            ),
            cancel_event,
            rotulo,
        )
    except Exception as e:
        state.log(
            f"Aviso ao copiar com legenda limpa '{rotulo}' ({e}); encaminhando original.",
            "warn",
        )
        tkw_fwd = _thread_kwargs(user_client.forward_messages, reply_to)
        return await _executar_com_floodwait(
            lambda: user_client.forward_messages(
                chat_id=dest_id,
                from_chat_id=source_id,
                message_ids=orig_msg.id,
                drop_author=True,
                **tkw_fwd,
            ),
            cancel_event,
            rotulo,
        )


async def executar_tarefa_organizar(params: dict, run_id: int):
    cancel_event = state.cancel_event
    state.cfg = carregar_config()
    org_bots: List[Tuple[dict, Client]] = []

    async def _enviar_capa_no_destino(
        client_obj: Client,
        destino_id: int,
        media_type: str,
        media_path: str,
        caption_html: str,
        rotulo: str,
        reply_to: Optional[int] = None,
    ):
        caminho = Path(media_path.strip('"')).expanduser() if media_path else None
        tem_midia = media_type != "none" and caminho and caminho.is_file()

        if not tem_midia:
            if caption_html.strip():
                tkw_m = _thread_kwargs(client_obj.send_message, reply_to)
                for i in range(0, len(caption_html), 3900):
                    pedaco = caption_html[i : i + 3900]
                    await _executar_com_floodwait(
                        lambda p=pedaco: client_obj.send_message(
                            destino_id, p, parse_mode=enums.ParseMode.HTML, **tkw_m
                        ),
                        cancel_event,
                        rotulo,
                    )
            return

        send_fn = client_obj.send_video if media_type == "video" else client_obj.send_photo
        tkw_f = _thread_kwargs(send_fn, reply_to)

        if len(caption_html) <= 1024:
            if media_type == "video":
                await _executar_com_floodwait(
                    lambda: client_obj.send_video(
                        destino_id,
                        str(caminho),
                        caption=caption_html or None,
                        parse_mode=enums.ParseMode.HTML if caption_html else None,
                        supports_streaming=True,
                        **tkw_f,
                    ),
                    cancel_event,
                    rotulo,
                )
            else:
                await _executar_com_floodwait(
                    lambda: client_obj.send_photo(
                        destino_id,
                        str(caminho),
                        caption=caption_html or None,
                        parse_mode=enums.ParseMode.HTML if caption_html else None,
                        **tkw_f,
                    ),
                    cancel_event,
                    rotulo,
                )
        else:
            if media_type == "video":
                await _executar_com_floodwait(
                    lambda: client_obj.send_video(
                        destino_id, str(caminho), supports_streaming=True, **tkw_f
                    ),
                    cancel_event,
                    f"{rotulo} (mídia)",
                )
            else:
                await _executar_com_floodwait(
                    lambda: client_obj.send_photo(destino_id, str(caminho), **tkw_f),
                    cancel_event,
                    f"{rotulo} (mídia)",
                )
            tkw_m = _thread_kwargs(client_obj.send_message, reply_to)
            for i in range(0, len(caption_html), 3900):
                pedaco = caption_html[i : i + 3900]
                await _executar_com_floodwait(
                    lambda p=pedaco: client_obj.send_message(
                        destino_id, p, parse_mode=enums.ParseMode.HTML, **tkw_m
                    ),
                    cancel_event,
                    f"{rotulo} (texto)",
                )

    try:
        user_client = await state.garantir_user_client()

        source_id = int(params["source_id"])
        scope_mode = params.get("scope_mode", "all")
        topic_id = (
            int(params["topic_id"])
            if (scope_mode == "topic" and params.get("topic_id"))
            else None
        )
        dest_kind = params.get("dest_kind", "forum")
        eh_forum_dest = dest_kind == "forum"

        speed_cfg = params.get("speed") or {}
        org_batch_size = max(
            5, min(200, int(speed_cfg.get("batch_size") or LOTE_ENCAMINHAMENTO_ORG))
        )
        org_send_delay = max(0.05, min(5.0, float(speed_cfg.get("send_delay", 0.35))))
        org_batch_pause = max(0.0, min(30.0, float(speed_cfg.get("batch_pause", 2.5))))
        org_use_bots = bool(speed_cfg.get("use_bots", True))
        max_novas = speed_cfg.get("max_new_messages", LIMITE_NOVAS_MENSAGENS_ORG)
        if max_novas is not None:
            max_novas = max(1, int(max_novas))

        state.upload_status = {
            "running": True,
            "current_file": "Coletando módulos da origem...",
            "phase": "organizando",
            "file_pct": 0.0,
            "speed_mb": 0.0,
            "done": 0,
            "skipped": 0,
            "failed": 0,
            "total": 0,
        }
        state.emit("status", state.upload_status, force=True)

        source_chat, modulos, ignorados = await coletar_modulos_origem(
            user_client, source_id, topic_id=topic_id, only_pdf_mp4=True
        )
        if not modulos:
            state.log("Nenhum arquivo .pdf/.mp4 encontrado na origem selecionada.", "warn")
            return

        if params.get("order_mode") == "custom":
            ordem_keys = params.get("ordered_module_keys") or []
            mapa_mod = {m["key"]: m for m in modulos}
            modulos_ordenados = [mapa_mod[k] for k in ordem_keys if k in mapa_mod]
            restantes = [m for m in modulos if m["key"] not in set(ordem_keys)]
            modulos_ordenados.extend(restantes)
        else:
            modulos_ordenados = modulos

        total_itens = sum(len(m["items"]) for m in modulos_ordenados)
        if max_novas is not None:
            total_itens = min(total_itens, max_novas)

        state.upload_status["total"] = total_itens
        state.emit("status", state.upload_status, force=True)

        novo_nome = (params.get("new_channel_name") or "").strip() or (
            f"{getattr(source_chat, 'title', 'Canal')} organizado"
        )
        tipo_rotulo = "Grupo com Tópicos" if eh_forum_dest else "Canal"
        state.log(
            f"Criando {tipo_rotulo} '{novo_nome}' | {len(modulos_ordenados)} módulo(s) | "
            f"{total_itens} envio(s) | Bloco: {LOTE_ENCAMINHAMENTO_ORG} | Rajada: {org_batch_size}",
            "info",
        )

        if eh_forum_dest:
            dest_chat = await _criar_supergrupo_forum(
                user_client,
                novo_nome[:128],
                "Acervo organizado por tópicos (.pdf / .mp4)",
                params.get("forum_layout", "list"),
            )
            dest_id = int(dest_chat.id)
        else:
            res_create = await _executar_com_floodwait(
                lambda: user_client.invoke(
                    CreateChannel(
                        title=novo_nome[:128],
                        about="Acervo organizado automaticamente (.pdf / .mp4)",
                        broadcast=True,
                        megagroup=False,
                    )
                ),
                cancel_event,
                "criação do canal",
            )
            dest_id = _chat_id_from_raw(res_create.chats[0])
            dest_chat = await user_client.get_chat(dest_id)

        cache_topicos_org: Dict[str, int] = {}
        state.emit("dialogs_refresh", {})

        workers, org_bots = await _preparar_workers_organizar(
            user_client, source_chat, dest_chat, org_use_bots, cancel_event
        )
        worker_idx = 0
        envios_no_lote = 0

        def proximo_worker():
            nonlocal worker_idx
            w = workers[worker_idx % len(workers)]
            worker_idx += 1
            return w

        async def controlar_ritmo(peso: int = 1):
            nonlocal envios_no_lote
            envios_no_lote += peso
            if envios_no_lote >= org_batch_size:
                envios_no_lote = 0
                if org_batch_pause > 0:
                    state.log(
                        f"Rajada de {org_batch_size} concluída — pausa de {org_batch_pause:.1f}s...",
                        "info",
                    )
                    await asyncio.sleep(org_batch_pause)
            elif org_send_delay > 0:
                await asyncio.sleep(org_send_delay)

        root_pref = (
            re.sub(r"[^A-Z0-9_]", "", (params.get("root_tag_prefix") or "MOD").upper())
            or "MOD"
        )
        cover_cfg = params.get("cover") or {}
        end_cfg = params.get("end_cover") or {}
        tag_style = state.cfg.get("tag_style", "letras000")
        tag_prefix = state.cfg.get("tag_prefix", "AA")
        subpanel_cfg = params.get("subpanel") or {}
        lesson_cfg = params.get("lesson_tag") or {}
        subpanel_tpl = (subpanel_cfg.get("template") or "").strip()
        lesson_tpl = (lesson_cfg.get("template") or "").strip()

        if not eh_forum_dest:
            linhas_principais = "\n".join(
                f"#{root_pref}{i:02d} — {_html.escape(_limpar_nome_topico(m['title']))}"
                for i, m in enumerate(modulos_ordenados, start=1)
            )
            capa_html = _aplicar_bloco_html(
                linhas_principais, cover_cfg.get("main_hash_format", "blockquote")
            )
            if cover_cfg.get("use_text") and (cover_cfg.get("text") or "").strip():
                capa_html += "\n\n" + _aplicar_bloco_html(
                    cover_cfg["text"].strip(), cover_cfg.get("text_block_format", "none")
                )
            await _enviar_capa_no_destino(
                user_client,
                dest_id,
                cover_cfg.get("type", "none"),
                cover_cfg.get("path", ""),
                capa_html,
                "capa inicial",
                reply_to=None,
            )
            await controlar_ritmo()

        ids_encaminhados: set = set()
        global_tag_idx = 0
        novas_enviadas = 0
        atingiu_limite = False

        for idx_m, mod in enumerate(modulos_ordenados, start=1):
            if cancel_event.is_set() or atingiu_limite:
                break

            tag_principal = f"#{root_pref}{idx_m:02d}"
            itens_novos = []
            for idx_a, it in enumerate(mod["items"], start=1):
                if it["msg_id"] in ids_encaminhados:
                    state.upload_status["skipped"] += 1
                    continue
                if max_novas is not None and (novas_enviadas + len(itens_novos)) >= max_novas:
                    atingiu_limite = True
                    break
                tag_item = it.get("tag") or _gerar_tag_por_indice(
                    global_tag_idx, tag_style, tag_prefix, idx_m, idx_a
                )
                global_tag_idx += 1
                itens_novos.append((it, tag_item))

            if not itens_novos:
                continue

            nome_topico_limpo = _limpar_nome_topico(mod["title"])
            reply_topico = (
                await obter_ou_criar_topico(
                    user_client,
                    dest_chat,
                    dest_id,
                    nome_topico_limpo,
                    None,
                    cache_topicos_org,
                    forcar_forum=True,
                )
                if eh_forum_dest
                else None
            )

            if eh_forum_dest:
                marcador_base = f"{tag_principal} — {_html.escape(nome_topico_limpo)}"
                capa_topico_html = _aplicar_bloco_html(
                    marcador_base, cover_cfg.get("main_hash_format", "blockquote")
                )
                if cover_cfg.get("use_text") and (cover_cfg.get("text") or "").strip():
                    capa_topico_html += "\n\n" + _aplicar_bloco_html(
                        cover_cfg["text"].strip(), cover_cfg.get("text_block_format", "none")
                    )
                await _enviar_capa_no_destino(
                    user_client,
                    dest_id,
                    cover_cfg.get("type", "none"),
                    cover_cfg.get("path", ""),
                    capa_topico_html,
                    f"capa tópico {nome_topico_limpo}",
                    reply_to=reply_topico,
                )
                await controlar_ritmo()

            if subpanel_tpl:
                marcador_topico = _aplicar_bloco_html(
                    f"{tag_principal} — {_html.escape(nome_topico_limpo)}",
                    subpanel_cfg.get("block_format", "none"),
                )
                w_sum = proximo_worker()
                tkw_s = _thread_kwargs(w_sum["client"].send_message, reply_topico)
                await _executar_com_floodwait(
                    lambda cl=w_sum["client"], did=w_sum["dest_id"], p=marcador_topico: cl.send_message(
                        did, p, parse_mode=enums.ParseMode.HTML, **tkw_s
                    ),
                    cancel_event,
                    f"tópico {nome_topico_limpo}",
                )
                await controlar_ritmo()

            for start_i in range(0, len(itens_novos), LOTE_ENCAMINHAMENTO_ORG):
                if cancel_event.is_set():
                    raise asyncio.CancelledError()

                bloco = itens_novos[start_i : start_i + LOTE_ENCAMINHAMENTO_ORG]
                msg_ids_bloco = [it["msg_id"] for it, _ in bloco]

                msgs_orig = await _executar_com_floodwait(
                    lambda ids=msg_ids_bloco: user_client.get_messages(source_chat.id, ids),
                    cancel_event,
                    f"leitura bloco ({len(msg_ids_bloco)} msgs)",
                )
                if not isinstance(msgs_orig, list):
                    msgs_orig = [msgs_orig] if msgs_orig else []
                mapa_msgs = {
                    m.id: m for m in msgs_orig if m and _extrair_info_midia_pyro(m) is not None
                }

                for offset, (it, tag_aula) in enumerate(bloco, start=1):
                    if cancel_event.is_set():
                        raise asyncio.CancelledError()

                    orig_msg = mapa_msgs.get(it["msg_id"])
                    if not orig_msg:
                        state.upload_status["skipped"] += 1
                        continue

                    if lesson_tpl:
                        w_tag = proximo_worker()
                        tag_raw = (
                            lesson_tpl.replace("{tag_aula}", tag_aula)
                            .replace("{tag}", tag_aula)
                            .replace("{tag_principal}", tag_principal)
                            .replace("{subpasta}", _html.escape(nome_topico_limpo))
                            .replace("{nome}", _html.escape(it["name"]))
                            .replace("{indice}", str(start_i + offset))
                        )
                        tag_html = _aplicar_bloco_html(
                            tag_raw, lesson_cfg.get("block_format", "none")
                        )
                        tkw_t = _thread_kwargs(w_tag["client"].send_message, reply_topico)
                        await _executar_com_floodwait(
                            lambda cl=w_tag["client"], did=w_tag["dest_id"], txt=tag_html: cl.send_message(
                                did, txt, parse_mode=enums.ParseMode.HTML, **tkw_t
                            ),
                            cancel_event,
                            f"tag {it['name']}",
                        )
                        await controlar_ritmo()

                    minfo = _extrair_info_midia_pyro(orig_msg) or {}
                    eh_vid = bool(
                        getattr(orig_msg, "video", None)
                        or (minfo.get("ext") or "").lower() in VIDEO_EXTS
                    )
                    legenda_orig = (
                        getattr(orig_msg, "caption", None)
                        or getattr(orig_msg, "text", None)
                        or ""
                    )
                    legenda_limpa = _limpar_legenda_midia(legenda_orig, eh_video=eh_vid)
                    legenda_html = _html.escape(legenda_limpa) if legenda_limpa else ""

                    try:
                        await _org_enviar_midia_limpa(
                            user_client,
                            source_chat.id,
                            dest_id,
                            orig_msg,
                            legenda_html,
                            cancel_event,
                            f"cópia {it['name']}",
                            reply_to=reply_topico,
                        )
                        ids_encaminhados.add(orig_msg.id)
                        novas_enviadas += 1
                        state.upload_status["done"] = novas_enviadas
                        state.upload_status["current_file"] = (
                            f"[{nome_topico_limpo}] {it['name']}"
                        )
                        state.upload_status["file_pct"] = min(
                            100.0, (novas_enviadas / max(1, total_itens)) * 100.0
                        )
                        state.emit("status", state.upload_status)
                        await controlar_ritmo()
                    except asyncio.CancelledError:
                        raise
                    except Exception as e_fwd:
                        state.upload_status["failed"] += 1
                        state.log(f"Falha ao copiar '{it['name']}': {e_fwd}", "error")

                mapa_msgs.clear()
                gc.collect()

            if eh_forum_dest and end_cfg.get("enabled") and not cancel_event.is_set():
                end_topico_html = ""
                if end_cfg.get("use_text") and (end_cfg.get("text") or "").strip():
                    end_topico_html = _aplicar_bloco_html(
                        end_cfg["text"].strip(), end_cfg.get("text_block_format", "none")
                    )
                await _enviar_capa_no_destino(
                    user_client,
                    dest_id,
                    end_cfg.get("type", "none"),
                    end_cfg.get("path", ""),
                    end_topico_html,
                    f"capa final tópico {nome_topico_limpo}",
                    reply_to=reply_topico,
                )

        if not eh_forum_dest and end_cfg.get("enabled") and not cancel_event.is_set():
            end_html = ""
            if end_cfg.get("use_text") and (end_cfg.get("text") or "").strip():
                end_html = _aplicar_bloco_html(
                    end_cfg["text"].strip(), end_cfg.get("text_block_format", "none")
                )
            await _enviar_capa_no_destino(
                user_client,
                dest_id,
                end_cfg.get("type", "none"),
                end_cfg.get("path", ""),
                end_html,
                "capa final",
                reply_to=None,
            )

        state.log(
            f"Organização concluída em '{novo_nome}': {novas_enviadas} mensagem(ns) nova(s) "
            f"encaminhada(s) (ignorados fora de .pdf/.mp4: {ignorados}).",
            "ok",
        )

    except asyncio.CancelledError:
        state.log("Organização cancelada com segurança.", "warn")
    except Exception as e:
        logging.exception("Erro em executar_tarefa_organizar")
        state.log(f"Erro na organização: {e}", "error")
    finally:
        for _, b_client in org_bots:
            try:
                await asyncio.wait_for(b_client.stop(), timeout=2.0)
            except Exception:
                pass
        if state.ghost:
            try:
                await state.ghost.forcar_offline()
            except Exception:
                pass
        gc.collect()
        if run_id == state.active_run_id:
            state.upload_status["running"] = False
            state.upload_status["speed_mb"] = 0.0
            state.upload_status["phase"] = (
                "cancelado" if cancel_event.is_set() else "concluido"
            )
            state.emit("status", state.upload_status, force=True)
            state.upload_task = None


# ======================== ROTAS HTTP & WEBSOCKET ========================


def exigir_auth(handler):
    async def wrapper(request: web.Request):
        tok = request.headers.get("X-Auth-Token", "")
        if not tok or tok not in state.tokens:
            return web.json_response(
                {"error": "Sessão bloqueada. Faça login novamente."}, status=401
            )
        return await handler(request)

    return wrapper


async def handle_index(request: web.Request):
    return web.FileResponse(STATIC_DIR / "index.html", headers={"Cache-Control": "no-store"})


async def handle_css(request: web.Request):
    return web.FileResponse(STATIC_DIR / "style.css", headers={"Cache-Control": "no-store"})


async def handle_auth_status(request: web.Request):
    tok = request.headers.get("X-Auth-Token", "")
    unlocked = bool(tok and tok in state.tokens)
    authorized = False
    account = state.account_info

    if state.cfg.get("api_id") and state.cfg.get("api_hash"):
        try:
            account = await state.atualizar_diagnostico_conta()
            authorized = True
        except Exception:
            authorized = False

    return web.json_response(
        {
            "authorized": authorized,
            "unlocked": unlocked,
            "api_id": state.cfg.get("api_id", ""),
            "session_name": state.cfg.get("session_name", "conta_principal"),
            "ghost_mode": bool(state.cfg.get("ghost_mode", True)),
            "use_progress_db": bool(state.cfg.get("use_progress_db", True)),
            "enable_tables": bool(state.cfg.get("enable_tables", True)),
            "enable_topics": bool(state.cfg.get("enable_topics", True)),
            "tag_style": state.cfg.get("tag_style", "letras000"),
            "tag_prefix": state.cfg.get("tag_prefix", "AA"),
            "pin_general_table": bool(state.cfg.get("pin_general_table", True)),
            "tag_blockquote": bool(state.cfg.get("tag_blockquote", True)),
            "encoder": state.encoder,
            "account": account,
        }
    )


async def handle_send_code(request: web.Request):
    body = await request.json()
    api_id = str(body.get("api_id") or "").strip()
    api_hash = str(body.get("api_hash") or "").strip()
    session_name = re.sub(
        r"[^a-zA-Z0-9_-]", "_", str(body.get("session_name") or "conta_principal")
    )
    phone = str(body.get("phone") or "").strip()

    if not api_id or not api_hash or not phone:
        return web.json_response({"error": "Preencha API ID, API Hash e Telefone."}, status=400)

    state.cfg["api_id"] = int(api_id)
    state.cfg["api_hash"] = api_hash
    state.cfg["session_name"] = session_name
    salvar_config(state.cfg)

    if state.pending_auth_client:
        try:
            await state.pending_auth_client.disconnect()
        except Exception:
            pass
        state.pending_auth_client = None

    if state.user_client:
        try:
            await state.user_client.stop()
        except Exception:
            pass
        state.user_client = None

    client = _build_pyro_client(
        session_name=session_name,
        api_id=int(api_id),
        api_hash=api_hash,
    )
    await client.connect()

    try:
        await client.get_me()
        state.user_client = client
        await state.atualizar_diagnostico_conta()
        return web.json_response({"already_authorized": True})
    except Exception:
        pass

    sent = await client.send_code(phone)
    state.pending_auth_client = client
    state.pending_phone = phone
    state.pending_phone_code_hash = sent.phone_code_hash
    return web.json_response({"already_authorized": False})


async def handle_verify_code(request: web.Request):
    body = await request.json()
    code = str(body.get("code") or "").strip()
    client = state.pending_auth_client
    if not client:
        return web.json_response({"error": "Envie o código primeiro."}, status=400)

    try:
        await client.sign_in(state.pending_phone, state.pending_phone_code_hash, code)
        state.user_client = client
        state.pending_auth_client = None
        await state.atualizar_diagnostico_conta()
        return web.json_response({"need_password": False})
    except SessionPasswordNeeded:
        return web.json_response({"need_password": True})
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


async def handle_verify_password(request: web.Request):
    body = await request.json()
    pwd = str(body.get("password") or "")
    client = state.pending_auth_client
    if not client:
        return web.json_response({"error": "Fluxo de login não iniciado."}, status=400)

    try:
        await client.check_password(pwd)
        state.user_client = client
        state.pending_auth_client = None
        await state.atualizar_diagnostico_conta()
        return web.json_response({"ok": True})
    except PasswordHashInvalid:
        return web.json_response({"error": "Senha 2FA incorreta."}, status=400)
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


async def handle_unlock(request: web.Request):
    body = await request.json()
    sym = str(body.get("symbol") or "").strip().lower()
    if sym not in {"x", "✕", "×", "✖"}:
        return web.json_response(
            {"error": "Confirme o símbolo ✕ (ou digite x) para entrar."}, status=403
        )

    try:
        await state.atualizar_diagnostico_conta()
    except Exception as e:
        return web.json_response(
            {"error": f"Conta Telegram não autenticada: {e}"}, status=400
        )

    tok = secrets.token_hex(24)
    state.tokens.add(tok)
    return web.json_response({"token": tok})


async def handle_logout(request: web.Request):
    tok = request.headers.get("X-Auth-Token", "")
    state.tokens.discard(tok)
    return web.json_response({"ok": True})


@exigir_auth
async def handle_ghost(request: web.Request):
    body = await request.json()
    enabled = bool(body.get("ghost_mode", True))
    state.cfg["ghost_mode"] = enabled
    salvar_config(state.cfg)
    if state.ghost:
        state.ghost.enabled = enabled
        if enabled:
            await state.ghost.forcar_offline()
    return web.json_response({"ghost_mode": enabled})


@exigir_auth
async def handle_progress_stats(request: web.Request):
    db = ProgressDB(DB_FILE)
    try:
        return web.json_response(db.stats())
    finally:
        db.close()


@exigir_auth
async def handle_progress_clear(request: web.Request):
    db = ProgressDB(DB_FILE)
    try:
        db.limpar()
        return web.json_response({"ok": True})
    finally:
        db.close()


@exigir_auth
async def handle_presets_get(request: web.Request):
    return web.json_response(
        {
            "presets": state.cfg.get("presets", []),
            "active_preset_id": state.cfg.get("active_preset_id", ""),
        }
    )


@exigir_auth
async def handle_presets_save(request: web.Request):
    body = await request.json()
    pid = str(body.get("id") or "").strip() or f"preset_{secrets.token_hex(4)}"
    body["id"] = pid
    presets = state.cfg.get("presets", [])
    for idx, p in enumerate(presets):
        if p["id"] == pid:
            presets[idx] = body
            break
    else:
        presets.append(body)
    state.cfg["presets"] = presets
    state.cfg["active_preset_id"] = pid
    salvar_config(state.cfg)
    return web.json_response({"presets": presets, "active_preset_id": pid})


@exigir_auth
async def handle_presets_select(request: web.Request):
    body = await request.json()
    state.cfg["active_preset_id"] = str(body.get("id") or "")
    salvar_config(state.cfg)
    return web.json_response({"ok": True})


@exigir_auth
async def handle_presets_delete(request: web.Request):
    pid = request.match_info["pid"]
    presets = [p for p in state.cfg.get("presets", []) if p["id"] != pid]
    if not presets:
        return web.json_response(
            {"error": "Mantenha pelo menos um padrão cadastrado."}, status=400
        )
    state.cfg["presets"] = presets
    if state.cfg.get("active_preset_id") == pid:
        state.cfg["active_preset_id"] = presets[0]["id"]
    salvar_config(state.cfg)
    return web.json_response(
        {"presets": presets, "active_preset_id": state.cfg["active_preset_id"]}
    )


@exigir_auth
async def handle_bots_get(request: web.Request):
    return web.json_response({"bots": state.cfg.get("bots", [])})


@exigir_auth
async def handle_bots_add(request: web.Request):
    body = await request.json()
    nome = str(body.get("nome") or "").strip()
    token = str(body.get("token") or "").strip()
    if not nome or not token:
        return web.json_response({"error": "Informe apelido e token do bot."}, status=400)
    bots = state.cfg.get("bots", [])
    bots.append(
        {
            "nome": nome,
            "token": token,
            "username": str(body.get("username") or "").strip(),
            "ativo": True,
        }
    )
    state.cfg["bots"] = bots
    salvar_config(state.cfg)
    return web.json_response({"bots": bots})


@exigir_auth
async def handle_bots_update(request: web.Request):
    idx = int(request.match_info["idx"])
    body = await request.json()
    bots = state.cfg.get("bots", [])
    if idx < 0 or idx >= len(bots):
        return web.json_response({"error": "Bot não encontrado."}, status=404)
    for k in ("nome", "token", "username", "ativo"):
        if k in body:
            bots[idx][k] = body[k]
    salvar_config(state.cfg)
    return web.json_response({"bots": bots})


@exigir_auth
async def handle_bots_delete(request: web.Request):
    idx = int(request.match_info["idx"])
    bots = state.cfg.get("bots", [])
    if idx < 0 or idx >= len(bots):
        return web.json_response({"error": "Bot não encontrado."}, status=404)
    bots.pop(idx)
    salvar_config(state.cfg)
    return web.json_response({"bots": bots})


@exigir_auth
async def handle_dialogs(request: web.Request):
    try:
        client = await state.garantir_user_client()
        dialogs = []
        async for d in client.get_dialogs(limit=120):
            chat = d.chat
            ctype = getattr(chat, "type", None)
            if ctype in CHANNEL_LIKE_TYPES:
                tipo = (
                    "Fórum"
                    if getattr(chat, "is_forum", False)
                    else ("Grupo" if ctype == enums.ChatType.SUPERGROUP else "Canal")
                )
            elif ctype == enums.ChatType.GROUP:
                tipo = "Grupo"
            else:
                continue
            dialogs.append(
                {
                    "id": int(chat.id),
                    "name": getattr(chat, "title", None) or str(chat.id),
                    "type": tipo,
                }
            )
        if state.ghost:
            await state.ghost.forcar_offline()
        return web.json_response({"dialogs": dialogs})
    except Exception as e:
        logging.exception("Erro ao listar diálogos no Pyrogram")
        return web.json_response({"error": str(e)}, status=400)


@exigir_auth
async def handle_scan_local(request: web.Request):
    body = await request.json()
    raiz = Path(str(body.get("root_path") or "").strip().strip('"')).resolve()
    modo = body.get("org_mode", "subpastas")
    try:
        plano = escanear_por_topicos(raiz, modo)
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)

    grupos = []
    total_arquivos = 0
    total_mini = 0
    total_bytes = 0
    for nome_topico, secoes in plano:
        qtd_top = 0
        bytes_top = 0
        total_mini += len(secoes)
        for _, arqs in secoes:
            qtd_top += len(arqs)
            bytes_top += sum(a.stat().st_size for a in arqs)
        total_arquivos += qtd_top
        total_bytes += bytes_top
        grupos.append(
            {
                "pasta": nome_topico or (raiz.name or "Geral"),
                "qtd": qtd_top,
                "tamanho": formatar_tamanho(bytes_top),
            }
        )

    return web.json_response(
        {
            "total_arquivos": total_arquivos,
            "total_grupos": len(grupos),
            "total_mini_tabelas": total_mini,
            "tamanho_total": formatar_tamanho(total_bytes),
            "grupos": grupos,
        }
    )


@exigir_auth
async def handle_check_remote(request: web.Request):
    body = await request.json()
    try:
        dest_raw = str(body.get("dest_id") or "").strip()
        if not dest_raw:
            return web.json_response(
                {"error": "Selecione um canal ou grupo de destino antes de escanear."},
                status=400,
            )
        dest_id = int(dest_raw)
        client = await state.garantir_user_client()
        raiz = Path(str(body.get("root_path") or "").strip().strip('"')).resolve()
        modo = body.get("org_mode", "subpastas")
        state.log("Iniciando scanner do destino no Telegram...", "info")
        res = await escanear_arquivos_no_destino(
            client, dest_id, raiz, modo, max_messages=None
        )
        state.log(
            f"Scanner concluído ({res['scanned_messages']} msgs): {res['existing_count']} de "
            f"{res['total_local']} arquivo(s) já estão em '{res['dest_name']}' "
            f"({res['new_count']} novos). Clique em Iniciar Upload para começar.",
            "ok",
        )
        return web.json_response(res)
    except Exception as e:
        logging.exception("Erro no scanner remoto")
        state.log(f"Erro no scanner do destino: {e}", "error")
        return web.json_response({"error": str(e)}, status=400)


@exigir_auth
async def handle_upload_start(request: web.Request):
    if state.upload_task and not state.upload_task.done():
        return web.json_response(
            {"error": "Já existe uma tarefa em andamento."}, status=409
        )
    params = await request.json()
    state.cancel_event.clear()
    state.active_run_id += 1
    run_id = state.active_run_id
    state.upload_task = asyncio.create_task(executar_tarefa_upload(params, run_id))
    return web.json_response({"started": True, "run_id": run_id})


@exigir_auth
async def handle_upload_stop(request: web.Request):
    task = state.upload_task
    state.cancel_event.set()
    state.active_run_id += 1

    if task and not task.done():
        task.cancel()
        try:
            await asyncio.wait_for(asyncio.shield(task), timeout=2.5)
        except (asyncio.CancelledError, asyncio.TimeoutError, Exception):
            pass

    state.upload_task = None
    state.upload_status = criar_status_limpo("cancelado")
    state.emit("status", state.upload_status, force=True)
    return web.json_response({"stopped": True})


@exigir_auth
async def handle_organize_topics(request: web.Request):
    try:
        src_id = int(request.query.get("source_id", "0"))
        client = await state.garantir_user_client()
        chat = await client.get_chat(src_id)
        eh_forum = bool(getattr(chat, "is_forum", False))
        topics = await listar_topicos_forum(client, chat) if eh_forum else []
        return web.json_response({"is_forum": eh_forum, "topics": topics})
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


@exigir_auth
async def handle_organize_modules(request: web.Request):
    try:
        src_id = int(request.query.get("source_id", "0"))
        topic_raw = request.query.get("topic_id")
        topic_id = int(topic_raw) if topic_raw else None
        client = await state.garantir_user_client()
        _, modulos, ignorados = await coletar_modulos_origem(
            client, src_id, topic_id=topic_id, only_pdf_mp4=True
        )
        resumo = [
            {
                "key": m["key"],
                "title": m["title"],
                "count": m["count"],
                "sampleLessons": m["sampleLessons"],
            }
            for m in modulos
        ]
        return web.json_response({"modules": resumo, "ignored_non_pdf_mp4": ignorados})
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


@exigir_auth
async def handle_organize_start(request: web.Request):
    if state.upload_task and not state.upload_task.done():
        return web.json_response(
            {"error": "Já existe uma tarefa em andamento."}, status=409
        )
    params = await request.json()
    state.cancel_event.clear()
    state.active_run_id += 1
    run_id = state.active_run_id
    state.upload_task = asyncio.create_task(executar_tarefa_organizar(params, run_id))
    return web.json_response({"started": True, "run_id": run_id})


async def handle_ws(request: web.Request):
    tok = request.query.get("token", "")
    if not tok or tok not in state.tokens:
        return web.Response(status=401, text="Unauthorized")

    ws = web.WebSocketResponse(heartbeat=25.0)
    await ws.prepare(request)
    state.ws_clients.add(ws)

    try:
        await ws.send_str(
            json.dumps({"type": "logs_init", "data": state.logs[-100:]}, ensure_ascii=False)
        )
        await ws.send_str(
            json.dumps({"type": "status", "data": state.upload_status}, ensure_ascii=False)
        )
        async for _ in ws:
            pass
    except asyncio.CancelledError:
        pass
    finally:
        state.ws_clients.discard(ws)
    return ws


# ======================== INICIALIZAÇÃO DO SERVIDOR ========================


async def on_shutdown(app: web.Application):
    state.cancel_event.set()
    if state.upload_task and not state.upload_task.done():
        state.upload_task.cancel()
        try:
            await asyncio.wait_for(state.upload_task, timeout=2.0)
        except Exception:
            pass
    for t in list(state._bg_tasks):
        if not t.done():
            t.cancel()
    if state._bg_tasks:
        await asyncio.gather(*list(state._bg_tasks), return_exceptions=True)
    for ws in list(state.ws_clients):
        try:
            await ws.close()
        except Exception:
            pass
    if state.user_client and getattr(state.user_client, "is_connected", False):
        try:
            await asyncio.wait_for(state.user_client.stop(), timeout=2.0)
        except Exception:
            pass


def criar_app() -> web.Application:
    app = web.Application(client_max_size=16 * 1024 * 1024)
    app.on_shutdown.append(on_shutdown)

    app.router.add_get("/", handle_index)
    app.router.add_get("/style.css", handle_css)
    app.router.add_get("/ws", handle_ws)

    app.router.add_get("/api/auth/status", handle_auth_status)
    app.router.add_post("/api/auth/send_code", handle_send_code)
    app.router.add_post("/api/auth/verify_code", handle_verify_code)
    app.router.add_post("/api/auth/verify_password", handle_verify_password)
    app.router.add_post("/api/auth/unlock", handle_unlock)
    app.router.add_post("/api/auth/logout", handle_logout)

    app.router.add_post("/api/account/ghost", handle_ghost)
    app.router.add_get("/api/progress/stats", handle_progress_stats)
    app.router.add_post("/api/progress/clear", handle_progress_clear)

    app.router.add_get("/api/presets", handle_presets_get)
    app.router.add_post("/api/presets", handle_presets_save)
    app.router.add_post("/api/presets/select", handle_presets_select)
    app.router.add_delete("/api/presets/{pid}", handle_presets_delete)

    app.router.add_get("/api/bots", handle_bots_get)
    app.router.add_post("/api/bots", handle_bots_add)
    app.router.add_put("/api/bots/{idx}", handle_bots_update)
    app.router.add_delete("/api/bots/{idx}", handle_bots_delete)

    app.router.add_get("/api/dialogs", handle_dialogs)
    app.router.add_post("/api/scan", handle_scan_local)
    app.router.add_post("/api/upload/check_remote", handle_check_remote)
    app.router.add_post("/api/upload/start", handle_upload_start)
    app.router.add_post("/api/upload/stop", handle_upload_stop)

    app.router.add_get("/api/organize/topics", handle_organize_topics)
    app.router.add_get("/api/organize/modules", handle_organize_modules)
    app.router.add_post("/api/organize/start", handle_organize_start)

    return app


if __name__ == "__main__":
    print("✕ Telegram Uploader Pro (Pyrogram) — rodando em http://127.0.0.1:8080")
    web.run_app(criar_app(), host="127.0.0.1", port=8080)