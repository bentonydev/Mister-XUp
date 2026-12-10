#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Telegram Uploader Pro — Backend completo (master.py)
Compatível com static/index.html e static/style.css.
Otimizado para baixo uso de RAM, partições secundárias (NTFS/exFAT) e envio em lotes de 100 no Organizar.
"""

import asyncio
import gc
import hashlib
import html as _html
import inspect
import json
import logging
import math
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
from telethon import TelegramClient, utils
from telethon.errors import (
    FloodWaitError,
    PasswordHashInvalidError,
    SessionPasswordNeededError,
)
from telethon.tl.functions.account import UpdateStatusRequest
from telethon.tl.functions.channels import (
    CreateChannelRequest,
    EditAdminRequest,
    InviteToChannelRequest,
    ToggleForumRequest,
)
from telethon.tl.functions.messages import MigrateChatRequest
from telethon.tl.functions.upload import SaveBigFilePartRequest, SaveFilePartRequest
from telethon.tl.types import (
    Channel,
    Chat,
    ChatAdminRights,
    DocumentAttributeFilename,
    DocumentAttributeSticker,
    DocumentAttributeVideo,
    InputFile,
    InputFileBig,
    InputStickerSetEmpty,
)

try:
    from telethon.tl.functions.messages import CreateForumTopicRequest, GetForumTopicsRequest
except ImportError:
    from telethon.tl.functions.channels import CreateForumTopicRequest, GetForumTopicsRequest

# ======================== CONFIGURAÇÃO GLOBAL ========================

BASE_DIR = Path(__file__).resolve().parent
STATIC_DIR = BASE_DIR / "static"
SESSIONS_DIR = BASE_DIR / "sessoes"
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

# Quantidade de mensagens lidas e encaminhadas por bloco no Organizar (limite nativo do Telegram = 100)
LOTE_ENCAMINHAMENTO_ORG = 100
# Deixe None para organizar todo o canal em blocos de 100, ou defina 100 para encerrar após 100 novas
LIMITE_NOVAS_MENSAGENS_ORG: Optional[int] = None

FORUM_USES_PEER = "peer" in inspect.signature(GetForumTopicsRequest.__init__).parameters
CREATE_TOPIC_USES_PEER = "peer" in inspect.signature(CreateForumTopicRequest.__init__).parameters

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


def eh_pdf_ou_mp4_msg(msg) -> bool:
    f = getattr(msg, "file", None)
    if not f:
        return False
    ext = (getattr(f, "ext", "") or "").lower()
    if not ext and getattr(f, "name", None):
        ext = Path(f.name).suffix.lower()
    mime = (getattr(f, "mime_type", "") or "").lower()
    return ext in {".pdf", ".mp4"} or mime in {"application/pdf", "video/mp4"}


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


def _link_mensagem(entity, msg_id: int) -> str:
    uname = getattr(entity, "username", None)
    if uname:
        return f"https://t.me/{uname}/{msg_id}"
    raw_id = getattr(entity, "id", 0)
    return f"https://t.me/c/{raw_id}/{msg_id}"


# ======================== CONFIGURAÇÃO JSON ========================


def carregar_config() -> dict:
    padrao = {
        "api_id": "",
        "api_hash": "",
        "session_name": "conta_principal",
        "ghost_mode": True,
        "use_progress_db": True,
        "enable_tables": True,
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
    def __init__(self, client: TelegramClient, enabled: bool = True):
        self.client = client
        self.enabled = enabled
        self._last_ts = 0.0

    async def forcar_offline(self):
        if not self.enabled or not self.client.is_connected():
            return
        agora = time.monotonic()
        if agora - self._last_ts < 4.0:
            return
        self._last_ts = agora
        try:
            await asyncio.wait_for(self.client(UpdateStatusRequest(offline=True)), timeout=4.0)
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


# ======================== FAST TELETHON (POOL COM TIMEOUT) ========================


class FastSenderPool:
    def __init__(self, client: TelegramClient, connection_count: int = 4):
        self.client = client
        self.connection_count = max(1, min(8, int(connection_count)))
        self.senders: list = []
        self.disabled = self.connection_count <= 1
        self._init_lock = asyncio.Lock()

    async def _criar_sender(self):
        dc_id = self.client.session.dc_id
        return await self.client._create_exported_sender(dc_id)

    async def ensure_ready(self) -> bool:
        if self.disabled or self.connection_count <= 1:
            return False
        async with self._init_lock:
            if len(self.senders) == self.connection_count:
                return True
            try:
                faltantes = self.connection_count - len(self.senders)
                novos = await asyncio.wait_for(
                    asyncio.gather(*(self._criar_sender() for _ in range(faltantes))),
                    timeout=15.0,
                )
                self.senders.extend(novos)
                return True
            except Exception as e:
                logging.warning(f"FastSenderPool fallback: {e}")
                state.log(
                    "FastTelethon demorou para responder; alternando para envio padrão (128 KB).",
                    "warn",
                )
                self.disabled = True
                await self.disconnect_all()
                return False

    async def upload_file_parallel(
        self,
        arquivo: Path,
        cancel_event: asyncio.Event,
        progress_callback=None,
    ):
        file_size = arquivo.stat().st_size
        if file_size < 1024 * 1024 or not await self.ensure_ready():
            return await self.client.upload_file(
                str(arquivo), part_size_kb=128, progress_callback=progress_callback
            )

        part_size = 512 * 1024
        part_count = (file_size + part_size - 1) // part_size
        is_big = file_size > 10 * 1024 * 1024
        file_id = secrets.randbits(63)
        hash_md5 = hashlib.md5() if not is_big else None

        queue: asyncio.Queue = asyncio.Queue(maxsize=self.connection_count * 2)
        enviados = 0
        lock_prog = asyncio.Lock()
        erro_worker: List[Exception] = []

        async def leitor():
            with open(arquivo, "rb") as fp:
                idx = 0
                while True:
                    if cancel_event.is_set() or erro_worker:
                        break
                    chunk = fp.read(part_size)
                    if not chunk:
                        break
                    if hash_md5 is not None:
                        hash_md5.update(chunk)
                    await queue.put((idx, chunk))
                    idx += 1
            for _ in self.senders:
                await queue.put(None)

        async def worker(sender):
            nonlocal enviados
            while True:
                item = await queue.get()
                if item is None:
                    queue.task_done()
                    break
                idx, chunk = item
                try:
                    if cancel_event.is_set():
                        raise asyncio.CancelledError()
                    req = (
                        SaveBigFilePartRequest(file_id, idx, part_count, chunk)
                        if is_big
                        else SaveFilePartRequest(file_id, idx, chunk)
                    )
                    for tent in range(4):
                        try:
                            await asyncio.wait_for(sender.send(req), timeout=30.0)
                            break
                        except FloodWaitError as fe:
                            await asyncio.sleep(fe.seconds + 1)
                        except Exception:
                            if tent == 3:
                                raise
                            await asyncio.sleep(1.5)

                    async with lock_prog:
                        enviados += len(chunk)
                        if progress_callback:
                            res = progress_callback(min(enviados, file_size), file_size)
                            if inspect.isawaitable(res):
                                await res
                except Exception as exc:
                    erro_worker.append(exc)
                finally:
                    queue.task_done()

        try:
            await asyncio.gather(leitor(), *(worker(s) for s in self.senders))
        except Exception:
            await self.disconnect_all()
            self.disabled = True
            raise

        if cancel_event.is_set():
            raise asyncio.CancelledError()
        if erro_worker:
            self.disabled = True
            await self.disconnect_all()
            state.log(
                f"Falha no FastTelethon ({erro_worker[0]}). Reenviando no modo padrão (128 KB)...",
                "warn",
            )
            return await self.client.upload_file(
                str(arquivo), part_size_kb=128, progress_callback=progress_callback
            )

        if is_big:
            return InputFileBig(file_id, part_count, arquivo.name)
        return InputFile(file_id, part_count, arquivo.name, hash_md5.hexdigest())

    async def disconnect_all(self):
        for s in self.senders:
            try:
                await asyncio.wait_for(s.disconnect(), timeout=2.0)
            except Exception:
                pass
        self.senders.clear()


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
        if destino.is_file() and destino.stat().st_size > 0:
            return destino
    except Exception:
        pass
    return None


def preparar_imagem_thumb(origem: Path, destino: Path) -> Optional[Path]:
    try:
        with Image.open(origem) as im:
            im = im.convert("RGB")
            im.thumbnail((320, 320))
            im.save(destino, "JPEG", quality=85)
        return destino if destino.is_file() else None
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
        self.logs: List[dict] = []
        self.user_client: Optional[TelegramClient] = None
        self.pending_auth_client: Optional[TelegramClient] = None
        self.pending_phone: str = ""
        self.ghost: Optional[GhostManager] = None
        self.account_info: Optional[dict] = None
        self.upload_task: Optional[asyncio.Task] = None
        self.cancel_event = asyncio.Event()
        self.active_run_id = 0
        self.upload_status = criar_status_limpo("idle")
        self._last_status_emit = 0.0

    def emit(self, ev_type: str, data, force: bool = False):
        if ev_type == "status" and not force:
            agora = time.monotonic()
            if agora - self._last_status_emit < 0.25:
                return
            self._last_status_emit = agora
        payload = json.dumps({"type": ev_type, "data": data}, ensure_ascii=False)
        for ws in list(self.ws_clients):
            if ws.closed:
                self.ws_clients.discard(ws)
                continue
            asyncio.create_task(self._safe_ws_send(ws, payload))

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

    async def garantir_user_client(self) -> TelegramClient:
        if self.user_client and self.user_client.is_connected():
            if await self.user_client.is_user_authorized():
                return self.user_client

        api_id = self.cfg.get("api_id")
        api_hash = self.cfg.get("api_hash")
        session_name = self.cfg.get("session_name") or "conta_principal"
        if not api_id or not api_hash:
            raise RuntimeError("Conta Telegram não configurada.")

        session_path = str(SESSIONS_DIR / session_name)
        if self.user_client is None:
            self.user_client = TelegramClient(
                session_path,
                int(api_id),
                str(api_hash),
                flood_sleep_threshold=30,
                connection_retries=5,
                retry_delay=2,
                auto_reconnect=True,
            )
        if not self.user_client.is_connected():
            await asyncio.wait_for(self.user_client.connect(), timeout=20.0)
        if not await self.user_client.is_user_authorized():
            raise RuntimeError("Sessão do Telegram não autorizada. Faça login novamente.")

        self.ghost = GhostManager(self.user_client, bool(self.cfg.get("ghost_mode", True)))
        return self.user_client

    async def atualizar_diagnostico_conta(self) -> Optional[dict]:
        client = await self.garantir_user_client()
        me = await asyncio.wait_for(client.get_me(), timeout=15.0)
        is_premium = bool(getattr(me, "premium", False))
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


def escanear_por_topicos(raiz: Path, modo: str = "subpastas") -> List[Tuple[Optional[str], List[Tuple[str, List[Path]]]]]:
    """
    Retorna lista de (nome_topico, [(nome_secao, [Path, ...]), ...]) em ordem natural crescente.
    """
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

    # Arquivos diretamente soltos na raiz
    soltos = [
        p for p in sorted(raiz.iterdir(), key=lambda x: natural_sort_key(x.name))
        if p.is_file() and not p.name.startswith(".")
    ]
    if soltos:
        plano.append((None, [(raiz.name or "Geral", soltos)]))

    # Subpastas de 1º nível = Tópicos
    subdirs = [
        p for p in sorted(raiz.iterdir(), key=lambda x: natural_sort_key(x.name))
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
            sec_nome = top_dir.name if rel_sub == "." else rel_sub.replace("\\", " / ").replace("/", " / ")
            secoes_top.append((sec_nome, arqs))
        if secoes_top:
            plano.append((top_dir.name, secoes_top))

    return plano


def _gerar_tag_por_indice(idx: int, style: str, prefix: str, mod_idx: int = 1, aula_idx: int = 1) -> str:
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


def _gerar_mapa_tags(plano_topicos, raiz: Path, tag_style: str, tag_prefix: str) -> Dict[str, str]:
    mapa: Dict[str, str] = {}
    global_idx = 0
    mod_idx = 0
    for _, secoes in plano_topicos:
        for _, arqs in secoes:
            mod_idx += 1
            for aula_idx, arq in enumerate(arqs, start=1):
                rel = str(arq.relative_to(raiz))
                mapa[rel] = _gerar_tag_por_indice(global_idx, tag_style, tag_prefix, mod_idx, aula_idx)
                global_idx += 1
    return mapa


# ======================== TÓPICOS E SCANNER REMOTO ========================


async def listar_topicos_forum(user_client: TelegramClient, entity) -> List[dict]:
    if not (isinstance(entity, Channel) and getattr(entity, "forum", False)):
        return []

    input_ent = await user_client.get_input_entity(entity)
    kw = {"peer": input_ent} if FORUM_USES_PEER else {"channel": input_ent}
    topicos: List[dict] = []

    try:
        res = await asyncio.wait_for(
            user_client(
                GetForumTopicsRequest(
                    **kw,
                    offset_date=None,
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
        state.log(f"Aviso ao listar tópicos do fórum: {e}", "warn")

    topicos.sort(key=lambda x: (0 if x["id"] == 1 else 1, natural_sort_key(x["title"])))
    return topicos


async def obter_ou_criar_topico(
    user_client: TelegramClient,
    entity,
    dest_id: int,
    nome_topico: Optional[str],
    db: Optional[ProgressDB],
    cache_topicos: Dict[str, int],
) -> Optional[int]:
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

    existentes = await listar_topicos_forum(user_client, entity)
    for t in existentes:
        tk = _texto_canonico(t["title"])
        cache_topicos[tk] = t["id"]
        if tk == chave:
            if db:
                db.salvar_topico(dest_id, nome_topico, t["id"])
            return t["id"]

    # Cria o tópico se não existir
    input_ent = await user_client.get_input_entity(entity)
    kw = {"peer": input_ent} if CREATE_TOPIC_USES_PEER else {"channel": input_ent}
    res = await user_client(CreateForumTopicRequest(**kw, title=nome_topico[:128]))

    novo_id = None
    for upd in getattr(res, "updates", []):
        msg = getattr(upd, "message", None)
        if msg and getattr(msg, "id", None):
            novo_id = int(msg.id)
            break
    if novo_id is None:
        for t in await listar_topicos_forum(user_client, entity):
            if _texto_canonico(t["title"]) == chave:
                novo_id = t["id"]
                break

    if novo_id:
        cache_topicos[chave] = novo_id
        if db:
            db.salvar_topico(dest_id, nome_topico, novo_id)
        state.log(f"Tópico criado no Fórum: '{nome_topico}' (ID {novo_id})", "ok")
    return novo_id or 1


async def escanear_arquivos_no_destino(
    user_client: TelegramClient,
    dest_id: int,
    raiz: Path,
    modo: str,
    max_messages: Optional[int] = None,
) -> dict:
    """
    Scanner completo do destino (funciona mesmo sem DB ativo).
    Identifica arquivos já enviados por nome exato, nome canônico, tamanho exato + categoria
    ou nome canônico contido na legenda da mensagem.
    """
    entity = await user_client.get_entity(dest_id)
    eh_forum = bool(isinstance(entity, Channel) and getattr(entity, "forum", False))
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
        for t in await listar_topicos_forum(user_client, entity):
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
    state.upload_status["current_file"] = f"Verificando: {getattr(entity, 'title', dest_id)}"
    state.emit("status", state.upload_status, force=True)

    def _resolver_chave_topico_msg(msg) -> Tuple[str, Optional[int]]:
        if not validar_por_topico:
            return "__all__", None
        rt = getattr(msg, "reply_to", None)
        if rt:
            top_id = getattr(rt, "reply_to_top_id", None)
            msg_ref = getattr(rt, "reply_to_msg_id", None)
            if top_id in mapa_topicos:
                return mapa_topicos[top_id], top_id
            if msg_ref in mapa_topicos:
                return mapa_topicos[msg_ref], msg_ref
        return "__general__", 1

    try:
        async for msg in user_client.iter_messages(entity, limit=max_messages):
            scanned_messages += 1
            if scanned_messages % 40 == 0:
                state.upload_status["current_file"] = (
                    f"Pré-scanner: {scanned_messages} msgs lidas ({midias_encontradas} mídias)..."
                )
                state.emit("status", state.upload_status)
                await asyncio.sleep(0.02)

            if not msg.media or getattr(msg, "sticker", None):
                continue

            f = getattr(msg, "file", None)
            if not f:
                continue

            midias_encontradas += 1
            topic_key, topic_id_msg = _resolver_chave_topico_msg(msg)
            f_size = int(getattr(f, "size", 0) or 0)
            info_remota = {
                "msg_id": msg.id,
                "size": f_size,
                "topic_id": topic_id_msg,
            }

            raw_name = getattr(f, "name", None)
            ext_remota = Path(raw_name).suffix if raw_name else (getattr(f, "ext", "") or "")
            cat = _categoria_ext(ext_remota)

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

            legenda_canon = _texto_canonico(msg.message or "")
            if len(legenda_canon) >= 6:
                legendas_por_topico.setdefault((topic_key, cat), []).append(
                    (legenda_canon, info_remota)
                )
                global_legendas.setdefault(cat, []).append((legenda_canon, info_remota))
    except FloodWaitError as e:
        state.log(
            f"FloodWait ({e.seconds}s) no scanner do destino. Resultado parcial retornado.",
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
        "dest_name": getattr(entity, "title", str(dest_id)),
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


async def conectar_bots_ativos(
    cfg: dict, cancel_event: asyncio.Event
) -> List[Tuple[dict, TelegramClient]]:
    ativos = [b for b in cfg.get("bots", []) if b.get("ativo", True)]
    conectados: List[Tuple[dict, TelegramClient]] = []
    for idx, bot_info in enumerate(ativos):
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        state.log(f"Conectando bot '{bot_info['nome']}'...", "info")
        safe_name = re.sub(r"[^a-zA-Z0-9_-]", "_", bot_info["nome"])
        bot_session = str(SESSIONS_DIR / f"bot_{idx}_{safe_name}")
        bot_client = TelegramClient(
            bot_session,
            int(cfg["api_id"]),
            str(cfg["api_hash"]),
            flood_sleep_threshold=30,
            connection_retries=3,
            retry_delay=2,
            auto_reconnect=True,
            receive_updates=False,
        )
        try:
            await asyncio.wait_for(bot_client.start(bot_token=bot_info["token"]), timeout=20.0)
            me = await asyncio.wait_for(bot_client.get_me(), timeout=10.0)
            bot_info["username"] = f"@{me.username}"
            conectados.append((bot_info, bot_client))
            state.log(f"Bot conectado: {bot_info['nome']} ({bot_info['username']})", "ok")
        except asyncio.TimeoutError:
            state.log(f"Timeout (20s) ao conectar bot '{bot_info['nome']}'. Pulando.", "warn")
            try:
                await asyncio.wait_for(bot_client.disconnect(), timeout=3.0)
            except Exception:
                pass
        except asyncio.CancelledError:
            await bot_client.disconnect()
            raise
        except Exception as e:
            state.log(f"Falha ao conectar bot '{bot_info['nome']}': {e}", "warn")
            try:
                await asyncio.wait_for(bot_client.disconnect(), timeout=3.0)
            except Exception:
                pass
    salvar_config(cfg)
    return conectados


async def resolver_entidade_para_bot(
    user_client: TelegramClient,
    user_entity,
    bot_info: dict,
    bot_client: TelegramClient,
    target_id: int,
    eh_forum: bool,
):
    real_id, peer_cls = utils.resolve_id(target_id)

    async def tentar():
        try:
            return await asyncio.wait_for(bot_client.get_entity(target_id), timeout=8.0)
        except Exception:
            return await asyncio.wait_for(bot_client.get_entity(peer_cls(real_id)), timeout=8.0)

    try:
        return await tentar()
    except Exception:
        pass

    try:
        await asyncio.wait_for(bot_client.catch_up(), timeout=5.0)
        return await tentar()
    except Exception:
        pass

    username = bot_info.get("username", "")
    try:
        ping_txt = f". {username}".strip()
        ping_msg = await asyncio.wait_for(
            user_client.send_message(user_entity, ping_txt, reply_to=1 if eh_forum else None),
            timeout=10.0,
        )
        await asyncio.sleep(1.2)
        try:
            await asyncio.wait_for(bot_client.catch_up(), timeout=5.0)
        except Exception:
            pass
        try:
            await asyncio.wait_for(
                user_client.delete_messages(user_entity, [ping_msg.id]), timeout=8.0
            )
        except Exception:
            pass
        return await tentar()
    except Exception:
        return None


async def _promover_bots_no_destino(
    user_client: TelegramClient,
    entity,
    bots_conectados: List[Tuple[dict, TelegramClient]],
    cancel_event: asyncio.Event,
):
    if not isinstance(entity, Channel):
        return
    direitos = ChatAdminRights(
        post_messages=True,
        edit_messages=True,
        delete_messages=True,
        manage_topics=bool(getattr(entity, "forum", False)),
        pin_messages=True,
    )
    for b_info, _ in bots_conectados:
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        uname = b_info.get("username")
        if not uname:
            continue
        try:
            bot_user = await user_client.get_input_entity(uname)
            try:
                await user_client(InviteToChannelRequest(entity, [bot_user]))
            except Exception:
                pass
            await user_client(EditAdminRequest(entity, bot_user, direitos, "Uploader"))
            state.log(f"Bot {uname} promovido a admin no destino.", "ok")
        except Exception as e:
            state.log(f"Aviso ao promover {uname}: {e}", "warn")
        
async def _toggle_forum_compativel(
    client_obj: TelegramClient, forum_ent, enabled: bool = True, layout: str = "list"
):
    input_forum = await client_obj.get_input_entity(forum_ent)
    sig_params = inspect.signature(ToggleForumRequest.__init__).parameters
    kwargs = {"channel": input_forum, "enabled": bool(enabled)}
    if "tabs" in sig_params:
        kwargs["tabs"] = layout == "tabs"
    if "sidebar" in sig_params:
        kwargs["sidebar"] = False
    await client_obj(ToggleForumRequest(**kwargs))


async def _resolver_ou_criar_destino(
    user_client: TelegramClient,
    params: dict,
    raiz: Path,
    bots_conectados: List[Tuple[dict, TelegramClient]],
    forum_layout: str,
    cancel_event: asyncio.Event,
):
    dest_mode = params.get("dest_mode", "existing")

    if dest_mode == "existing":
        entity = await user_client.get_entity(int(params["dest_id"]))
        if params.get("convert_existing_forum"):
            if isinstance(entity, Chat):
                res = await user_client(MigrateChatRequest(entity.id))
                entity = res.chats[0]
            if isinstance(entity, Channel) and not getattr(entity, "forum", False):
                await _toggle_forum_compativel(
                    user_client, entity, enabled=True, layout=forum_layout
                )
                entity = await user_client.get_entity(entity.id)
                state.log(f"Tópicos ativados em '{entity.title}'.", "ok")
    elif dest_mode == "create_forum":
        titulo = (params.get("new_title") or raiz.name or "Acervo").strip()[:128]
        desc = (params.get("new_desc") or "Acervo organizado automaticamente").strip()[:255]
        res = await user_client(
            CreateChannelRequest(title=titulo, about=desc, megagroup=True, broadcast=False)
        )
        entity = res.chats[0]
        await asyncio.sleep(1.0)
        if not getattr(entity, "forum", False):
            await _toggle_forum_compativel(
                user_client, entity, enabled=True, layout=forum_layout
            )
            await asyncio.sleep(1.0)
        entity = await user_client.get_entity(entity.id)
        state.log(f"Fórum criado: '{entity.title}'", "ok")
        state.emit("dialogs_refresh", {})
    else:
        titulo = (params.get("new_title") or raiz.name or "Acervo").strip()[:128]
        desc = (params.get("new_desc") or "Acervo organizado automaticamente").strip()[:255]
        res = await user_client(
            CreateChannelRequest(title=titulo, about=desc, broadcast=True, megagroup=False)
        )
        entity = res.chats[0]
        state.log(f"Canal criado: '{entity.title}'", "ok")
        state.emit("dialogs_refresh", {})

    if params.get("promote_bots", True) and bots_conectados:
        await _promover_bots_no_destino(user_client, entity, bots_conectados, cancel_event)

    target_id = utils.get_peer_id(entity)
    eh_forum = bool(isinstance(entity, Channel) and getattr(entity, "forum", False))
    return entity, target_id, eh_forum


async def _preparar_workers(
    user_client: TelegramClient,
    entity,
    target_id: int,
    eh_forum: bool,
    bots_conectados: List[Tuple[dict, TelegramClient]],
    use_bots: bool,
    cancel_event: asyncio.Event,
) -> List[dict]:
    workers: List[dict] = []
    if use_bots and bots_conectados:
        for b_info, b_client in bots_conectados:
            if cancel_event.is_set():
                raise asyncio.CancelledError()
            b_ent = await resolver_entidade_para_bot(
                user_client, entity, b_info, b_client, target_id, eh_forum
            )
            if b_ent:
                workers.append(
                    {
                        "nome": f"Bot:{b_info['nome']}",
                        "client": b_client,
                        "entity": b_ent,
                        "is_bot": True,
                    }
                )
                state.log(f"Bot {b_info['nome']} pronto para envio no destino.", "ok")

    workers.append(
        {
            "nome": "ContaPrincipal",
            "client": user_client,
            "entity": entity,
            "is_bot": False,
        }
    )
    return workers


# ======================== TAREFA DE UPLOAD ========================


async def _executar_com_floodwait(coro_factory, cancel_event: asyncio.Event, rotulo: str = "envio"):
    for tentativa in range(4):
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        try:
            return await coro_factory()
        except FloodWaitError as e:
            espera = int(e.seconds) + 2
            state.log(f"FloodWait ({e.seconds}s) em {rotulo}. Aguardando {espera}s...", "warn")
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
    client: TelegramClient,
    entity,
    preset: dict,
    reply_to: Optional[int],
    cancel_event: asyncio.Event,
):
    if not preset.get("usar_figurinha_invisivel"):
        return
    modo = preset.get("sticker_modo", "auto")
    try:
        if modo == "arquivo" and preset.get("sticker_ref"):
            p = Path(preset["sticker_ref"]).expanduser()
            if p.is_file():
                await _executar_com_floodwait(
                    lambda: client.send_file(entity, str(p), reply_to=reply_to),
                    cancel_event,
                    "figurinha",
                )
                return
        webp = await asyncio.to_thread(
            gerar_figurinha_invisivel, int(preset.get("sticker_altura", 120) or 120)
        )
        await _executar_com_floodwait(
            lambda: client.send_file(
                entity,
                str(webp),
                reply_to=reply_to,
                attributes=[
                    DocumentAttributeFilename("sticker.webp"),
                    DocumentAttributeSticker("", InputStickerSetEmpty()),
                ],
            ),
            cancel_event,
            "figurinha invisível",
        )
    except Exception as e:
        state.log(f"Aviso ao enviar figurinha invisível: {e}", "warn")


async def _upload_unico_arquivo(
    worker: dict,
    arquivo: Path,
    caption_html: str,
    reply_to: Optional[int],
    thumb_cfg: dict,
    pool: Optional[FastSenderPool],
    cancel_event: asyncio.Event,
):
    client: TelegramClient = worker["client"]
    entity = worker["entity"]
    tamanho = arquivo.stat().st_size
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
    attrs = [DocumentAttributeFilename(arquivo.name)]

    if eh_video:
        vinfo = await asyncio.to_thread(inspecionar_video, arquivo)
        attrs.append(
            DocumentAttributeVideo(
                duration=vinfo["duration"],
                w=vinfo["width"] or 1280,
                h=vinfo["height"] or 720,
                supports_streaming=True,
            )
        )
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
        usar_fast = bool(pool and not pool.disabled and pool.connection_count > 1 and tamanho >= 1024 * 1024)
        if usar_fast:
            uploaded = await pool.upload_file_parallel(
                arquivo, cancel_event=cancel_event, progress_callback=cb
            )
        else:
            uploaded = await client.upload_file(
                str(arquivo), part_size_kb=128, progress_callback=cb
            )

        msg = await _executar_com_floodwait(
            lambda: client.send_file(
                entity,
                uploaded,
                caption=caption_html[:1024] if caption_html else None,
                parse_mode="html" if caption_html else None,
                reply_to=reply_to,
                thumb=str(thumb_path) if thumb_path and thumb_path.is_file() else None,
                attributes=attrs,
                supports_streaming=eh_video,
                force_document=not eh_video,
            ),
            cancel_event,
            arquivo.name,
        )
        return msg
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

    bots_conectados: List[Tuple[dict, TelegramClient]] = []
    db: Optional[ProgressDB] = None
    fast_pools: Dict[int, FastSenderPool] = {}

    try:
        user_client = await state.garantir_user_client()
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
            skip_rel_paths = set(params.get("skip_rel_paths") or []) | set(remote_existing_map.keys())

        enable_tables = bool(params.get("enable_tables", True))
        tag_style = params.get("tag_style", "letras000")
        tag_prefix = (params.get("tag_prefix") or "AA").strip()
        pin_general_table = bool(params.get("pin_general_table", True))
        tag_blockquote = bool(params.get("tag_blockquote", True))

        state.cfg.update(
            {
                "use_progress_db": use_progress_db,
                "enable_tables": enable_tables,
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
        total_arquivos = sum(len(arqs) for _, secoes in plano_topicos for _, arqs in secoes)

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
            total_arquivos = sum(len(arqs) for _, secoes in plano_topicos for _, arqs in secoes)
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
        profile = SPEED_PROFILES.get(
            params.get("speed_profile", "equilibrado"), SPEED_PROFILES["equilibrado"]
        )
        antiban = AntiBanManager(profile, state.log, cancel_event)
        parallel_conns = max(1, min(8, int(params.get("parallel_conns", profile["connections"]))))
        forum_layout = params.get("forum_layout", "list")

        if params.get("use_bots", True):
            bots_conectados = await conectar_bots_ativos(state.cfg, cancel_event)
        if use_progress_db:
            db = ProgressDB(DB_FILE)

        thumb_cfg = await _preparar_thumb_fixa(params)
        entity, target_id, eh_forum = await _resolver_ou_criar_destino(
            user_client, params, raiz, bots_conectados, forum_layout, cancel_event
        )
        if state.ghost:
            await state.ghost.forcar_offline()

        workers = await _preparar_workers(
            user_client,
            entity,
            target_id,
            eh_forum,
            bots_conectados,
            params.get("use_bots", True),
            cancel_event,
        )
        bot_workers = [w for w in workers if w["is_bot"]]
        user_worker = next(w for w in workers if not w["is_bot"])
        rot_idx = 0

        for w in workers:
            if parallel_conns > 1:
                fast_pools[id(w["client"])] = FastSenderPool(w["client"], parallel_conns)

        state.log(
            f"Iniciando envio: {total_arquivos} arquivo(s) | {len(plano_topicos)} tópico(s) | "
            f"Fast x{parallel_conns} | DB: {'ATIVADO' if use_progress_db else 'DESATIVADO'} | "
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

            reply_topico = (
                await obter_ou_criar_topico(
                    user_client, entity, target_id, nome_topico, db, cache_topicos
                )
                if eh_forum
                else None
            )

            for sec_idx, (sec_nome, arqs) in enumerate(secoes, start=1):
                if cancel_event.is_set():
                    raise asyncio.CancelledError()

                # Verifica quais arquivos desta seção realmente precisam ser enviados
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

                # Grava em 1 única transação todos os pulados da seção (zero congelamento no SQLite)
                if db and lote_db_pulados:
                    db.registrar_lote(lote_db_pulados)

                if not pendentes:
                    state.emit("status", state.upload_status)
                    continue

                # Figurinha antes da subpasta
                if preset.get("usar_figurinha_invisivel") and preset.get("figurinha_posicao") in (
                    "antes",
                    "ambos",
                ):
                    await _enviar_figurinha_invisivel(
                        user_client, entity, preset, reply_topico, cancel_event
                    )

                # Mini Tabela ou Cabeçalho de Subpasta
                mini_msg_id = None
                if enable_tables:
                    linhas_mini = "\n".join(
                        f"{tg} - {_html.escape(a.stem)}" for _, a, _, tg in pendentes
                    )
                    titulo_mod = f"{nome_topico} • {sec_nome}" if nome_topico and nome_topico != sec_nome else sec_nome
                    mini_html = (
                        f"➥ <b>{_html.escape(titulo_mod)}</b>\n\n"
                        f"<blockquote>{linhas_mini}</blockquote>"
                    )
                    mini_msg = await _executar_com_floodwait(
                        lambda: user_client.send_message(
                            entity, mini_html[:4000], parse_mode="html", reply_to=reply_topico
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
                    await _executar_com_floodwait(
                        lambda: user_client.send_message(
                            entity, cab_html[:4000], parse_mode="html", reply_to=reply_topico
                        ),
                        cancel_event,
                        f"cabeçalho {sec_nome}",
                    )

                # Envio de cada arquivo pendente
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

                    if bot_workers and tam <= limite_bot_bytes:
                        worker = bot_workers[rot_idx % len(bot_workers)]
                        rot_idx += 1
                    else:
                        worker = user_worker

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
                            "topico": _html.escape(nome_topico or sec_nome),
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
                            caption_html = f"<blockquote>{tag_aula}</blockquote>\n<blockquote>{corpo_html}</blockquote>"
                        else:
                            caption_html = f"{tag_aula}\n{corpo_html}"
                    else:
                        caption_html = corpo_html

                    state.upload_status["phase"] = f"enviando ({worker['nome']})"
                    state.upload_status["current_file"] = f"{tag_aula} • {rel}"
                    state.upload_status["file_pct"] = 0.0
                    state.emit("status", state.upload_status, force=True)

                    try:
                        pool = fast_pools.get(id(worker["client"]))
                        msg_env = await _upload_unico_arquivo(
                            worker, arq, caption_html, reply_topico, thumb_cfg, pool, cancel_event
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
                                nome_topico or sec_nome,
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
                        user_client, entity, preset, reply_topico, cancel_event
                    )
                gc.collect()

        # Tabela Geral no final
        if enable_tables and tabela_geral_entradas and not cancel_event.is_set():
            linhas = []
            for idx_g, ent_g in enumerate(tabela_geral_entradas, start=1):
                link = _link_mensagem(entity, ent_g["msg_id"])
                linhas.append(
                    f'<b>{idx_g:02d}.</b> <a href="{link}">{_html.escape(ent_g["titulo"])}</a> — '
                    f'<code>{ent_g["qtd"]} arq.</code> ({ent_g["tag_ini"]} → {ent_g["tag_fim"]})'
                )
            texto_geral = "📚 <b>TABELA GERAL — ÍNDICE COMPLETO</b>\n\n<blockquote>" + "\n".join(linhas) + "</blockquote>"
            msg_geral = await _executar_com_floodwait(
                lambda: user_client.send_message(
                    entity,
                    texto_geral[:4000],
                    parse_mode="html",
                    reply_to=1 if eh_forum else None,
                ),
                cancel_event,
                "Tabela Geral",
            )
            if pin_general_table and msg_geral:
                try:
                    await user_client.pin_message(entity, msg_geral.id, notify=False)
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
        for pool in fast_pools.values():
            try:
                await asyncio.wait_for(pool.disconnect_all(), timeout=2.0)
            except Exception:
                pass
        for _, b_client in bots_conectados:
            try:
                await asyncio.wait_for(b_client.disconnect(), timeout=2.0)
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
    user_client: TelegramClient,
    source_id: int,
    topic_id: Optional[int] = None,
    only_pdf_mp4: bool = True,
) -> Tuple[object, List[dict], int]:
    """
    Lê subpastas/módulos de um canal/grupo ou tópico específico de Fórum.
    Ordena módulos e arquivos em ordem natural pela hierarquia de pastas (rel_path),
    garantindo a sequência correta mesmo para arquivos enviados fora de ordem cronológica.
    """
    source_ent = await user_client.get_entity(source_id)
    peer_id = utils.get_peer_id(source_ent)
    eh_forum = bool(getattr(source_ent, "forum", False))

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
        topicos = await listar_topicos_forum(user_client, source_ent)
        mapa_topicos = {t["id"]: t["title"] for t in topicos}
        titulo_topico = mapa_topicos.get(topic_id, f"Tópico {topic_id}")

        iterador = (
            user_client.iter_messages(source_ent, reverse=True)
            if topic_id == 1
            else user_client.iter_messages(source_ent, reply_to=topic_id, reverse=True)
        )

        async for msg in iterador:
            lidas += 1
            if lidas % 50 == 0:
                await asyncio.sleep(0)
            if not msg.media or getattr(msg, "sticker", None):
                continue
            if topic_id == 1:
                top_ref = None
                if msg.reply_to:
                    top_ref = getattr(msg.reply_to, "reply_to_top_id", None) or getattr(
                        msg.reply_to, "reply_to_msg_id", None
                    )
                if top_ref not in (None, 1):
                    continue
            if only_pdf_mp4 and not eh_pdf_ou_mp4_msg(msg):
                ignorados += 1
                continue

            db_info = rows_by_msg_id.get(msg.id)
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
                if getattr(msg, "file", None) and msg.file.name:
                    nome_arq = Path(msg.file.name).stem
                elif msg.message:
                    nome_arq = msg.message.splitlines()[0][:80]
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
                m_key = getattr(source_ent, "title", "Geral")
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
            for t in await listar_topicos_forum(user_client, source_ent):
                topic_titles[t["id"]] = t["title"]

        async for msg in user_client.iter_messages(source_ent, reverse=True):
            lidas += 1
            if lidas % 50 == 0:
                await asyncio.sleep(0)
            if not msg.media or getattr(msg, "sticker", None):
                continue
            if only_pdf_mp4 and not eh_pdf_ou_mp4_msg(msg):
                ignorados += 1
                continue

            top_id = None
            if eh_forum and msg.reply_to:
                top_id = getattr(msg.reply_to, "reply_to_top_id", None) or getattr(
                    msg.reply_to, "reply_to_msg_id", None
                )
            if eh_forum and top_id and top_id in topic_titles:
                m_key = f"topic_{top_id}"
                m_title = topic_titles[top_id]
            else:
                m_key = getattr(source_ent, "title", "Acervo")
                m_title = m_key

            if getattr(msg, "file", None) and msg.file.name:
                nome_arq = Path(msg.file.name).stem
            elif msg.message:
                nome_arq = msg.message.splitlines()[0][:80]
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

    return source_ent, modulos_lista, ignorados


async def _org_enviar_capa(
    client: TelegramClient,
    dest_ent,
    media_type: str,
    media_path: str,
    caption_html: str,
    cancel_event: asyncio.Event,
    rotulo: str = "capa",
):
    caminho = Path(media_path.strip('"')).expanduser() if media_path else None
    tem_midia = media_type != "none" and caminho and caminho.is_file()

    if not tem_midia:
        if caption_html.strip():
            for i in range(0, len(caption_html), 3900):
                pedaco = caption_html[i : i + 3900]
                await _executar_com_floodwait(
                    lambda p=pedaco: client.send_message(dest_ent, p, parse_mode="html"),
                    cancel_event,
                    rotulo,
                )
        return

    if len(caption_html) <= 1024:
        await _executar_com_floodwait(
            lambda: client.send_file(
                dest_ent,
                str(caminho),
                caption=caption_html or None,
                parse_mode="html" if caption_html else None,
                supports_streaming=(media_type == "video"),
            ),
            cancel_event,
            rotulo,
        )
    else:
        await _executar_com_floodwait(
            lambda: client.send_file(
                dest_ent,
                str(caminho),
                supports_streaming=(media_type == "video"),
            ),
            cancel_event,
            f"{rotulo} (mídia)",
        )
        for i in range(0, len(caption_html), 3900):
            pedaco = caption_html[i : i + 3900]
            await _executar_com_floodwait(
                lambda p=pedaco: client.send_message(dest_ent, p, parse_mode="html"),
                cancel_event,
                f"{rotulo} (texto)",
            )


async def _preparar_workers_organizar(
    user_client: TelegramClient,
    source_ent,
    dest_ent,
    use_bots: bool,
    cancel_event: asyncio.Event,
) -> Tuple[List[dict], List[Tuple[dict, TelegramClient]]]:
    workers = [
        {
            "nome": "ContaPrincipal",
            "client": user_client,
            "src_ent": source_ent,
            "dest_ent": dest_ent,
        }
    ]
    bots_conectados: List[Tuple[dict, TelegramClient]] = []
    if not use_bots:
        return workers, bots_conectados

    bots_conectados = await conectar_bots_ativos(state.cfg, cancel_event)
    if not bots_conectados:
        return workers, bots_conectados

    src_id = utils.get_peer_id(source_ent)
    dest_id = utils.get_peer_id(dest_ent)
    eh_forum_src = bool(getattr(source_ent, "forum", False))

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
            bot_user = await user_client.get_input_entity(uname)
            try:
                await user_client(EditAdminRequest(dest_ent, bot_user, direitos_bot, "Organizador"))
            except Exception:
                pass
            try:
                await user_client(EditAdminRequest(source_ent, bot_user, direitos_bot, "Leitor"))
            except Exception:
                pass

            b_dest = await resolver_entidade_para_bot(
                user_client, dest_ent, b_info, b_client, dest_id, False
            )
            b_src = await resolver_entidade_para_bot(
                user_client, source_ent, b_info, b_client, src_id, eh_forum_src
            )
            if b_dest and b_src:
                workers.append(
                    {
                        "nome": b_info["nome"],
                        "client": b_client,
                        "src_ent": b_src,
                        "dest_ent": b_dest,
                    }
                )
                state.log(f"Bot '{b_info['nome']}' pronto na rotação do Organizar.", "ok")
        except Exception as e:
            state.log(f"Bot '{b_info['nome']}' ignorado no Organizar: {e}", "warn")

    return workers, bots_conectados

    # Personalize aqui qualquer texto ou ícone que você queira remover das legendas de vídeos/PDFs
ELEMENTOS_REMOVER_LEGENDA = [
    "Versão para impressão",
    "(QA)",
    "(QB)",
    "(PDF)",
    "PDF",
]


def _limpar_nome_topico(nome: str) -> str:
    """Deixa o nome do tópico limpo para o sumário (sem 'PDF', sem subpastas repetidas e sem '_')."""
    txt = str(nome or "").strip()
    # Se vier no formato "Pasta / Subpasta", pega apenas o nome principal mais limpo
    if "/" in txt:
        partes = [p.strip() for p in txt.split("/") if p.strip()]
        txt = partes[-1] if partes else txt

    txt = re.sub(r"\.(pdf|mp4|mkv|mov)$", "", txt, flags=re.IGNORECASE)
    txt = re.sub(r"\b(pdf|vers[aã]o\s+para\s+impress[aã]o)\b", "", txt, flags=re.IGNORECASE)
    txt = re.sub(r"\((?:qa|qb|pdf)\)", "", txt, flags=re.IGNORECASE)
    txt = txt.replace("_", " ")
    # Remove prefixos numéricos duplicados como "01 — 01." ou "02 "
    txt = re.sub(r"^\d+\s*[—\-–]\s*\d+\.?\s*", "", txt)
    txt = re.sub(r"^\d+[\.\-\s_]+", "", txt)
    txt = re.sub(r"\s{2,}", " ", txt).strip(" -—–.")
    return txt or "Tópico"


def _limpar_legenda_midia(legenda: str, eh_video: bool = False) -> str:
    """
    Remove da legenda original:
      - Linhas de subpastas (📂 / 📁 ou caminhos com ' / ')
      - Linhas de tamanho (💾)
      - Tags antigas (#AA02A01, #M01A01, etc.)
      - Metadados extras de vídeo (⏱, 📐) e termos listados em ELEMENTOS_REMOVER_LEGENDA
    """
    if not legenda:
        return ""

    linhas_limpas = []
    for linha in legenda.splitlines():
        ln = linha.strip()
        if not ln:
            continue

        # Remove linha só de tag antiga (#AA02A01, #AA01A16, etc.)
        if re.fullmatch(r"#[A-Za-z0-9_]+", ln):
            continue

        # Remove linha de excesso de subpastas (📂 ... / ...)
        if ln.startswith(("📂", "📁")) or " / " in ln:
            continue

        # Remove linha de tamanho (💾 14.08 MB)
        if ln.startswith("💾"):
            continue

        # Em vídeos, remove linha de duração/resolução (⏱ ... • 📐 ...)
        if eh_video and (ln.startswith(("⏱", "📐")) or ("⏱" in ln and "📐" in ln)):
            continue

        # Remove termos indesejados dentro da linha
        for termo in ELEMENTOS_REMOVER_LEGENDA:
            ln = re.sub(re.escape(termo), "", ln, flags=re.IGNORECASE)

        # Limpa underscores e espaços sobrando
        ln = ln.replace("_", " ")
        ln = re.sub(r"\s{2,}", " ", ln).strip(" -—–•")
        if ln:
            linhas_limpas.append(ln)

    return "\n".join(linhas_limpas)


async def _org_enviar_midia_limpa(
    user_client: TelegramClient,
    source_ent,
    dest_ent,
    orig_msg,
    nova_legenda_html: str,
    cancel_event: asyncio.Event,
    rotulo: str,
    reply_to: Optional[int] = None,
):
    """
    Copia a mídia nos servidores do Telegram (sem reupload) já aplicando a legenda limpa
    e respeitando o tópico individual (reply_to) quando o destino for um grupo fórum.
    Preserva a capa/thumbnail original da mídia.
    """
    try:
        return await _executar_com_floodwait(
            lambda: user_client.send_file(
                dest_ent,
                orig_msg.media,
                caption=nova_legenda_html[:1024] if nova_legenda_html else None,
                parse_mode="html" if nova_legenda_html else None,
                reply_to=reply_to,
            ),
            cancel_event,
            rotulo,
        )
    except Exception as e:
        state.log(
            f"Aviso ao reescrever legenda de '{rotulo}' ({e}); encaminhando original.",
            "warn",
        )
        return await _executar_com_floodwait(
            lambda: user_client.forward_messages(
                dest_ent,
                orig_msg.id,
                from_peer=source_ent,
                drop_author=True,
                reply_to=reply_to,
            ),
            cancel_event,
            rotulo,
        )


async def executar_tarefa_organizar(params: dict, run_id: int):
    cancel_event = state.cancel_event
    state.cfg = carregar_config()
    org_bots: List[Tuple[dict, TelegramClient]] = []

    async def _ativar_forum_seguro(client_obj: TelegramClient, forum_ent):
        input_forum = await client_obj.get_input_entity(forum_ent)
        sig_params = inspect.signature(ToggleForumRequest.__init__).parameters
        kwargs = {"channel": input_forum, "enabled": True}
        if "tabs" in sig_params:
            kwargs["tabs"] = params.get("forum_layout") == "tabs"
        if "sidebar" in sig_params:
            kwargs["sidebar"] = False
        await client_obj(ToggleForumRequest(**kwargs))

    async def _enviar_capa_no_destino(
        client_obj: TelegramClient,
        destino_ent,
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
                for i in range(0, len(caption_html), 3900):
                    pedaco = caption_html[i : i + 3900]
                    await _executar_com_floodwait(
                        lambda p=pedaco, rt=reply_to: client_obj.send_message(
                            destino_ent, p, parse_mode="html", reply_to=rt
                        ),
                        cancel_event,
                        rotulo,
                    )
            return

        if len(caption_html) <= 1024:
            await _executar_com_floodwait(
                lambda rt=reply_to: client_obj.send_file(
                    destino_ent,
                    str(caminho),
                    caption=caption_html or None,
                    parse_mode="html" if caption_html else None,
                    reply_to=rt,
                    supports_streaming=(media_type == "video"),
                ),
                cancel_event,
                rotulo,
            )
        else:
            await _executar_com_floodwait(
                lambda rt=reply_to: client_obj.send_file(
                    destino_ent,
                    str(caminho),
                    reply_to=rt,
                    supports_streaming=(media_type == "video"),
                ),
                cancel_event,
                f"{rotulo} (mídia)",
            )
            for i in range(0, len(caption_html), 3900):
                pedaco = caption_html[i : i + 3900]
                await _executar_com_floodwait(
                    lambda p=pedaco, rt=reply_to: client_obj.send_message(
                        destino_ent, p, parse_mode="html", reply_to=rt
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

        source_ent, modulos, ignorados = await coletar_modulos_origem(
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
            f"{getattr(source_ent, 'title', 'Canal')} organizado"
        )
        tipo_rotulo = "Grupo com Tópicos" if eh_forum_dest else "Canal"
        state.log(
            f"Criando {tipo_rotulo} '{novo_nome}' | {len(modulos_ordenados)} módulo(s) | "
            f"{total_itens} envio(s) | Bloco: {LOTE_ENCAMINHAMENTO_ORG} | Rajada: {org_batch_size}",
            "info",
        )

        if eh_forum_dest:
            res_create = await _executar_com_floodwait(
                lambda: user_client(
                    CreateChannelRequest(
                        title=novo_nome[:128],
                        about="Acervo organizado por tópicos (.pdf / .mp4)",
                        megagroup=True,
                        broadcast=False,
                    )
                ),
                cancel_event,
                "criação do grupo fórum",
            )
            dest_ent = res_create.chats[0]
            await asyncio.sleep(1.0)
            if not getattr(dest_ent, "forum", False):
                await _executar_com_floodwait(
                    lambda: _ativar_forum_seguro(user_client, dest_ent),
                    cancel_event,
                    "ativação de tópicos",
                )
            await asyncio.sleep(1.0)
            dest_ent = await user_client.get_entity(dest_ent.id)
            if not getattr(dest_ent, "forum", False):
                raise RuntimeError(
                    "O Telegram não ativou o modo Fórum no grupo recém-criado."
                )
        else:
            res_create = await _executar_com_floodwait(
                lambda: user_client(
                    CreateChannelRequest(
                        title=novo_nome[:128],
                        about="Acervo organizado automaticamente (.pdf / .mp4)",
                        broadcast=True,
                    )
                ),
                cancel_event,
                "criação do canal",
            )
            dest_ent = res_create.chats[0]

        dest_id = utils.get_peer_id(dest_ent)
        cache_topicos_org: Dict[str, int] = {}
        state.emit("dialogs_refresh", {})

        workers, org_bots = await _preparar_workers_organizar(
            user_client, source_ent, dest_ent, org_use_bots, cancel_event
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

        # Se for canal único, envia a capa inicial no topo do canal; se for fórum, cada tópico terá sua própria capa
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
                dest_ent,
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
                    dest_ent,
                    dest_id,
                    nome_topico_limpo,
                    None,
                    cache_topicos_org,
                )
                if eh_forum_dest
                else None
            )

            # Cada tópico no fórum recebe sua própria capa como abertura (como um canal próprio)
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
                    dest_ent,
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
                await _executar_com_floodwait(
                    lambda cl=w_sum["client"], de=w_sum["dest_ent"], p=marcador_topico, rt=reply_topico: cl.send_message(
                        de, p, parse_mode="html", reply_to=rt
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
                    lambda ids=msg_ids_bloco: user_client.get_messages(source_ent, ids=ids),
                    cancel_event,
                    f"leitura bloco ({len(msg_ids_bloco)} msgs)",
                )
                mapa_msgs = {m.id: m for m in (msgs_orig or []) if m and m.media}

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
                        await _executar_com_floodwait(
                            lambda cl=w_tag["client"], de=w_tag["dest_ent"], txt=tag_html, rt=reply_topico: cl.send_message(
                                de, txt, parse_mode="html", reply_to=rt
                            ),
                            cancel_event,
                            f"tag {it['name']}",
                        )
                        await controlar_ritmo()

                    eh_vid = bool(
                        getattr(orig_msg, "video", None)
                        or (
                            getattr(orig_msg, "file", None)
                            and (orig_msg.file.ext or "").lower() in VIDEO_EXTS
                        )
                    )
                    legenda_limpa = _limpar_legenda_midia(
                        orig_msg.message or "", eh_video=eh_vid
                    )
                    legenda_html = _html.escape(legenda_limpa) if legenda_limpa else ""

                    try:
                        await _org_enviar_midia_limpa(
                            user_client,
                            source_ent,
                            dest_ent,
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

            # Capa final individual ao encerrar cada tópico no modo fórum
            if eh_forum_dest and end_cfg.get("enabled") and not cancel_event.is_set():
                end_topico_html = ""
                if end_cfg.get("use_text") and (end_cfg.get("text") or "").strip():
                    end_topico_html = _aplicar_bloco_html(
                        end_cfg["text"].strip(), end_cfg.get("text_block_format", "none")
                    )
                await _enviar_capa_no_destino(
                    user_client,
                    dest_ent,
                    end_cfg.get("type", "none"),
                    end_cfg.get("path", ""),
                    end_topico_html,
                    f"capa final tópico {nome_topico_limpo}",
                    reply_to=reply_topico,
                )

        # Capa final geral quando o destino for canal único
        if not eh_forum_dest and end_cfg.get("enabled") and not cancel_event.is_set():
            end_html = ""
            if end_cfg.get("use_text") and (end_cfg.get("text") or "").strip():
                end_html = _aplicar_bloco_html(
                    end_cfg["text"].strip(), end_cfg.get("text_block_format", "none")
                )
            await _enviar_capa_no_destino(
                user_client,
                dest_ent,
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
                await asyncio.wait_for(b_client.disconnect(), timeout=2.0)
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
            return web.json_response({"error": "Sessão bloqueada. Faça login novamente."}, status=401)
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
    session_name = re.sub(r"[^a-zA-Z0-9_-]", "_", str(body.get("session_name") or "conta_principal"))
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

    client = TelegramClient(str(SESSIONS_DIR / session_name), int(api_id), api_hash)
    await client.connect()

    if await client.is_user_authorized():
        state.user_client = client
        await state.atualizar_diagnostico_conta()
        return web.json_response({"already_authorized": True})

    await client.send_code_request(phone)
    state.pending_auth_client = client
    state.pending_phone = phone
    return web.json_response({"already_authorized": False})


async def handle_verify_code(request: web.Request):
    body = await request.json()
    code = str(body.get("code") or "").strip()
    client = state.pending_auth_client
    if not client:
        return web.json_response({"error": "Envie o código primeiro."}, status=400)

    try:
        await client.sign_in(state.pending_phone, code)
        state.user_client = client
        state.pending_auth_client = None
        await state.atualizar_diagnostico_conta()
        return web.json_response({"need_password": False})
    except SessionPasswordNeededError:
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
        await client.sign_in(password=pwd)
        state.user_client = client
        state.pending_auth_client = None
        await state.atualizar_diagnostico_conta()
        return web.json_response({"ok": True})
    except PasswordHashInvalidError:
        return web.json_response({"error": "Senha 2FA incorreta."}, status=400)
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


async def handle_unlock(request: web.Request):
    body = await request.json()
    sym = str(body.get("symbol") or "").strip().lower()
    if sym not in {"x", "✕", "×", "✖"}:
        return web.json_response({"error": "Confirme o símbolo ✕ (ou digite x) para entrar."}, status=403)

    try:
        await state.atualizar_diagnostico_conta()
    except Exception as e:
        return web.json_response({"error": f"Conta Telegram não autenticada: {e}"}, status=400)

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
        return web.json_response({"error": "Mantenha pelo menos um padrão cadastrado."}, status=400)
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
    client = await state.garantir_user_client()
    dialogs = []
    async for d in client.iter_dialogs(limit=120):
        ent = d.entity
        if isinstance(ent, Channel):
            tipo = "Fórum" if getattr(ent, "forum", False) else ("Grupo" if ent.megagroup else "Canal")
        elif isinstance(ent, Chat):
            tipo = "Grupo"
        else:
            continue
        dialogs.append({"id": utils.get_peer_id(ent), "name": d.name, "type": tipo})
    if state.ghost:
        await state.ghost.forcar_offline()
    return web.json_response({"dialogs": dialogs})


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
        client = await state.garantir_user_client()
        raiz = Path(str(body.get("root_path") or "").strip().strip('"')).resolve()
        modo = body.get("org_mode", "subpastas")
        dest_id = int(body["dest_id"])
        state.log("Iniciando scanner do destino no Telegram...", "info")
        res = await escanear_arquivos_no_destino(client, dest_id, raiz, modo, max_messages=None)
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
        return web.json_response({"error": "Já existe uma tarefa em andamento."}, status=409)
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
        ent = await client.get_entity(src_id)
        eh_forum = bool(isinstance(ent, Channel) and getattr(ent, "forum", False))
        topics = await listar_topicos_forum(client, ent) if eh_forum else []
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
        return web.json_response({"error": "Já existe uma tarefa em andamento."}, status=409)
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
        await ws.send_str(json.dumps({"type": "logs_init", "data": state.logs[-100:]}, ensure_ascii=False))
        await ws.send_str(json.dumps({"type": "status", "data": state.upload_status}, ensure_ascii=False))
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
    for ws in list(state.ws_clients):
        try:
            await ws.close()
        except Exception:
            pass
    if state.user_client and state.user_client.is_connected():
        try:
            await asyncio.wait_for(state.user_client.disconnect(), timeout=2.0)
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
    print("✕ Telegram Uploader Pro — rodando em http://127.0.0.1:8080")
    web.run_app(criar_app(), host="127.0.0.1", port=8080)