import asyncio
import html as html_lib
from html.parser import HTMLParser
import inspect
import json
import logging
import math
import os
import random
import re
import secrets
import shutil
import sqlite3
import subprocess
import time
import webbrowser
from dataclasses import dataclass
from pathlib import Path
from typing import Callable, Dict, List, Optional, Tuple

from aiohttp import WSMsgType, web
from PIL import Image

from telethon import TelegramClient, helpers, utils
from telethon.errors import (
    ChatNotModifiedError,
    FilePartsInvalidError,
    FloodWaitError,
    RPCError,
    SessionPasswordNeededError,
    UserAlreadyParticipantError,
)
from telethon.network import MTProtoSender
from telethon.tl.alltlobjects import LAYER
from telethon.tl.functions import InitConnectionRequest, InvokeWithLayerRequest
from telethon.tl.functions.account import UpdateStatusRequest
from telethon.tl.functions.channels import (
    CreateChannelRequest,
    EditAdminRequest,
    InviteToChannelRequest,
    ToggleForumRequest,
)
from telethon.tl.functions.help import GetConfigRequest
from telethon.tl.functions.messages import MigrateChatRequest
from telethon.tl.functions.upload import SaveBigFilePartRequest
from telethon.tl.types import (
    Channel,
    Chat,
    ChatAdminRights,
    DocumentAttributeFilename,
    DocumentAttributeImageSize,
    DocumentAttributeSticker,
    DocumentAttributeVideo,
    InputFileBig,
    InputStickerSetEmpty,
    MessageEntityBold,
    MessageEntityCode,
    MessageEntityItalic,
    MessageEntityPre,
    MessageEntityStrike,
    MessageEntityTextUrl,
    MessageEntityUnderline,
)

# Entidades opcionais conforme versão do Telethon
try:
    from telethon.tl.types import MessageEntitySpoiler
except ImportError:
    MessageEntitySpoiler = None

try:
    from telethon.tl.types import MessageEntityBlockquote
except ImportError:
    MessageEntityBlockquote = None

# Compatibilidade automática entre versões recentes e anteriores do Telethon
try:
    from telethon.tl.functions.messages import (
        CreateForumTopicRequest,
        GetForumTopicsRequest,
    )
    FORUM_USES_PEER = True
except ImportError:
    from telethon.tl.functions.channels import (
        CreateForumTopicRequest,
        GetForumTopicsRequest,
    )
    FORUM_USES_PEER = False

try:
    from telethon.tl.functions.channels import ToggleViewForumAsMessagesRequest
except ImportError:
    ToggleViewForumAsMessagesRequest = None

SUPPORTS_BLOCKQUOTE = MessageEntityBlockquote is not None
BQ_HAS_COLLAPSED = (
    MessageEntityBlockquote is not None
    and "collapsed" in inspect.signature(MessageEntityBlockquote.__init__).parameters
)


# ======================== CONSTANTES E DIRETÓRIOS ========================

BASE_DIR = Path(__file__).parent.resolve()
STATIC_DIR = BASE_DIR / "static"
SESSIONS_DIR = BASE_DIR / "sessoes"
TEMP_DIR = BASE_DIR / "_temp_processamento"
CONFIG_FILE = BASE_DIR / "config.json"
DB_FILE = BASE_DIR / "progresso.db"
LOG_FILE = BASE_DIR / "erros.log"

STATIC_DIR.mkdir(exist_ok=True)
SESSIONS_DIR.mkdir(exist_ok=True)
TEMP_DIR.mkdir(exist_ok=True)

logging.basicConfig(
    filename=str(LOG_FILE),
    level=logging.WARNING,
    format="%(asctime)s [%(levelname)s] %(message)s",
    encoding="utf-8",
)

VIDEO_EXTS = {".mp4", ".mkv", ".mov", ".avi", ".webm", ".flv", ".m4v", ".ts", ".wmv"}
PDF_EXTS = {".pdf"}
IMAGE_EXTS = {".jpg", ".jpeg", ".png", ".webp", ".bmp"}

ALLOWED_ORGANIZE_EXTS = {".pdf", ".mp4"}
ALLOWED_ORGANIZE_MIMES = {"application/pdf", "video/mp4"}

MIB = 1024 * 1024
PARALLEL_MIN_BYTES = 10 * MIB
PART_SIZE_BYTES = 512 * 1024

BOT_MAX_BYTES = 1980 * MIB
BOT_TARGET_BYTES = 1850 * MIB
FREE_MAX_BYTES = 1980 * MIB
FREE_TARGET_BYTES = 1850 * MIB
PREMIUM_MAX_BYTES = 3950 * MIB
PREMIUM_TARGET_BYTES = 3750 * MIB

SPEED_PROFILES = {
    "seguro": {
        "nome": "Seguro (Conta Pessoal)",
        "delay_min": 5.0,
        "delay_max": 11.0,
        "batch_size": 15,
        "batch_pause": (35, 60),
        "connections": 2,
    },
    "equilibrado": {
        "nome": "Equilibrado",
        "delay_min": 2.5,
        "delay_max": 6.0,
        "batch_size": 25,
        "batch_pause": (20, 40),
        "connections": 4,
    },
    "turbo": {
        "nome": "Turbo (Rotação de Bots)",
        "delay_min": 1.0,
        "delay_max": 2.5,
        "batch_size": 40,
        "batch_pause": (10, 20),
        "connections": 6,
    },
}

DEFAULT_PRESETS = [
    {
        "id": "didatico_padrao",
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
        "video_template": "{icon} **{indice:02d} — {nome}**\n📁 {pasta}\n⏱ {duracao}  •  📐 {resolucao}",
        "video_block_format": "none",
        "pdf_icon": "📄",
        "pdf_template": "{icon} **{indice:02d} — {nome}**\n📁 {pasta}\n💾 {tamanho}",
        "pdf_block_format": "none",
        "outros_icon": "📎",
        "outros_template": "{icon} **{nome}**\n📁 {pasta}",
        "outros_block_format": "none",
    },
    {
        "id": "minimalista_x",
        "nome": "Minimalista ✕",
        "enviar_nome_subpasta_antes": True,
        "pasta_icon": "✕",
        "pasta_template": "{icon} **{pasta}**",
        "pasta_block_format": "none",
        "usar_figurinha_invisivel": True,
        "figurinha_posicao": "antes",
        "sticker_modo": "auto",
        "sticker_altura": 96,
        "sticker_ref": "",
        "video_icon": "▸",
        "video_template": "{icon} {nome}",
        "video_block_format": "none",
        "pdf_icon": "▪",
        "pdf_template": "{icon} {nome} — PDF",
        "pdf_block_format": "none",
        "outros_icon": "·",
        "outros_template": "{icon} {nome}",
        "outros_block_format": "none",
    },
]


@dataclass
class AccountLimits:
    user_id: int
    nome: str
    username: str
    is_premium: bool
    max_upload_bytes: int
    safe_target_bytes: int


# ======================== PARSER NATIVO DE FORMATAÇÕES TELEGRAM ========================

def _utf16_len(texto: str) -> int:
    return len(texto.encode("utf-16-le")) // 2


def aplicar_formato_bloco(texto_html: str, block_fmt: str) -> str:
    if not texto_html or not block_fmt or block_fmt == "none":
        return texto_html
    if block_fmt == "blockquote-expandable":
        return f"<blockquote expandable>{texto_html}</blockquote>"
    if block_fmt in ("b", "i", "u", "s", "code", "pre", "tg-spoiler", "blockquote"):
        return f"<{block_fmt}>{texto_html}</{block_fmt}>"
    return texto_html


def converter_md_simples_preservando_html(texto: str) -> str:
    if not texto:
        return ""
    return re.sub(r"\*\*(.+?)\*\*", r"<b>\1</b>", texto)


class _TelegramRichHTMLParser(HTMLParser):
    SUPPORTED_TAGS = {
        "b", "strong", "i", "em", "u", "ins", "s", "strike", "del",
        "code", "pre", "a", "tg-spoiler", "spoiler", "blockquote", "span",
    }

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.chunks: List[str] = []
        self.utf16_pos = 0
        self.stack: List[Tuple[str, int, dict]] = []
        self.entities: list = []

    def handle_data(self, data: str):
        if not data:
            return
        self.chunks.append(data)
        self.utf16_pos += _utf16_len(data)

    def handle_starttag(self, tag: str, attrs):
        t = tag.lower()
        if t == "br":
            self.handle_data("\n")
            return
        if t in self.SUPPORTED_TAGS:
            attrs_dict = {k.lower(): v for k, v in attrs}
            if t == "span" and "tg-spoiler" not in (attrs_dict.get("class") or ""):
                return
            self.stack.append((t, self.utf16_pos, attrs_dict))

    def handle_endtag(self, tag: str):
        t = tag.lower()
        for idx in range(len(self.stack) - 1, -1, -1):
            st_tag, start_pos, attrs_dict = self.stack[idx]
            if st_tag == t:
                self.stack.pop(idx)
                length = self.utf16_pos - start_pos
                if length > 0:
                    ent = self._criar_entidade(st_tag, start_pos, length, attrs_dict)
                    if ent is not None:
                        self.entities.append(ent)
                break

    @staticmethod
    def _criar_entidade(tag: str, offset: int, length: int, attrs: dict):
        if tag in ("b", "strong"):
            return MessageEntityBold(offset, length)
        if tag in ("i", "em"):
            return MessageEntityItalic(offset, length)
        if tag in ("u", "ins"):
            return MessageEntityUnderline(offset, length)
        if tag in ("s", "strike", "del"):
            return MessageEntityStrike(offset, length)
        if tag == "code":
            return MessageEntityCode(offset, length)
        if tag == "pre":
            return MessageEntityPre(offset, length, language=attrs.get("language") or "")
        if tag == "a":
            href = (attrs.get("href") or "").strip()
            if href:
                return MessageEntityTextUrl(offset, length, url=href)
        if tag in ("tg-spoiler", "spoiler", "span"):
            if MessageEntitySpoiler is not None:
                return MessageEntitySpoiler(offset, length)
        if tag == "blockquote":
            if MessageEntityBlockquote is not None:
                if BQ_HAS_COLLAPSED:
                    collapsed = "expandable" in attrs or "collapsed" in attrs
                    return MessageEntityBlockquote(offset, length, collapsed=collapsed)
                return MessageEntityBlockquote(offset, length)
        return None


def parse_telegram_rich_html(raw_html: str) -> Tuple[str, list]:
    preparado = converter_md_simples_preservando_html(raw_html or "")
    parser = _TelegramRichHTMLParser()
    parser.feed(preparado)
    parser.close()
    texto_plano = "".join(parser.chunks)
    parser.entities.sort(key=lambda e: (e.offset, -e.length))
    return texto_plano, parser.entities


def _bq(texto_html: str, expandable: bool = False) -> str:
    if SUPPORTS_BLOCKQUOTE:
        if expandable:
            return f"<blockquote expandable>{texto_html}</blockquote>"
        return f"<blockquote>{texto_html}</blockquote>"
    return f"┃ {texto_html}"


# ======================== CONFIGURAÇÃO E SQLITE ========================

def carregar_config() -> dict:
    cfg = {
        "api_id": None,
        "api_hash": "",
        "session_name": "conta_principal",
        "ghost_mode": True,
        "use_progress_db": True,
        "enable_tables": True,
        "tag_style": "letras000",
        "tag_prefix": "AA",
        "pin_general_table": True,
        "tag_blockquote": True,
        "bots": [],
        "presets": DEFAULT_PRESETS.copy(),
        "active_preset_id": "didatico_padrao",
    }
    if CONFIG_FILE.exists():
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                salvo = json.load(f)
            cfg.update(salvo)
        except Exception:
            pass
    if not cfg.get("presets"):
        cfg["presets"] = DEFAULT_PRESETS.copy()
    if not cfg.get("active_preset_id"):
        cfg["active_preset_id"] = cfg["presets"][0]["id"]
    return cfg


def salvar_config(cfg: dict) -> None:
    with open(CONFIG_FILE, "w", encoding="utf-8") as f:
        json.dump(cfg, f, indent=2, ensure_ascii=False)


def limpar_temporarios() -> None:
    if not TEMP_DIR.exists():
        return
    for item in TEMP_DIR.iterdir():
        try:
            if item.is_file():
                item.unlink(missing_ok=True)
            elif item.is_dir():
                shutil.rmtree(item, ignore_errors=True)
        except Exception:
            pass


class ProgressDB:
    def __init__(self, db_path: Path):
        self.conn = sqlite3.connect(db_path)
        self._init_tables()

    def _init_tables(self):
        cur = self.conn.cursor()
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS uploads (
                target_id INTEGER,
                rel_path TEXT,
                msg_id INTEGER,
                file_size INTEGER DEFAULT 0,
                module_key TEXT DEFAULT '',
                module_title TEXT DEFAULT '',
                lesson_tag TEXT DEFAULT '',
                seq_order INTEGER DEFAULT 0,
                PRIMARY KEY (target_id, rel_path)
            )
            """
        )
        for col_def in (
            "module_key TEXT DEFAULT ''",
            "module_title TEXT DEFAULT ''",
            "lesson_tag TEXT DEFAULT ''",
            "seq_order INTEGER DEFAULT 0",
        ):
            try:
                cur.execute(f"ALTER TABLE uploads ADD COLUMN {col_def}")
            except sqlite3.OperationalError:
                pass

        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS topics (
                target_id INTEGER,
                topic_name TEXT,
                topic_id INTEGER,
                PRIMARY KEY (target_id, topic_name)
            )
            """
        )
        cur.execute(
            """
            CREATE TABLE IF NOT EXISTS mini_tables (
                target_id INTEGER,
                module_key TEXT,
                title TEXT,
                topic_id INTEGER,
                mini_msg_id INTEGER,
                first_msg_id INTEGER,
                first_tag TEXT,
                last_tag TEXT,
                file_count INTEGER,
                PRIMARY KEY (target_id, module_key)
            )
            """
        )
        self.conn.commit()

    def ja_enviado(self, target_id: int, rel_path: str) -> bool:
        cur = self.conn.cursor()
        cur.execute(
            "SELECT 1 FROM uploads WHERE target_id = ? AND rel_path = ?",
            (target_id, rel_path),
        )
        return cur.fetchone() is not None

    def obter_msg_id(self, target_id: int, rel_path: str) -> Optional[int]:
        cur = self.conn.cursor()
        cur.execute(
            "SELECT msg_id FROM uploads WHERE target_id = ? AND rel_path = ?",
            (target_id, rel_path),
        )
        row = cur.fetchone()
        return row[0] if row else None

    def marcar_enviado(
        self,
        target_id: int,
        rel_path: str,
        msg_id: int,
        file_size: int = 0,
        module_key: str = "",
        module_title: str = "",
        lesson_tag: str = "",
        seq_order: int = 0,
    ):
        cur = self.conn.cursor()
        cur.execute(
            """
            INSERT OR REPLACE INTO uploads
            (target_id, rel_path, msg_id, file_size, module_key, module_title, lesson_tag, seq_order)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (target_id, rel_path, msg_id, file_size, module_key, module_title, lesson_tag, seq_order),
        )
        self.conn.commit()

    def listar_uploads_por_destino(self, target_id: int) -> List[dict]:
        cur = self.conn.cursor()
        cur.execute(
            """
            SELECT rel_path, msg_id, file_size, module_key, module_title, lesson_tag, seq_order
            FROM uploads
            WHERE target_id = ?
            ORDER BY CASE WHEN seq_order > 0 THEN seq_order ELSE rowid END ASC, msg_id ASC
            """,
            (target_id,),
        )
        return [
            {
                "rel_path": row[0],
                "msg_id": row[1],
                "file_size": row[2] or 0,
                "module_key": row[3] or "",
                "module_title": row[4] or "",
                "lesson_tag": row[5] or "",
                "seq_order": row[6] or 0,
            }
            for row in cur.fetchall()
        ]

    def obter_topico(self, target_id: int, topic_name: str) -> Optional[int]:
        cur = self.conn.cursor()
        cur.execute(
            "SELECT topic_id FROM topics WHERE target_id = ? AND topic_name = ?",
            (target_id, topic_name),
        )
        row = cur.fetchone()
        return row[0] if row else None

    def salvar_topico(self, target_id: int, topic_name: str, topic_id: int):
        cur = self.conn.cursor()
        cur.execute(
            "INSERT OR REPLACE INTO topics (target_id, topic_name, topic_id) VALUES (?, ?, ?)",
            (target_id, topic_name, topic_id),
        )
        self.conn.commit()

    def salvar_mini_tabela(
        self,
        target_id: int,
        module_key: str,
        title: str,
        topic_id: Optional[int],
        mini_msg_id: int,
        first_msg_id: Optional[int],
        first_tag: str,
        last_tag: str,
        file_count: int,
    ):
        cur = self.conn.cursor()
        cur.execute(
            """
            INSERT OR REPLACE INTO mini_tables
            (target_id, module_key, title, topic_id, mini_msg_id, first_msg_id, first_tag, last_tag, file_count)
            VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
            """,
            (
                target_id,
                module_key,
                title,
                topic_id or 0,
                mini_msg_id,
                first_msg_id or 0,
                first_tag,
                last_tag,
                file_count,
            ),
        )
        self.conn.commit()

    def obter_mini_tabela(self, target_id: int, module_key: str) -> Optional[dict]:
        cur = self.conn.cursor()
        cur.execute(
            """
            SELECT title, topic_id, mini_msg_id, first_msg_id, first_tag, last_tag, file_count
            FROM mini_tables WHERE target_id = ? AND module_key = ?
            """,
            (target_id, module_key),
        )
        row = cur.fetchone()
        if not row:
            return None
        return {
            "module_key": module_key,
            "title": row[0],
            "topic_id": row[1] or None,
            "mini_msg_id": row[2],
            "first_msg_id": row[3] or None,
            "first_tag": row[4],
            "last_tag": row[5],
            "file_count": row[6],
        }

    def contar_registros(self) -> dict:
        cur = self.conn.cursor()
        cur.execute("SELECT COUNT(*) FROM uploads")
        uploads = cur.fetchone()[0]
        cur.execute("SELECT COUNT(*) FROM topics")
        topics = cur.fetchone()[0]
        return {"uploads": uploads, "topics": topics}

    def limpar_tudo(self):
        cur = self.conn.cursor()
        cur.execute("DELETE FROM uploads")
        cur.execute("DELETE FROM topics")
        cur.execute("DELETE FROM mini_tables")
        self.conn.commit()

    def close(self):
        self.conn.close()


# ======================== TAGS #, MINI TABELAS E TABELA GERAL ========================

def codigo_para_indice_letras(inicio: str) -> int:
    limpo = re.sub(r"[^A-Z]", "", (inicio or "AA").upper())
    if not limpo:
        return 0
    limpo = limpo[-2:].rjust(2, "A")
    return (ord(limpo[0]) - 65) * 26 + (ord(limpo[1]) - 65)


def gerar_tag_aula(
    estilo: str,
    prefixo: str,
    indice_global: int,
    indice_modulo: int,
    indice_na_secao: int,
) -> str:
    if estilo == "prefixo_num":
        pref = re.sub(r"[^A-Za-z0-9_]", "", (prefixo or "A").upper()) or "A"
        if pref[0].isdigit():
            pref = "A" + pref
        return f"#{pref}{indice_global + 1:03d}"

    if estilo == "modulo_aula":
        pref = re.sub(r"[^A-Za-z]", "", (prefixo or "M").upper())[:3] or "M"
        return f"#{pref}{indice_modulo:02d}A{indice_na_secao:02d}"

    base_idx = codigo_para_indice_letras(prefixo)
    total_idx = base_idx + indice_global
    bloco, resto = divmod(total_idx, 676)
    c1, c2 = divmod(resto, 26)
    return f"#{chr(65 + c1)}{chr(65 + c2)}{bloco:03d}"


def montar_link_mensagem(
    entity, target_id: int, msg_id: int, topic_id: Optional[int] = None
) -> str:
    username = getattr(entity, "username", None)
    if username:
        if topic_id and topic_id > 1:
            return f"https://t.me/{username}/{topic_id}/{msg_id}"
        return f"https://t.me/{username}/{msg_id}"
    real_id, _ = utils.resolve_id(target_id)
    if topic_id and topic_id > 1:
        return f"https://t.me/c/{real_id}/{topic_id}/{msg_id}"
    return f"https://t.me/c/{real_id}/{msg_id}"


def montar_html_mini_tabela(
    titulo_modulo: str,
    itens: List[Tuple[str, str]],
    link_inicio_modulo: Optional[str] = None,
    link_tabela_geral: Optional[str] = None,
) -> List[str]:
    if link_inicio_modulo:
        link_ini_html = f'⚠️ <a href="{link_inicio_modulo}">Clique aqui para ir ao início do módulo.</a>'
        topo = _bq(link_ini_html)
    else:
        topo = _bq("⚠️ Início do módulo (link será vinculado ao iniciar o envio).")

    exemplos = ", ".join(t for t, _ in itens[:2]) if itens else "#AA000"
    dica_txt = f"Utilize as tags (ex: {html_lib.escape(exemplos)}) para navegar entre as aulas."
    cabecalho = (
        f"{topo}\n\n"
        f"➥ <b>{html_lib.escape(titulo_modulo.upper())}</b>\n\n"
        f"▸ <b>Dica</b>\n"
        f"{_bq(dica_txt)}\n\n"
        f"▸ <b>Conteúdo</b>\n"
    )

    rodape = ""
    if link_tabela_geral:
        link_geral_html = f'📌 <a href="{link_tabela_geral}">Voltar à Tabela Geral</a>'
        rodape = f"\n\n{_bq(link_geral_html)}"

    linhas = [f"{html_lib.escape(tag)} - {html_lib.escape(nome)}" for tag, nome in itens]
    limite_chars = 3650

    blocos_linhas: List[List[str]] = []
    atual: List[str] = []
    tam_atual = len(cabecalho) + len(rodape) + 60

    for linha in linhas:
        custo = len(linha) + 2
        if atual and (tam_atual + custo > limite_chars):
            blocos_linhas.append(atual)
            atual = [linha]
            tam_atual = 160 + custo
        else:
            atual.append(linha)
            tam_atual += custo
    if atual:
        blocos_linhas.append(atual)

    mensagens: List[str] = []
    total_partes = max(1, len(blocos_linhas))

    for i, grupo in enumerate(blocos_linhas, start=1):
        corpo = _bq("\n\n".join(grupo))
        if i == 1:
            msg = cabecalho + corpo + (rodape if total_partes == 1 else "")
        else:
            rodape_parte = rodape if i == total_partes else ""
            msg = f"▸ <b>Conteúdo (Parte {i}/{total_partes})</b>\n{corpo}{rodape_parte}"
        mensagens.append(msg)

    return mensagens or [cabecalho + _bq("Sem itens.") + rodape]


def montar_html_tabela_geral(
    titulo_curso: str,
    registros_mini: List[dict],
    entity,
    target_id: int,
) -> List[str]:
    total_modulos = len(registros_mini)
    total_arquivos = sum(r.get("file_count", 0) for r in registros_mini)

    resumo_txt = (
        f"Módulos indexados: {total_modulos}  •  Total de arquivos: {total_arquivos}\n"
        "Clique em qualquer módulo abaixo para ir direto à sua mini tabela."
    )
    cabecalho = (
        f"📚 <b>TABELA GERAL — {html_lib.escape(titulo_curso.upper())}</b>\n\n"
        f"▸ <b>Resumo do Acervo</b>\n"
        f"{_bq(resumo_txt)}\n\n"
        f"▸ <b>Índice de Módulos (Mini Tabelas)</b>\n"
    )

    linhas: List[str] = []
    for idx, reg in enumerate(registros_mini, start=1):
        link = montar_link_mensagem(
            entity, target_id, reg["mini_msg_id"], reg.get("topic_id")
        )
        faixa = ""
        if reg.get("first_tag") and reg.get("last_tag"):
            t_ini = html_lib.escape(reg["first_tag"])
            t_fim = html_lib.escape(reg["last_tag"])
            faixa = f" ({t_ini})" if t_ini == t_fim else f" ({t_ini} → {t_fim})"
        titulo_esc = html_lib.escape(reg["title"])
        qtd = reg.get("file_count", 0)
        linhas.append(
            f'<b>{idx:02d}.</b> <a href="{link}">{titulo_esc}</a> — <code>{qtd} arq.</code>{faixa}'
        )

    limite_chars = 3650
    blocos: List[List[str]] = []
    atual: List[str] = []
    tam_atual = len(cabecalho) + 80

    for linha in linhas:
        custo = len(linha) + 2
        if atual and (tam_atual + custo > limite_chars):
            blocos.append(atual)
            atual = [linha]
            tam_atual = 160 + custo
        else:
            atual.append(linha)
            tam_atual += custo
    if atual:
        blocos.append(atual)

    mensagens: List[str] = []
    total_partes = max(1, len(blocos))
    for i, grupo in enumerate(blocos, start=1):
        corpo = _bq("\n\n".join(grupo))
        if i == 1:
            mensagens.append(cabecalho + corpo)
        else:
            mensagens.append(
                f"▸ <b>Índice de Módulos (Parte {i}/{total_partes})</b>\n{corpo}"
            )
    return mensagens


# ======================== FORMATAÇÃO, HIERARQUIA & SCAN ========================

def formatar_tamanho(num_bytes: int) -> str:
    val = float(num_bytes)
    for unidade in ("B", "KB", "MB", "GB", "TB"):
        if val < 1024:
            return f"{val:.2f} {unidade}"
        val /= 1024
    return f"{val:.2f} PB"


def formatar_duracao(segundos: float) -> str:
    total = max(0, int(segundos))
    h, rem = divmod(total, 3600)
    m, s = divmod(rem, 60)
    if h > 0:
        return f"{h:02d}:{m:02d}:{s:02d}"
    return f"{m:02d}:{s:02d}"


def natural_sort_key(texto: str):
    return [
        int(parte) if parte.isdigit() else parte.lower()
        for parte in re.split(r"(\d+)", texto)
    ]


def obter_hierarquia_arquivo(arquivo: Path, raiz: Path) -> Tuple[Optional[str], str, str]:
    rel_parts = arquivo.relative_to(raiz).parts
    if len(rel_parts) <= 1:
        nome_raiz = raiz.name or str(raiz)
        return None, nome_raiz, nome_raiz

    topico = rel_parts[0]
    if len(rel_parts) == 2:
        return topico, topico, topico

    secao_interna = " / ".join(rel_parts[1:-1])
    return topico, secao_interna, rel_parts[-2]


def escanear_por_topicos(raiz: Path, modo: str) -> List[Tuple[Optional[str], List[Tuple[str, List[Path]]]]]:
    todos_arquivos = [p for p in raiz.rglob("*") if p.is_file()]
    if not todos_arquivos:
        return []

    if modo == "linha_unica":
        ordenados = sorted(
            todos_arquivos,
            key=lambda p: [natural_sort_key(parte) for parte in p.relative_to(raiz).parts],
        )
        secoes_seq: List[Tuple[str, List[Path]]] = []
        for arq in ordenados:
            tp, sec, _ = obter_hierarquia_arquivo(arq, raiz)
            rotulo = f"{tp} / {sec}" if (tp and sec != tp) else sec
            if secoes_seq and secoes_seq[-1][0] == rotulo:
                secoes_seq[-1][1].append(arq)
            else:
                secoes_seq.append((rotulo, [arq]))
        return [(None, secoes_seq)]

    mapa_topicos: Dict[Optional[str], Dict[str, List[Path]]] = {}
    for arq in todos_arquivos:
        topico, secao, _ = obter_hierarquia_arquivo(arq, raiz)
        mapa_topicos.setdefault(topico, {}).setdefault(secao, []).append(arq)

    def chave_ordem_topico(t: Optional[str]):
        if t is None:
            return (0, [])
        return (1, natural_sort_key(t))

    resultado: List[Tuple[Optional[str], List[Tuple[str, List[Path]]]]] = []
    for topico in sorted(mapa_topicos.keys(), key=chave_ordem_topico):
        secoes_dict = mapa_topicos[topico]

        def chave_ordem_secao(s: str):
            if topico is not None and s == topico:
                return (0, [])
            return (1, natural_sort_key(s))

        secoes_ordenadas: List[Tuple[str, List[Path]]] = []
        for secao in sorted(secoes_dict.keys(), key=chave_ordem_secao):
            arqs_ord = sorted(secoes_dict[secao], key=lambda p: natural_sort_key(p.name))
            secoes_ordenadas.append((secao, arqs_ord))

        resultado.append((topico, secoes_ordenadas))

    return resultado


class _SafeDict(dict):
    def __missing__(self, key):
        return "{" + key + "}"


def renderizar_template(template: str, ctx: dict) -> str:
    if not template:
        return str(ctx.get("nome", ""))
    try:
        return template.format_map(_SafeDict(ctx)).strip()
    except Exception:
        resultado = template
        for k, v in ctx.items():
            resultado = re.sub(r"\{" + re.escape(k) + r"(?::[^}]*)?\}", str(v), resultado)
        return resultado.strip()


async def dormir_cancelavel(segundos: float, cancel_event: asyncio.Event):
    if cancel_event.is_set():
        raise asyncio.CancelledError()
    if segundos <= 0:
        return
    try:
        await asyncio.wait_for(cancel_event.wait(), timeout=segundos)
        raise asyncio.CancelledError()
    except asyncio.TimeoutError:
        return


def _dividir_texto_por_linhas(texto: str, limite: int = 3500) -> List[str]:
    linhas = (texto or "").split("\n")
    partes: List[str] = []
    atual: List[str] = []
    tam = 0
    for ln in linhas:
        if atual and tam + len(ln) + 1 > limite:
            partes.append("\n".join(atual))
            atual = [ln]
            tam = len(ln)
        else:
            atual.append(ln)
            tam += len(ln) + 1
    if atual:
        partes.append("\n".join(atual))
    return partes


# ======================== MOTOR FASTTELETHON ========================

class FastSenderPool:
    def __init__(self, client: TelegramClient, connection_count: int = 4):
        self.client = client
        self.connection_count = max(1, min(connection_count, 8))
        self.senders: List[MTProtoSender] = []
        self._init_lock = asyncio.Lock()
        self.disabled = False

    async def _criar_sender(self) -> MTProtoSender:
        dc_id = self.client.session.dc_id
        dc = await self.client._get_dc(dc_id)
        sender = MTProtoSender(self.client.session.auth_key, loggers=self.client._log)

        conn_sig = inspect.signature(self.client._connection.__init__).parameters
        conn_kwargs = {"loggers": self.client._log}
        if "proxy" in conn_sig:
            conn_kwargs["proxy"] = self.client._proxy
        if "local_addr" in conn_sig and hasattr(self.client, "_local_addr"):
            conn_kwargs["local_addr"] = self.client._local_addr

        connection = self.client._connection(
            dc.ip_address, dc.port, dc.id, **conn_kwargs
        )
        await sender.connect(connection)

        base_init = getattr(self.client, "_init_request", None)
        init_req = InitConnectionRequest(
            api_id=self.client.api_id,
            device_model=getattr(base_init, "device_model", "Desktop"),
            system_version=getattr(base_init, "system_version", "Windows 10"),
            app_version=getattr(base_init, "app_version", "1.0"),
            system_lang_code=getattr(base_init, "system_lang_code", "pt"),
            lang_pack=getattr(base_init, "lang_pack", ""),
            lang_code=getattr(base_init, "lang_code", "pt"),
            query=GetConfigRequest(),
        )
        await sender.send(InvokeWithLayerRequest(LAYER, init_req))
        return sender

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
                state.log("FastTelethon demorou para responder; alternando para envio padrão.", "warn")
                self.disabled = True
                await self.disconnect_all()
                return False

    async def _reparar_sender(self, idx: int) -> MTProtoSender:
        try:
            await self.senders[idx].disconnect()
        except Exception:
            pass
        novo = await self._criar_sender()
        self.senders[idx] = novo
        return novo

    async def upload_file_parallel(
        self,
        arquivo: Path,
        cancel_event: asyncio.Event,
        progress_callback: Optional[Callable[[int, int], None]] = None,
    ) -> InputFileBig:
        file_size = arquivo.stat().st_size
        part_count = math.ceil(file_size / PART_SIZE_BYTES)
        file_id = helpers.generate_random_long(signed=True)

        read_lock = asyncio.Lock()
        next_part = 0
        uploaded_bytes = 0
        abort_event = asyncio.Event()
        errors: List[BaseException] = []

        with open(arquivo, "rb") as fh:
            async def worker_loop(sender_idx: int):
                nonlocal next_part, uploaded_bytes
                while not abort_event.is_set() and not cancel_event.is_set():
                    async with read_lock:
                        if next_part >= part_count:
                            return
                        part_idx = next_part
                        next_part += 1
                        chunk = await asyncio.to_thread(fh.read, PART_SIZE_BYTES)
                    if not chunk:
                        return

                    req = SaveBigFilePartRequest(
                        file_id=file_id,
                        file_part=part_idx,
                        file_total_parts=part_count,
                        bytes=chunk,
                    )

                    tentativa = 0
                    while not abort_event.is_set() and not cancel_event.is_set():
                        tentativa += 1
                        try:
                            sender = self.senders[sender_idx]
                            if not sender.is_connected():
                                sender = await self._reparar_sender(sender_idx)
                            ok = await sender.send(req)
                            if not ok:
                                raise RuntimeError(f"Parte {part_idx} recusada")
                            uploaded_bytes += len(chunk)
                            if progress_callback:
                                progress_callback(uploaded_bytes, file_size)
                            break
                        except FloodWaitError as e:
                            await dormir_cancelavel(e.seconds + random.uniform(4.0, 9.0), cancel_event)
                            tentativa -= 1
                        except FilePartsInvalidError as e:
                            errors.append(e)
                            abort_event.set()
                            return
                        except asyncio.CancelledError:
                            abort_event.set()
                            raise
                        except Exception as e:
                            if tentativa >= 5:
                                errors.append(e)
                                abort_event.set()
                                return
                            await dormir_cancelavel(
                                min(25.0, 2.0 * tentativa) + random.uniform(0.5, 2.0),
                                cancel_event,
                            )
                            try:
                                await self._reparar_sender(sender_idx)
                            except Exception:
                                pass

            await asyncio.gather(*(worker_loop(i) for i in range(len(self.senders))))

        if cancel_event.is_set():
            raise asyncio.CancelledError()
        if errors:
            raise errors[0]
        return InputFileBig(id=file_id, parts=part_count, name=arquivo.name)

    async def disconnect_all(self):
        for sender in self.senders:
            try:
                await sender.disconnect()
            except Exception:
                pass
        self.senders.clear()


# ======================== FFMPEG, THUMBNAILS E FIGURINHA INVISÍVEL ========================

async def detectar_encoder_video() -> str:
    if not shutil.which("ffmpeg"):
        return "none"
    cmd = [
        "ffmpeg", "-y", "-f", "lavfi", "-i", "color=c=black:s=256x256:d=0.1",
        "-c:v", "h264_nvenc", "-f", "null", "-",
    ]
    try:
        proc = await asyncio.create_subprocess_exec(
            *cmd, stdout=asyncio.subprocess.DEVNULL, stderr=asyncio.subprocess.DEVNULL
        )
        rc = await asyncio.wait_for(proc.wait(), timeout=8)
        if rc == 0:
            return "h264_nvenc"
    except Exception:
        pass
    return "libx264"


def obter_metadados_video(video_path: Path) -> dict:
    meta = {"duration": 0.0, "width": 1280, "height": 720, "bitrate": 0}
    if not shutil.which("ffprobe"):
        return meta
    cmd = [
        "ffprobe", "-v", "quiet", "-print_format", "json",
        "-show_format", "-show_streams", str(video_path),
    ]
    try:
        out = subprocess.check_output(cmd, stderr=subprocess.DEVNULL)
        data = json.loads(out.decode("utf-8", errors="ignore"))
        fmt = data.get("format", {})
        meta["duration"] = float(fmt.get("duration", 0) or 0)
        meta["bitrate"] = int(fmt.get("bit_rate", 0) or 0)
        for st in data.get("streams", []):
            if st.get("codec_type") == "video":
                meta["width"] = int(st.get("width", meta["width"]) or 1280)
                meta["height"] = int(st.get("height", meta["height"]) or 720)
                if meta["duration"] <= 0 and st.get("duration"):
                    meta["duration"] = float(st["duration"])
                break
    except Exception:
        pass
    return meta


def escolher_altura_alvo(orig_height: int, video_kbps: int, tentativa: int) -> int:
    if orig_height > 1080:
        alvo = 1080 if video_kbps >= 2400 else 720
    elif orig_height >= 1000:
        alvo = 720
    elif orig_height >= 700:
        alvo = 720 if video_kbps >= 950 else 480
    else:
        alvo = orig_height

    if alvo >= 1080 and video_kbps < 2000:
        alvo = 720
    if alvo >= 720 and video_kbps < 900:
        alvo = 480
    if alvo >= 480 and video_kbps < 450:
        alvo = 360

    escada = [1080, 720, 480, 360]
    if tentativa > 1:
        menores = [h for h in escada if h < alvo]
        if menores:
            alvo = menores[0]

    alvo = min(alvo, orig_height)
    return alvo - (alvo % 2)


def normalizar_thumb_jpeg(origem: Path, destino: Path) -> Optional[Path]:
    try:
        with Image.open(origem) as img:
            img = img.convert("RGB")
            img.thumbnail((320, 320), Image.Resampling.LANCZOS)
            qualidade = 85
            while qualidade >= 30:
                img.save(destino, format="JPEG", quality=qualidade, optimize=True)
                if destino.stat().st_size <= 195 * 1024:
                    return destino
                qualidade -= 10
        return destino
    except Exception:
        return None


async def extrair_thumb_de_video(video_path: Path, segundo: int, destino: Path) -> Optional[Path]:
    if not shutil.which("ffmpeg"):
        return None
    raw_frame = destino.with_suffix(".raw.jpg")

    async def tentar(ts: int) -> bool:
        cmd = [
            "ffmpeg", "-y", "-ss", str(ts), "-i", str(video_path),
            "-vframes", "1", "-vf", "scale=320:320:force_original_aspect_ratio=decrease",
            "-q:v", "3", str(raw_frame),
        ]
        proc = await asyncio.create_subprocess_exec(
            *cmd, stdout=asyncio.subprocess.DEVNULL, stderr=asyncio.subprocess.DEVNULL
        )
        return (await proc.wait()) == 0 and raw_frame.exists()

    try:
        ok = await tentar(segundo)
        if not ok and segundo > 0:
            ok = await tentar(0)
        if ok:
            return normalizar_thumb_jpeg(raw_frame, destino)
    finally:
        raw_frame.unlink(missing_ok=True)
    return None


def garantir_figurinha_invisivel(altura: int = 120) -> Path:
    altura = max(32, min(512, int(altura)))
    out = TEMP_DIR / f"invisible_spacer_{altura}.webp"
    if not out.exists():
        img = Image.new("RGBA", (512, altura), (0, 0, 0, 0))
        img.save(out, format="WEBP", lossless=True)
    return out


async def enviar_figurinha_invisivel(
    client: TelegramClient,
    user_client: TelegramClient,
    entity,
    topic_id: Optional[int],
    preset: dict,
    cancel_event: asyncio.Event,
):
    modo = preset.get("sticker_modo", "auto")
    ref = (preset.get("sticker_ref") or "").strip()

    for tentativa in range(1, 4):
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        try:
            if modo == "link" and ref:
                m_c = re.search(r"t\.me/c/(\d+)/(\d+)", ref)
                m_pub = re.search(r"t\.me/([a-zA-Z0-9_]+)/(\d+)", ref)
                chat_ref, msg_id = None, None
                if m_c:
                    chat_ref = int(f"-100{m_c.group(1)}")
                    msg_id = int(m_c.group(2))
                elif m_pub:
                    chat_ref = m_pub.group(1)
                    msg_id = int(m_pub.group(2))
                if chat_ref and msg_id:
                    orig_msg = await user_client.get_messages(chat_ref, ids=msg_id)
                    if orig_msg and orig_msg.media:
                        await user_client.send_file(entity, orig_msg.media, reply_to=topic_id)
                        return

            if modo == "arquivo" and ref:
                local_p = Path(ref.strip('"'))
                if local_p.exists():
                    await client.send_file(entity, str(local_p), reply_to=topic_id)
                    return

            altura = int(preset.get("sticker_altura", 120))
            webp_path = garantir_figurinha_invisivel(altura)
            attrs = [
                DocumentAttributeImageSize(w=512, h=altura),
                DocumentAttributeSticker(alt="⬜", stickerset=InputStickerSetEmpty()),
            ]
            await client.send_file(
                entity,
                file=str(webp_path),
                mime_type="image/webp",
                attributes=attrs,
                force_document=False,
                reply_to=topic_id,
            )
            return
        except FloodWaitError as e:
            state.log(f"FloodWait ({e.seconds}s) na figurinha invisível...", "warn")
            await dormir_cancelavel(e.seconds + 5, cancel_event)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            if tentativa >= 3:
                state.log(f"Aviso ao enviar figurinha invisível: {e}", "warn")
                return
            await dormir_cancelavel(2 * tentativa, cancel_event)


async def enviar_html_seguro(
    client: TelegramClient,
    entity,
    texto_html: str,
    topic_id: Optional[int],
    cancel_event: asyncio.Event,
    delay_apos: float = 1.0,
) -> Optional[int]:
    texto_plano, entities = parse_telegram_rich_html(texto_html)
    if not texto_plano.strip():
        return None

    for tentativa in range(1, 5):
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        try:
            msg = await client.send_message(
                entity,
                texto_plano,
                reply_to=topic_id,
                formatting_entities=entities or None,
                parse_mode=None,
                link_preview=False,
            )
            if delay_apos > 0:
                await dormir_cancelavel(delay_apos, cancel_event)
            return msg.id
        except FloodWaitError as e:
            state.log(f"FloodWait ({e.seconds}s) ao enviar mensagem...", "warn")
            await dormir_cancelavel(e.seconds + 5, cancel_event)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            if tentativa >= 4:
                state.log(f"Falha ao enviar mensagem formatada: {e}", "error")
                return None
            await dormir_cancelavel(3 * tentativa, cancel_event)
    return None


async def editar_html_seguro(
    client: TelegramClient,
    entity,
    msg_id: int,
    texto_html: str,
    cancel_event: asyncio.Event,
):
    texto_plano, entities = parse_telegram_rich_html(texto_html)
    for tentativa in range(1, 4):
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        try:
            await client.edit_message(
                entity,
                msg_id,
                texto_plano,
                formatting_entities=entities or None,
                parse_mode=None,
                link_preview=False,
            )
            await dormir_cancelavel(0.8, cancel_event)
            return
        except ChatNotModifiedError:
            return
        except FloodWaitError as e:
            await dormir_cancelavel(e.seconds + 4, cancel_event)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            if tentativa >= 3:
                state.log(f"Aviso ao atualizar links (msg {msg_id}): {e}", "warn")
                return
            await dormir_cancelavel(2 * tentativa, cancel_event)


async def enviar_cabecalho_subpasta(
    client: TelegramClient,
    entity,
    topic_id: Optional[int],
    preset: dict,
    nome_pasta: str,
    nome_subpasta: str,
    indice_pasta: int,
    total_pastas: int,
    total_arquivos_pasta: int,
    cancel_event: asyncio.Event,
):
    ctx_pasta = {
        "icon": preset.get("pasta_icon", "📂"),
        "pasta": nome_pasta,
        "subpasta": nome_subpasta,
        "indice": indice_pasta,
        "total_pastas": total_pastas,
        "total_arquivos": total_arquivos_pasta,
    }
    msg_pasta = renderizar_template(
        preset.get("pasta_template", "{icon} **{pasta}**"), ctx_pasta
    )
    if not msg_pasta:
        return

    html_pronto = aplicar_formato_bloco(msg_pasta, preset.get("pasta_block_format", "none"))
    msg_id = await enviar_html_seguro(client, entity, html_pronto, topic_id, cancel_event)
    if msg_id:
        state.log(f"Cabeçalho enviado: {nome_pasta}", "ok")


async def enviar_capa_midia_com_texto(
    client: TelegramClient,
    entity,
    media_type: str,
    media_path_str: str,
    html_texto: str,
    max_caption_chars: int,
    cancel_event: asyncio.Event,
) -> Optional[int]:
    texto_plano, entities = parse_telegram_rich_html(html_texto)
    arquivo = Path(media_path_str.strip('"')) if media_path_str else None
    tem_midia = media_type != "none" and arquivo is not None and arquivo.exists() and arquivo.is_file()

    if not tem_midia:
        if media_type != "none" and media_path_str:
            state.log(f"Aviso: arquivo de capa não encontrado ({media_path_str}). Enviando somente texto.", "warn")
        if texto_plano.strip():
            return await enviar_html_seguro(client, entity, html_texto, None, cancel_event)
        return None

    cabe_na_legenda = len(texto_plano) <= max_caption_chars
    supports_streaming = media_type == "video" and arquivo.suffix.lower() in VIDEO_EXTS
    attrs = None
    if supports_streaming:
        meta = obter_metadados_video(arquivo)
        attrs = [
            DocumentAttributeVideo(
                duration=int(meta["duration"]),
                w=meta["width"],
                h=meta["height"],
                supports_streaming=True,
            ),
            DocumentAttributeFilename(arquivo.name),
        ]

    msg_id: Optional[int] = None
    for tentativa in range(1, 5):
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        try:
            msg = await client.send_file(
                entity,
                file=str(arquivo),
                caption=texto_plano if (cabe_na_legenda and texto_plano.strip()) else None,
                formatting_entities=(entities or None) if (cabe_na_legenda and texto_plano.strip()) else None,
                parse_mode=None,
                attributes=attrs,
                supports_streaming=supports_streaming,
                force_document=False,
            )
            msg_id = msg.id
            await dormir_cancelavel(1.2, cancel_event)
            break
        except FloodWaitError as e:
            await dormir_cancelavel(e.seconds + 5, cancel_event)
        except asyncio.CancelledError:
            raise
        except Exception as e:
            if tentativa >= 4:
                state.log(f"Falha ao enviar mídia de capa ({arquivo.name}): {e}", "error")
                break
            await dormir_cancelavel(3 * tentativa, cancel_event)

    if not cabe_na_legenda and texto_plano.strip():
        state.log(
            f"Legenda excede {max_caption_chars} caracteres; enviando texto formatado logo abaixo da capa.",
            "info",
        )
        if len(texto_plano) <= 4000:
            await enviar_html_seguro(client, entity, html_texto, None, cancel_event)
        else:
            for parte in _dividir_texto_por_linhas(html_texto, 3500):
                await enviar_html_seguro(client, entity, parte, None, cancel_event)

    return msg_id


# ======================== FÓRUM / TÓPICOS (MODO LISTA) E MIGRAÇÃO ========================

async def garantir_supergrupo_se_basico(user_client: TelegramClient, entity):
    if not isinstance(entity, Chat):
        return entity

    state.log(
        f"Grupo '{entity.title}' é um grupo básico. Migrando automaticamente para Supergrupo...",
        "info",
    )
    res = await user_client(MigrateChatRequest(chat_id=entity.id))
    for ch in getattr(res, "chats", []):
        if isinstance(ch, Channel) and getattr(ch, "megagroup", False):
            state.log(f"Migração concluída para Supergrupo (ID {utils.get_peer_id(ch)}).", "ok")
            await asyncio.sleep(1.5)
            return ch
    raise RuntimeError("Não foi possível migrar o grupo básico para Supergrupo.")


async def ativar_topicos_no_grupo(
    user_client: TelegramClient,
    entity,
    forum_layout: str = "list",
):
    entity = await garantir_supergrupo_se_basico(user_client, entity)
    input_ch = await user_client.get_input_entity(entity)
    usar_abas = forum_layout == "tabs"

    toggle_params = inspect.signature(ToggleForumRequest.__init__).parameters
    toggle_kwargs = {"channel": input_ch, "enabled": True}

    if "tabs" in toggle_params:
        toggle_kwargs["tabs"] = usar_abas
    if "sidebar" in toggle_params:
        toggle_kwargs["sidebar"] = usar_abas

    for nome_param, param in toggle_params.items():
        if nome_param not in toggle_kwargs and nome_param != "self":
            if param.default is inspect.Parameter.empty:
                toggle_kwargs[nome_param] = False

    try:
        await user_client(ToggleForumRequest(**toggle_kwargs))
    except ChatNotModifiedError:
        pass
    except FloodWaitError as e:
        await asyncio.sleep(e.seconds + 3)
        await user_client(ToggleForumRequest(**toggle_kwargs))

    await asyncio.sleep(1.2)

    if ToggleViewForumAsMessagesRequest is not None:
        try:
            await user_client(
                ToggleViewForumAsMessagesRequest(channel=input_ch, enabled=False)
            )
        except (ChatNotModifiedError, Exception):
            pass

    await asyncio.sleep(0.8)
    ent_verificada = await user_client.get_entity(utils.get_peer_id(entity))
    eh_forum = bool(getattr(ent_verificada, "forum", False))
    em_abas = bool(
        getattr(ent_verificada, "forum_tabs", False)
        or getattr(ent_verificada, "forum_sidebar", False)
    )

    if eh_forum:
        layout_real = "ABAS" if em_abas else "LISTA"
        titulo_ver = getattr(ent_verificada, "title", "")
        state.log(
            f"Tópicos ATIVADOS e verificados no grupo '{titulo_ver}' (Formato: {layout_real}).",
            "ok",
        )
    else:
        state.log("Aviso: o Telegram ainda não confirmou o modo Fórum neste grupo.", "warn")

    return ent_verificada, eh_forum


# ======================== MODO FANTASMA & ANTI-BAN ========================

class GhostController:
    def __init__(self, client: TelegramClient, enabled: bool = True):
        self.client = client
        self.enabled = enabled
        self._task: Optional[asyncio.Task] = None
        self._running = False

    async def forcar_offline(self):
        if not self.enabled or not self.client or not self.client.is_connected():
            return
        try:
            await self.client(UpdateStatusRequest(offline=True))
        except Exception:
            pass

    async def _loop(self):
        while self._running:
            await self.forcar_offline()
            await asyncio.sleep(25)

    def iniciar(self):
        if self.enabled and not self._running:
            self._running = True
            self._task = asyncio.create_task(self._loop())

    async def parar(self):
        self._running = False
        if self._task:
            self._task.cancel()
            try:
                await self._task
            except asyncio.CancelledError:
                pass
        await self.forcar_offline()


class AntiBanManager:
    def __init__(
        self,
        profile: dict,
        emit_log: Callable[[str, str], None],
        cancel_event: asyncio.Event,
    ):
        self.delay_min = profile["delay_min"]
        self.delay_max = profile["delay_max"]
        self.batch_size = profile["batch_size"]
        self.batch_pause = profile["batch_pause"]
        self.contador = 0
        self.emit_log = emit_log
        self.cancel_event = cancel_event

    async def aguardar_entre_envios(self):
        self.contador += 1
        if self.contador % self.batch_size == 0:
            pausa = random.uniform(*self.batch_pause)
            self.emit_log(
                f"Pausa anti-ban de lote ({self.contador} envios): {pausa:.1f}s...",
                "info",
            )
            await dormir_cancelavel(pausa, self.cancel_event)
        else:
            espera = random.uniform(self.delay_min, self.delay_max)
            if espera > 0:
                await dormir_cancelavel(espera, self.cancel_event)


# ======================== ESTADO GLOBAL (COM THROTTLING DE WS) ========================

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


class AppState:
    def __init__(self):
        self.cfg = carregar_config()
        self.user_client: Optional[TelegramClient] = None
        self.ghost: Optional[GhostController] = None
        self.account_limits: Optional[AccountLimits] = None
        self.pending_phone: Optional[str] = None
        self.pending_code_hash: Optional[str] = None
        self.auth_tokens: set = set()
        self.ws_clients: set = set()
        self.upload_task: Optional[asyncio.Task] = None
        self.cancel_event: asyncio.Event = asyncio.Event()
        self.active_run_id: int = 0
        self.encoder: str = "libx264"
        self.upload_status: dict = criar_status_limpo("idle")
        self.logs: List[dict] = []
        self._last_status_emit: float = 0.0

    def emit(self, event_type: str, data, force: bool = False):
        # Limita emissões contínuas de 'status' a ~2.5/s para nunca sobrecarregar o navegador
        if event_type == "status" and not force:
            now = time.monotonic()
            if now - self._last_status_emit < 0.40:
                return
            self._last_status_emit = now
        elif event_type == "status":
            self._last_status_emit = time.monotonic()

        if not self.ws_clients:
            return
        payload = json.dumps({"type": event_type, "data": data}, ensure_ascii=False)
        for ws in list(self.ws_clients):
            asyncio.create_task(self._safe_ws_send(ws, payload))

    async def _safe_ws_send(self, ws, payload: str):
        try:
            await ws.send_str(payload)
        except Exception:
            self.ws_clients.discard(ws)

    def log(self, msg: str, level: str = "info"):
        item = {"msg": msg, "level": level}
        self.logs.append(item)
        if len(self.logs) > 160:
            self.logs = self.logs[-160:]
        self.emit("log", item)

    async def init_startup(self):
        self.encoder = await detectar_encoder_video()
        await self.tentar_reconectar_sessao_existente()

    async def garantir_user_client(self) -> TelegramClient:
        if self.user_client and self.user_client.is_connected():
            return self.user_client
        if not self.cfg.get("api_id") or not self.cfg.get("api_hash"):
            raise RuntimeError("API ID e API Hash não configurados.")
        session_path = str(SESSIONS_DIR / self.cfg.get("session_name", "conta_principal"))
        self.user_client = TelegramClient(
            session_path,
            int(self.cfg["api_id"]),
            self.cfg["api_hash"],
            flood_sleep_threshold=60,
            connection_retries=10,
            retry_delay=3,
            auto_reconnect=True,
            receive_updates=False,
        )
        await self.user_client.connect()
        return self.user_client

    async def tentar_reconectar_sessao_existente(self):
        if not self.cfg.get("api_id") or not self.cfg.get("api_hash"):
            return
        try:
            client = await self.garantir_user_client()
            if await client.is_user_authorized():
                await self.atualizar_diagnostico_conta()
        except Exception as e:
            logging.warning(f"Reconexão automática ignorada: {e}")

    async def atualizar_diagnostico_conta(self) -> Optional[AccountLimits]:
        if not self.user_client:
            return None
        me = await self.user_client.get_me()
        is_premium = bool(getattr(me, "premium", False))
        nome = f"{me.first_name or ''} {me.last_name or ''}".strip() or f"ID {me.id}"
        self.account_limits = AccountLimits(
            user_id=me.id,
            nome=nome,
            username=f"@{me.username}" if me.username else "sem_user",
            is_premium=is_premium,
            max_upload_bytes=PREMIUM_MAX_BYTES if is_premium else FREE_MAX_BYTES,
            safe_target_bytes=PREMIUM_TARGET_BYTES if is_premium else FREE_TARGET_BYTES,
        )
        if self.ghost:
            await self.ghost.parar()
        self.ghost = GhostController(self.user_client, enabled=self.cfg.get("ghost_mode", True))
        self.ghost.iniciar()
        return self.account_limits

    def verificar_token(self, request: web.Request) -> bool:
        token = request.headers.get("X-Auth-Token") or request.query.get("token")
        return bool(token and token in self.auth_tokens and self.account_limits is not None)


state = AppState()


# ======================== TRANSCODIFICAÇÃO, BOTS E TÓPICOS ========================

async def reprocessar_video_web(
    video_path: Path,
    max_bytes: int,
    target_bytes: int,
    encoder: str,
    cancel_event: asyncio.Event,
) -> Optional[Path]:
    if encoder == "none":
        state.log("FFmpeg não encontrado no PATH. Impossível reprocessar vídeo.", "error")
        return None

    meta = obter_metadados_video(video_path)
    duration = meta["duration"]
    orig_h = meta["height"]
    if duration <= 1:
        state.log(f"Duração inválida em {video_path.name}.", "error")
        return None

    fator_margem = 0.94

    for tentativa in range(1, 4):
        if cancel_event.is_set():
            raise asyncio.CancelledError()

        alvo_atual = int(target_bytes * (0.86 ** (tentativa - 1)))
        total_kbps = int((alvo_atual * 8) / (duration * 1000))
        audio_kbps = 128 if total_kbps >= 1400 else (96 if total_kbps >= 700 else 64)
        video_kbps = max(250, int((total_kbps - audio_kbps) * fator_margem))
        maxrate_kbps = int(video_kbps * 1.15)
        bufsize_kbps = int(video_kbps * 2.0)

        target_h = escolher_altura_alvo(orig_h, video_kbps, tentativa)
        out_path = TEMP_DIR / f"reproc_{random.randint(1000, 999999)}_{video_path.stem}.mp4"

        state.log(
            f"Reprocessando {video_path.name} ({orig_h}p -> {target_h}p | {video_kbps} kbps | {encoder}) [{tentativa}/3]",
            "warn",
        )
        state.upload_status["phase"] = f"transcode ({target_h}p / {encoder})"
        state.emit("status", state.upload_status, force=True)

        cmd = [
            "ffmpeg", "-y", "-hide_banner", "-loglevel", "error",
            "-i", str(video_path), "-map", "0:v:0", "-map", "0:a:0?",
        ]
        if target_h < orig_h:
            cmd += ["-vf", f"scale=-2:{target_h}"]

        if encoder == "h264_nvenc":
            cmd += [
                "-c:v", "h264_nvenc", "-preset", "p5", "-rc", "vbr",
                "-b:v", f"{video_kbps}k", "-maxrate", f"{maxrate_kbps}k",
                "-bufsize", f"{bufsize_kbps}k", "-pix_fmt", "yuv420p",
            ]
        else:
            cmd += [
                "-c:v", "libx264", "-preset", "veryfast",
                "-b:v", f"{video_kbps}k", "-maxrate", f"{maxrate_kbps}k",
                "-bufsize", f"{bufsize_kbps}k", "-pix_fmt", "yuv420p",
            ]

        cmd += [
            "-c:a", "aac", "-b:a", f"{audio_kbps}k", "-ac", "2",
            "-movflags", "+faststart", "-progress", "pipe:1", "-nostats",
            str(out_path),
        ]

        proc = await asyncio.create_subprocess_exec(
            *cmd, stdout=asyncio.subprocess.PIPE, stderr=asyncio.subprocess.PIPE
        )

        try:
            assert proc.stdout is not None
            while True:
                if cancel_event.is_set():
                    raise asyncio.CancelledError()
                line_bytes = await proc.stdout.readline()
                if not line_bytes:
                    break
                line = line_bytes.decode("utf-8", errors="ignore").strip()
                if line.startswith("out_time_us=") or line.startswith("out_time_ms="):
                    val_str = line.split("=", 1)[1]
                    if val_str.isdigit():
                        pct = min(100.0, (int(val_str) / 1_000_000.0 / duration) * 100.0)
                        state.upload_status["file_pct"] = round(pct, 1)
                        state.emit("status", state.upload_status)
            rc = await proc.wait()
        except asyncio.CancelledError:
            if proc.returncode is None:
                proc.terminate()
                try:
                    await asyncio.wait_for(proc.wait(), timeout=3)
                except asyncio.TimeoutError:
                    proc.kill()
            out_path.unlink(missing_ok=True)
            raise

        if rc != 0 or not out_path.exists():
            out_path.unlink(missing_ok=True)
            if encoder == "h264_nvenc":
                state.log("NVENC falhou neste vídeo; alternando para CPU (libx264)...", "warn")
                encoder = "libx264"
                continue
            return None

        novo_tam = out_path.stat().st_size
        if novo_tam <= max_bytes:
            tam_orig_fmt = formatar_tamanho(video_path.stat().st_size)
            tam_novo_fmt = formatar_tamanho(novo_tam)
            state.log(f"Vídeo convertido: {tam_orig_fmt} -> {tam_novo_fmt} ({target_h}p)", "ok")
            return out_path

        out_path.unlink(missing_ok=True)

    return None


async def conectar_bots_ativos(cfg: dict, cancel_event: asyncio.Event) -> List[Tuple[dict, TelegramClient]]:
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
            cfg["api_hash"],
            flood_sleep_threshold=30,
            connection_retries=3,
            retry_delay=2,
            auto_reconnect=True,
            receive_updates=False,
        )
        try:
            await asyncio.wait_for(
                bot_client.start(bot_token=bot_info["token"]), timeout=20.0
            )
            me = await asyncio.wait_for(bot_client.get_me(), timeout=10.0)
            bot_info["username"] = f"@{me.username}"
            conectados.append((bot_info, bot_client))
            state.log(f"Bot conectado: {bot_info['nome']} ({bot_info['username']})", "ok")
        except asyncio.TimeoutError:
            state.log(f"Timeout (20s) ao conectar bot '{bot_info['nome']}'. Pulando bot.", "warn")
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
                await bot_client.disconnect()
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


async def promover_bots(user_client: TelegramClient, entity, is_forum: bool, bots: list):
    if not bots:
        return entity

    entity = await garantir_supergrupo_se_basico(user_client, entity)
    input_ch = await user_client.get_input_entity(entity)

    rights_kwargs = {
        "post_messages": not is_forum,
        "edit_messages": not is_forum,
        "delete_messages": True,
        "invite_users": True,
        "pin_messages": True,
    }
    if "manage_topics" in inspect.signature(ChatAdminRights.__init__).parameters:
        rights_kwargs["manage_topics"] = is_forum
    direitos = ChatAdminRights(**rights_kwargs)

    for bot_info, _ in bots:
        username = bot_info.get("username")
        if not username:
            continue
        try:
            bot_user = await user_client.get_input_entity(username)
            try:
                await user_client(InviteToChannelRequest(input_ch, [bot_user]))
            except (UserAlreadyParticipantError, Exception):
                pass
            await user_client(
                EditAdminRequest(
                    channel=input_ch, user_id=bot_user, admin_rights=direitos, rank="UploaderBot"
                )
            )
            state.log(f"Bot {username} promovido a admin no destino.", "ok")
            await asyncio.sleep(1.2)
        except Exception as e:
            state.log(f"Aviso ao promover {username}: {e}", "warn")

    return entity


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
            return await bot_client.get_entity(target_id)
        except Exception:
            return await bot_client.get_entity(peer_cls(real_id))

    try:
        return await tentar()
    except Exception:
        pass

    try:
        await bot_client.catch_up()
        await asyncio.sleep(0.8)
        return await tentar()
    except Exception:
        pass

    username = bot_info.get("username", "")
    try:
        ping_txt = f". {username}".strip()
        ping_msg = await user_client.send_message(
            user_entity, ping_txt, reply_to=1 if eh_forum else None
        )
        await asyncio.sleep(1.4)
        try:
            await bot_client.catch_up()
        except Exception:
            pass
        try:
            await user_client.delete_messages(user_entity, [ping_msg.id])
        except Exception:
            pass
        return await tentar()
    except Exception:
        return None


async def obter_ou_criar_topico(
    user_client: TelegramClient,
    entity,
    target_id: int,
    nome_topico: Optional[str],
    db: Optional[ProgressDB],
    use_progress_db: bool,
    cancel_event: asyncio.Event,
) -> Optional[int]:
    if not nome_topico:
        return 1

    nome_limpo = nome_topico.strip()[:120]
    if not nome_limpo:
        return 1

    if use_progress_db and db:
        cached = db.obter_topico(target_id, nome_limpo)
        if cached:
            return cached

    input_ent = await user_client.get_input_entity(entity)
    target_kwarg = {"peer": input_ent} if FORUM_USES_PEER else {"channel": input_ent}

    try:
        remotos = await user_client(
            GetForumTopicsRequest(
                **target_kwarg,
                offset_date=None,
                offset_id=0,
                offset_topic=0,
                limit=100,
                q=nome_limpo,
            )
        )
        for t in getattr(remotos, "topics", []):
            if getattr(t, "title", "").strip().lower() == nome_limpo.lower():
                if use_progress_db and db:
                    db.salvar_topico(target_id, nome_limpo, t.id)
                return t.id
    except Exception:
        pass

    while not cancel_event.is_set():
        try:
            res = await user_client(
                CreateForumTopicRequest(**target_kwarg, title=nome_limpo)
            )
            topic_id = None
            for upd in getattr(res, "updates", []):
                if hasattr(upd, "id") and isinstance(upd.id, int):
                    topic_id = upd.id
                    break
                msg = getattr(upd, "message", None)
                if msg and hasattr(msg, "id"):
                    topic_id = msg.id
                    break
            if topic_id:
                if use_progress_db and db:
                    db.salvar_topico(target_id, nome_limpo, topic_id)
                state.log(f"Tópico criado: {nome_limpo} (ID {topic_id})", "ok")
                await dormir_cancelavel(random.uniform(1.5, 2.8), cancel_event)
                return topic_id
            return None
        except FloodWaitError as e:
            state.log(f"FloodWait ({e.seconds}s) ao criar tópico...", "warn")
            await dormir_cancelavel(e.seconds + 5, cancel_event)

    raise asyncio.CancelledError()


# ======================== AUXILIARES DO FLUXO DE UPLOAD ========================

def _gerar_mapa_tags(
    plano_topicos: list,
    raiz: Path,
    tag_style: str,
    tag_prefix: str,
) -> Dict[str, str]:
    mapa_tags: Dict[str, str] = {}
    global_idx = 0
    modulo_seq = 0
    for _, secoes in plano_topicos:
        for _, arqs in secoes:
            modulo_seq += 1
            for idx_local, arq in enumerate(arqs, start=1):
                rel_key = str(arq.relative_to(raiz))
                mapa_tags[rel_key] = gerar_tag_aula(
                    tag_style, tag_prefix, global_idx, modulo_seq, idx_local
                )
                global_idx += 1
    return mapa_tags


async def _preparar_thumb_fixa(params: dict) -> dict:
    thumb_cfg = {
        "tipo": params.get("thumb_mode", "video_auto"),
        "segundo": int(params.get("thumb_second", 5)),
    }
    thumb_src = (params.get("thumb_path") or "").strip('"')
    if not thumb_src or not Path(thumb_src).exists():
        return thumb_cfg

    if thumb_cfg["tipo"] == "imagem":
        thumb_cfg["path"] = normalizar_thumb_jpeg(
            Path(thumb_src), TEMP_DIR / "thumb_fixa.jpg"
        )
    elif thumb_cfg["tipo"] == "video_fixo":
        thumb_cfg["path"] = await extrair_thumb_de_video(
            Path(thumb_src), thumb_cfg["segundo"], TEMP_DIR / "thumb_vid_fixa.jpg"
        )
    return thumb_cfg


async def _resolver_ou_criar_destino(
    user_client: TelegramClient,
    params: dict,
    raiz: Path,
    bots_conectados: list,
    forum_layout: str,
    cancel_event: asyncio.Event,
) -> Tuple[object, int, bool]:
    dest_mode = params.get("dest_mode", "existing")
    eh_forum = False

    if dest_mode == "existing":
        entity = await user_client.get_entity(int(params["dest_id"]))
        eh_forum = bool(getattr(entity, "forum", False))

        if params.get("convert_existing_forum", False) and not getattr(entity, "broadcast", False):
            entity, eh_forum = await ativar_topicos_no_grupo(user_client, entity, forum_layout)
            state.emit("dialogs_refresh", {})
        elif isinstance(entity, Chat) and bots_conectados and params.get("promote_bots", True):
            entity = await garantir_supergrupo_se_basico(user_client, entity)
            state.emit("dialogs_refresh", {})

        if bots_conectados and params.get("promote_bots", True):
            entity = await promover_bots(user_client, entity, eh_forum, bots_conectados)

    elif dest_mode == "create_forum":
        titulo = (params.get("new_title") or "").strip() or raiz.name
        desc = (params.get("new_desc") or "").strip() or "Acervo organizado"

        create_kwargs = {
            "title": titulo,
            "about": desc,
            "megagroup": True,
            "broadcast": False,
        }
        if "forum" in inspect.signature(CreateChannelRequest.__init__).parameters:
            create_kwargs["forum"] = True

        res = await user_client(CreateChannelRequest(**create_kwargs))
        entity = res.chats[0]
        state.log(
            f"Supergrupo criado: {titulo}. Ativando Tópicos em modo {forum_layout.upper()}...",
            "info",
        )
        await dormir_cancelavel(1.5, cancel_event)

        entity, eh_forum = await ativar_topicos_no_grupo(user_client, entity, forum_layout)
        if bots_conectados:
            entity = await promover_bots(user_client, entity, eh_forum, bots_conectados)
        state.emit("dialogs_refresh", {})

    else:
        titulo = (params.get("new_title") or "").strip() or raiz.name
        desc = (params.get("new_desc") or "").strip() or "Acervo organizado"
        res = await user_client(
            CreateChannelRequest(title=titulo, about=desc, broadcast=True, megagroup=False)
        )
        entity = res.chats[0]
        eh_forum = False
        state.log(f"Canal criado: {titulo}", "ok")
        await dormir_cancelavel(1.2, cancel_event)
        if bots_conectados:
            entity = await promover_bots(user_client, entity, eh_forum, bots_conectados)
        state.emit("dialogs_refresh", {})

    return entity, utils.get_peer_id(entity), eh_forum


async def _preparar_workers(
    user_client: TelegramClient,
    entity,
    target_id: int,
    eh_forum: bool,
    bots_conectados: list,
    use_bots: bool,
    cancel_event: asyncio.Event,
) -> List[Tuple[str, TelegramClient, object]]:
    workers: List[Tuple[str, TelegramClient, object]] = []

    if bots_conectados and use_bots:
        for b_info, b_client in bots_conectados:
            if cancel_event.is_set():
                raise asyncio.CancelledError()
            ent_b = await resolver_entidade_para_bot(
                user_client, entity, b_info, b_client, target_id, eh_forum
            )
            if ent_b is not None:
                workers.append((f"Bot:{b_info['nome']}", b_client, ent_b))
                state.log(f"Bot {b_info['nome']} pronto para envio no destino.", "ok")
            else:
                state.log(
                    f"Bot {b_info['nome']} não conseguiu cachear o chat privado. Pulando.",
                    "warn",
                )

    if not workers:
        workers.append(("ContaPrincipal", user_client, entity))
    return workers


def _montar_midia_e_legenda(
    arquivo: Path,
    arquivo_envio: Path,
    preset: dict,
    ctx_msg: dict,
    enable_tables: bool,
    tag_aula: str,
    tag_blockquote: bool,
) -> Tuple[str, Optional[list], bool, bool]:
    ext = arquivo.suffix.lower()
    is_video = ext in VIDEO_EXTS
    is_pdf = ext in PDF_EXTS
    is_image = ext in IMAGE_EXTS

    if is_video:
        meta_v = obter_metadados_video(arquivo_envio)
        ctx_msg["duracao"] = formatar_duracao(meta_v["duration"])
        ctx_msg["resolucao"] = f"{meta_v['height']}p" if meta_v["height"] else ""
        ctx_msg["icon"] = preset.get("video_icon", "🎬")
        tpl_usado = preset.get("video_template", "{icon} {nome}")
        block_fmt = preset.get("video_block_format", "none")
        attributes = [
            DocumentAttributeVideo(
                duration=int(meta_v["duration"]),
                w=meta_v["width"],
                h=meta_v["height"],
                supports_streaming=True,
            ),
            DocumentAttributeFilename(arquivo_envio.name),
        ]
        supports_streaming = True
        force_document = False
    elif is_pdf:
        ctx_msg["icon"] = preset.get("pdf_icon", "📄")
        tpl_usado = preset.get("pdf_template", "{icon} {nome}")
        block_fmt = preset.get("pdf_block_format", "none")
        attributes = [DocumentAttributeFilename(arquivo_envio.name)]
        supports_streaming = False
        force_document = True
    else:
        ctx_msg["icon"] = preset.get("outros_icon", "📎")
        tpl_usado = preset.get("outros_template", "{icon} {nome}")
        block_fmt = preset.get("outros_block_format", "none")
        attributes = None if is_image else [DocumentAttributeFilename(arquivo_envio.name)]
        supports_streaming = False
        force_document = not is_image

    caption_renderizada = renderizar_template(tpl_usado, ctx_msg)
    caption_html = aplicar_formato_bloco(caption_renderizada, block_fmt)

    if enable_tables and "{tag}" not in tpl_usado:
        tag_esc = html_lib.escape(tag_aula)
        if tag_blockquote:
            caption_html = f"{_bq(tag_esc)}\n{_bq(caption_html)}"
        else:
            caption_html = f"<b>{tag_esc}</b>\n{caption_html}"

    return caption_html, attributes, supports_streaming, force_document


async def _enviar_nao_video_em_partes(
    arquivo: Path,
    tamanho: int,
    target_bytes: int,
    tag_aula: str,
    enable_tables: bool,
    tag_blockquote: bool,
    w_name: str,
    w_client: TelegramClient,
    w_ent,
    topic_id: Optional[int],
    fast_pools: Dict[int, FastSenderPool],
    parallel_conns: int,
    antiban: AntiBanManager,
    cancel_event: asyncio.Event,
) -> Tuple[int, Optional[int]]:
    total_partes = math.ceil(tamanho / target_bytes)
    state.log(f"Dividindo arquivo grande {arquivo.name} em {total_partes} partes...", "warn")

    ultimo_id = 0
    primeiro_id: Optional[int] = None

    with open(arquivo, "rb") as src:
        for p_idx in range(1, total_partes + 1):
            if cancel_event.is_set():
                raise asyncio.CancelledError()

            parte_path = TEMP_DIR / f"{arquivo.name}.part{p_idx:03d}"
            restante = min(target_bytes, tamanho - src.tell())
            try:
                with open(parte_path, "wb") as dst:
                    while restante > 0:
                        bloco = src.read(min(8 * MIB, restante))
                        if not bloco:
                            break
                        dst.write(bloco)
                        restante -= len(bloco)

                cap_raw = html_lib.escape(f"{arquivo.stem} [Parte {p_idx}/{total_partes}]")
                if enable_tables:
                    tag_esc = html_lib.escape(tag_aula)
                    cap_p = (
                        f"{_bq(tag_esc)}\n{_bq(cap_raw)}"
                        if tag_blockquote
                        else f"<b>{tag_esc}</b>\n{cap_raw}"
                    )
                else:
                    cap_p = cap_raw

                ultimo_id = await _upload_unico_arquivo(
                    w_name, w_client, w_ent, parte_path, cap_p,
                    None, [DocumentAttributeFilename(parte_path.name)],
                    False, True, topic_id, fast_pools, parallel_conns, cancel_event,
                )
                if primeiro_id is None:
                    primeiro_id = ultimo_id
                await antiban.aguardar_entre_envios()
            finally:
                parte_path.unlink(missing_ok=True)

    return ultimo_id, primeiro_id


async def _publicar_e_vincular_tabela_geral(
    user_client: TelegramClient,
    w_gen_client: TelegramClient,
    w_gen_ent,
    entity,
    target_id: int,
    eh_forum: bool,
    titulo_curso: str,
    registros_mini_tabelas: List[dict],
    pin_general_table: bool,
    cancel_event: asyncio.Event,
):
    state.upload_status["phase"] = "gerando Tabela Geral"
    state.emit("status", state.upload_status, force=True)

    topic_geral = 1 if eh_forum else None
    partes_geral = montar_html_tabela_geral(
        titulo_curso=titulo_curso,
        registros_mini=registros_mini_tabelas,
        entity=entity,
        target_id=target_id,
    )

    tabela_geral_msg_id: Optional[int] = None
    for idx_g, p_html in enumerate(partes_geral):
        gid = await enviar_html_seguro(
            w_gen_client, w_gen_ent, p_html, topic_geral, cancel_event
        )
        if idx_g == 0:
            tabela_geral_msg_id = gid

    if not tabela_geral_msg_id:
        return

    state.log(
        f"Tabela Geral publicada com {len(registros_mini_tabelas)} mini tabela(s) vinculadas!",
        "ok",
    )

    if pin_general_table:
        try:
            await user_client.pin_message(entity, tabela_geral_msg_id, notify=False)
            state.log("Tabela Geral fixada no topo do destino.", "ok")
        except Exception as e:
            state.log(f"Aviso: não foi possível fixar a Tabela Geral ({e}).", "warn")

    link_geral = montar_link_mensagem(entity, target_id, tabela_geral_msg_id, topic_geral)
    for reg in registros_mini_tabelas:
        if not reg.get("sender_client") or not reg.get("is_single_part"):
            continue
        link_ini = (
            montar_link_mensagem(entity, target_id, reg["first_msg_id"], reg.get("topic_id"))
            if reg.get("first_msg_id")
            else None
        )
        html_final = montar_html_mini_tabela(
            titulo_modulo=reg["title"],
            itens=reg["itens"],
            link_inicio_modulo=link_ini,
            link_tabela_geral=link_geral,
        )[0]
        await editar_html_seguro(
            reg["sender_client"],
            reg["sender_ent"],
            reg["mini_msg_id"],
            html_final,
            cancel_event,
        )


# ======================== ORQUESTRADOR PRINCIPAL DE UPLOAD ========================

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
        reuse_mode = (params.get("reuse_mode") or "").strip().lower()  # "reuse" | "reupload" | ""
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
            "current_file": "",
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
            user_client, entity, target_id, eh_forum,
            bots_conectados, params.get("use_bots", True), cancel_event,
        )

        def deve_pular(rel_path: str) -> bool:
            if rel_path in skip_rel_paths:
                return True
            if not force_reupload and use_progress_db and db and db.ja_enviado(target_id, rel_path):
                return True
            return False

        topicos_detectados = [t for t, _ in plano_topicos if t is not None]
        tab_label = f"ATIVADO ({tag_style})" if enable_tables else "DESATIVADO"
        db_label = "ATIVADO" if use_progress_db else "DESATIVADO"
        skip_label = f" | Pulando {len(skip_rel_paths)} remoto(s)" if skip_rel_paths else ""
        state.log(
            f"Iniciando envio: {total_arquivos} arquivo(s) | {len(topicos_detectados)} tópico(s) | "
            f"Tabelas/Tags #: {tab_label} | Fast x{parallel_conns} | DB: {db_label}{skip_label}",
            "info",
        )

        registros_mini_tabelas: List[dict] = []
        worker_idx = 0
        seq_global = 0

        def registrar_aproveitado(
            rel_path: str,
            arquivo: Path,
            module_key: str,
            module_title: str,
            tag_aula: str,
            seq_num: int,
        ) -> Optional[int]:
            rem = remote_existing_map.get(rel_path)
            if rem and rem.get("msg_id"):
                mid_remoto = int(rem["msg_id"])
                if use_progress_db and db:
                    db.marcar_enviado(
                        target_id,
                        rel_path,
                        mid_remoto,
                        rem.get("size") or arquivo.stat().st_size,
                        module_key,
                        module_title,
                        tag_aula,
                        seq_num,
                    )
                return mid_remoto
            if use_progress_db and db:
                return db.obter_msg_id(target_id, rel_path)
            return None

        for topico_idx, (nome_topico, secoes) in enumerate(plano_topicos, start=1):
            if cancel_event.is_set():
                raise asyncio.CancelledError()

            topic_id: Optional[int] = None
            if modo == "subpastas" and eh_forum:
                topic_id = await obter_ou_criar_topico(
                    user_client, entity, target_id, nome_topico, db, use_progress_db, cancel_event
                )

            for secao_idx, (nome_secao, arquivos) in enumerate(secoes, start=1):
                if cancel_event.is_set():
                    raise asyncio.CancelledError()

                rotulo_secao = (
                    nome_secao
                    if (eh_forum or not nome_topico or nome_secao == nome_topico)
                    else f"{nome_topico} / {nome_secao}"
                )
                titulo_completo_tabela = (
                    f"{nome_topico} - {nome_secao}"
                    if (nome_topico and nome_secao != nome_topico)
                    else rotulo_secao
                )
                module_key = nome_topico or nome_secao
                module_title = nome_topico or rotulo_secao
                mini_key = f"{nome_topico or ''}::{nome_secao}"

                itens_tabela = [(mapa_tags[str(a.relative_to(raiz))], a.stem) for a in arquivos]
                primeira_tag = itens_tabela[0][0] if itens_tabela else ""
                ultima_tag = itens_tabela[-1][0] if itens_tabela else ""

                pendentes_secao = [
                    a for a in arquivos if not deve_pular(str(a.relative_to(raiz)))
                ]
                if not pendentes_secao:
                    for a_skip in arquivos:
                        seq_global += 1
                        rp_skip = str(a_skip.relative_to(raiz))
                        registrar_aproveitado(
                            rp_skip, a_skip, module_key, module_title,
                            mapa_tags[rp_skip], seq_global,
                        )
                    state.upload_status["skipped"] += len(arquivos)
                    state.emit("status", state.upload_status)
                    if enable_tables and use_progress_db and db:
                        mini_salva = db.obter_mini_tabela(target_id, mini_key)
                        if mini_salva:
                            registros_mini_tabelas.append(mini_salva)
                    continue

                _, w_head_client, w_head_ent = workers[worker_idx % len(workers)]

                if (
                    preset.get("usar_figurinha_invisivel")
                    and preset.get("figurinha_posicao") in ("antes", "ambos")
                ):
                    await enviar_figurinha_invisivel(
                        w_head_client, user_client, w_head_ent, topic_id, preset, cancel_event
                    )
                    await dormir_cancelavel(1.0, cancel_event)

                mini_msg_id: Optional[int] = None
                mini_html_partes: List[str] = []

                if enable_tables:
                    mini_html_partes = montar_html_mini_tabela(
                        titulo_modulo=titulo_completo_tabela,
                        itens=itens_tabela,
                    )
                    for idx_p, parte_html in enumerate(mini_html_partes):
                        mid = await enviar_html_seguro(
                            w_head_client, w_head_ent, parte_html, topic_id, cancel_event
                        )
                        if idx_p == 0:
                            mini_msg_id = mid
                    if mini_msg_id:
                        state.log(
                            f"Mini Tabela enviada: {titulo_completo_tabela} ({primeira_tag} → {ultima_tag})",
                            "ok",
                        )
                elif preset.get("enviar_nome_subpasta_antes", True):
                    await enviar_cabecalho_subpasta(
                        client=w_head_client,
                        entity=w_head_ent,
                        topic_id=topic_id,
                        preset=preset,
                        nome_pasta=rotulo_secao,
                        nome_subpasta=arquivos[0].parent.name or rotulo_secao,
                        indice_pasta=secao_idx if eh_forum else topico_idx,
                        total_pastas=len(secoes) if eh_forum else len(plano_topicos),
                        total_arquivos_pasta=len(arquivos),
                        cancel_event=cancel_event,
                    )

                first_lesson_msg_id: Optional[int] = None

                for idx_arq, arquivo in enumerate(arquivos, start=1):
                    if cancel_event.is_set():
                        raise asyncio.CancelledError()

                    seq_global += 1
                    rel_path = str(arquivo.relative_to(raiz))
                    tag_aula = mapa_tags[rel_path]

                    if deve_pular(rel_path):
                        mid_aproveitado = registrar_aproveitado(
                            rel_path, arquivo, module_key, module_title, tag_aula, seq_global
                        )
                        if first_lesson_msg_id is None and mid_aproveitado:
                            first_lesson_msg_id = mid_aproveitado
                        state.upload_status["skipped"] += 1
                        state.emit("status", state.upload_status)
                        continue

                    tamanho = arquivo.stat().st_size
                    if tamanho == 0:
                        state.log(f"Arquivo vazio ignorado: {arquivo.name}", "warn")
                        state.upload_status["failed"] += 1
                        continue

                    w_name, w_client, w_ent = workers[worker_idx % len(workers)]
                    worker_idx += 1
                    is_bot = w_name.startswith("Bot:")

                    if is_bot and tamanho > BOT_MAX_BYTES and limits.is_premium:
                        tam_fmt = formatar_tamanho(tamanho)
                        state.log(
                            f"{arquivo.name} ({tam_fmt}) > 2GB -> roteando para Conta Premium.",
                            "info",
                        )
                        w_name, w_client, w_ent, is_bot = "ContaPrincipal", user_client, entity, False

                    max_bytes = BOT_MAX_BYTES if is_bot else limits.max_upload_bytes
                    target_bytes = BOT_TARGET_BYTES if is_bot else limits.safe_target_bytes

                    state.upload_status["current_file"] = f"{tag_aula} • {rel_path}" if enable_tables else rel_path
                    state.upload_status["file_pct"] = 0.0
                    state.upload_status["phase"] = f"enviando ({w_name})"
                    state.emit("status", state.upload_status, force=True)

                    ext = arquivo.suffix.lower()
                    is_video = ext in VIDEO_EXTS
                    is_image = ext in IMAGE_EXTS
                    arquivo_envio = arquivo
                    temp_reproc: Optional[Path] = None
                    temp_thumb: Optional[Path] = None

                    try:
                        if tamanho > max_bytes and is_video:
                            temp_reproc = await reprocessar_video_web(
                                arquivo, max_bytes, target_bytes, state.encoder, cancel_event
                            )
                            if not temp_reproc:
                                state.upload_status["failed"] += 1
                                continue
                            arquivo_envio = temp_reproc

                        elif tamanho > max_bytes and not is_video:
                            ultimo_id, primeiro_parte_id = await _enviar_nao_video_em_partes(
                                arquivo, tamanho, target_bytes, tag_aula,
                                enable_tables, tag_blockquote, w_name, w_client, w_ent,
                                topic_id, fast_pools, parallel_conns, antiban, cancel_event,
                            )
                            if first_lesson_msg_id is None and primeiro_parte_id:
                                first_lesson_msg_id = primeiro_parte_id
                            if use_progress_db and db:
                                db.marcar_enviado(
                                    target_id, rel_path, ultimo_id, tamanho,
                                    module_key, module_title, tag_aula, seq_global,
                                )
                            state.upload_status["done"] += 1
                            state.emit("status", state.upload_status, force=True)
                            continue

                        tp_arq, _, sub_imediata = obter_hierarquia_arquivo(arquivo, raiz)
                        ctx_msg = {
                            "tag": tag_aula,
                            "nome": arquivo.stem,
                            "arquivo": arquivo.name,
                            "topico": tp_arq or (raiz.name or ""),
                            "pasta": rotulo_secao,
                            "subpasta": sub_imediata,
                            "indice": idx_arq,
                            "total": len(arquivos),
                            "tamanho": formatar_tamanho(arquivo_envio.stat().st_size),
                            "duracao": "00:00",
                            "resolucao": "",
                        }
                        caption_html, attributes, supports_streaming, force_document = _montar_midia_e_legenda(
                            arquivo, arquivo_envio, preset, ctx_msg,
                            enable_tables, tag_aula, tag_blockquote,
                        )

                        thumb_final: Optional[Path] = None
                        if thumb_cfg["tipo"] in ("imagem", "video_fixo"):
                            thumb_final = thumb_cfg.get("path")
                        elif thumb_cfg["tipo"] == "video_auto" and is_video:
                            temp_thumb = TEMP_DIR / f"th_{random.randint(1000, 999999)}.jpg"
                            thumb_final = await extrair_thumb_de_video(
                                arquivo_envio, thumb_cfg["segundo"], temp_thumb
                            )

                        if is_image and thumb_final:
                            attributes = [DocumentAttributeFilename(arquivo_envio.name)]
                            force_document = True

                        msg_id = await _upload_unico_arquivo(
                            w_name, w_client, w_ent, arquivo_envio, caption_html,
                            thumb_final, attributes, supports_streaming, force_document,
                            topic_id, fast_pools, parallel_conns, cancel_event,
                        )
                        if first_lesson_msg_id is None:
                            first_lesson_msg_id = msg_id
                        if use_progress_db and db:
                            db.marcar_enviado(
                                target_id, rel_path, msg_id, arquivo_envio.stat().st_size,
                                module_key, module_title, tag_aula, seq_global,
                            )
                        state.upload_status["done"] += 1
                        prefixo_log = f"{tag_aula} " if enable_tables else ""
                        state.log(f"Enviado: {prefixo_log}{arquivo.name} [{w_name}]", "ok")
                        state.emit("status", state.upload_status, force=True)
                        await antiban.aguardar_entre_envios()

                    except asyncio.CancelledError:
                        raise
                    except Exception as e:
                        logging.error(f"Erro em {rel_path}: {e}")
                        state.log(f"Falha em {arquivo.name}: {e}", "error")
                        state.upload_status["failed"] += 1
                        state.emit("status", state.upload_status, force=True)
                    finally:
                        if temp_reproc and temp_reproc.exists():
                            temp_reproc.unlink(missing_ok=True)
                        if temp_thumb and temp_thumb.exists():
                            temp_thumb.unlink(missing_ok=True)

                if enable_tables and mini_msg_id:
                    if first_lesson_msg_id:
                        link_inicio = montar_link_mensagem(
                            entity, target_id, first_lesson_msg_id, topic_id
                        )
                        html_atualizado = montar_html_mini_tabela(
                            titulo_modulo=titulo_completo_tabela,
                            itens=itens_tabela,
                            link_inicio_modulo=link_inicio,
                        )[0]
                        await editar_html_seguro(
                            w_head_client, w_head_ent, mini_msg_id, html_atualizado, cancel_event
                        )

                    registros_mini_tabelas.append(
                        {
                            "module_key": mini_key,
                            "title": titulo_completo_tabela,
                            "topic_id": topic_id,
                            "mini_msg_id": mini_msg_id,
                            "first_msg_id": first_lesson_msg_id,
                            "first_tag": primeira_tag,
                            "last_tag": ultima_tag,
                            "file_count": len(arquivos),
                            "itens": itens_tabela,
                            "sender_client": w_head_client,
                            "sender_ent": w_head_ent,
                            "is_single_part": len(mini_html_partes) == 1,
                        }
                    )
                    if use_progress_db and db:
                        db.salvar_mini_tabela(
                            target_id=target_id,
                            module_key=mini_key,
                            title=titulo_completo_tabela,
                            topic_id=topic_id,
                            mini_msg_id=mini_msg_id,
                            first_msg_id=first_lesson_msg_id,
                            first_tag=primeira_tag,
                            last_tag=ultima_tag,
                            file_count=len(arquivos),
                        )

                if (
                    preset.get("usar_figurinha_invisivel")
                    and preset.get("figurinha_posicao") in ("depois", "ambos")
                ):
                    await enviar_figurinha_invisivel(
                        w_head_client, user_client, w_head_ent, topic_id, preset, cancel_event
                    )
                    await dormir_cancelavel(1.0, cancel_event)

        if enable_tables and registros_mini_tabelas and not cancel_event.is_set():
            _, w_gen_client, w_gen_ent = workers[0]
            await _publicar_e_vincular_tabela_geral(
                user_client, w_gen_client, w_gen_ent, entity, target_id, eh_forum,
                raiz.name or "Acervo", registros_mini_tabelas, pin_general_table, cancel_event,
            )

        done_n = state.upload_status["done"]
        skip_n = state.upload_status["skipped"]
        fail_n = state.upload_status["failed"]
        state.log(f"Finalizado! Enviados: {done_n} | Pulados: {skip_n} | Falhas: {fail_n}", "ok")
    except asyncio.CancelledError:
        state.log("Upload cancelado com segurança. Pronto para novas configurações.", "warn")
    except Exception as e:
        logging.exception(f"Erro geral na tarefa de upload: {e}")
        state.log(f"Erro na operação de upload: {e}", "error")
    finally:
        for pool in fast_pools.values():
            await pool.disconnect_all()
        for _, b_client in bots_conectados:
            try:
                await b_client.disconnect()
            except Exception:
                pass
        if db:
            db.close()
        limpar_temporarios()

        if state.active_run_id == run_id:
            if cancel_event.is_set():
                state.upload_status = criar_status_limpo("cancelado")
            else:
                state.upload_status["running"] = False
                state.upload_status["phase"] = "concluído"
            state.upload_task = None
            state.emit("status", state.upload_status, force=True)


async def _upload_unico_arquivo(
    worker_name: str,
    client: TelegramClient,
    entity,
    arquivo: Path,
    caption_html: str,
    thumb_path: Optional[Path],
    attributes,
    supports_streaming: bool,
    force_document: bool,
    topic_id: Optional[int],
    fast_pools: Dict[int, FastSenderPool],
    parallel_conns: int,
    cancel_event: asyncio.Event,
) -> int:
    tamanho = arquivo.stat().st_size
    loop = asyncio.get_running_loop()
    t0 = loop.time()
    last_emit = 0.0

    texto_plano, entities = parse_telegram_rich_html(caption_html)

    def cb(enviado: int, total: int):
        nonlocal last_emit
        if cancel_event.is_set():
            return
        now = loop.time()
        if now - last_emit >= 0.40 or enviado >= total:
            last_emit = now
            dt = max(0.1, now - t0)
            state.upload_status["file_pct"] = round((enviado / max(1, total)) * 100.0, 1)
            state.upload_status["speed_mb"] = round((enviado / MIB) / dt, 2)
            state.emit("status", state.upload_status)

    tentativa = 0
    while True:
        if cancel_event.is_set():
            raise asyncio.CancelledError()
        tentativa += 1
        try:
            if not client.is_connected():
                await client.connect()

            usar_fast = tamanho > PARALLEL_MIN_BYTES and parallel_conns > 1
            pool: Optional[FastSenderPool] = None
            if usar_fast:
                cid = id(client)
                if cid not in fast_pools:
                    fast_pools[cid] = FastSenderPool(client, connection_count=parallel_conns)
                pool = fast_pools[cid]
                usar_fast = await pool.ensure_ready()

            if usar_fast and pool:
                uploaded = await pool.upload_file_parallel(
                    arquivo, cancel_event=cancel_event, progress_callback=cb
                )
            else:
                uploaded = await client.upload_file(
                    str(arquivo), part_size_kb=512, progress_callback=cb
                )

            if cancel_event.is_set():
                raise asyncio.CancelledError()

            msg = await client.send_file(
                entity,
                file=uploaded,
                caption=texto_plano,
                formatting_entities=entities or None,
                parse_mode=None,
                thumb=str(thumb_path) if thumb_path and thumb_path.exists() else None,
                attributes=attributes,
                supports_streaming=supports_streaming,
                force_document=force_document,
                reply_to=topic_id,
            )

            if worker_name == "ContaPrincipal" and state.ghost:
                await state.ghost.forcar_offline()
            return msg.id

        except FloodWaitError as e:
            state.log(f"FloodWait de {e.seconds}s. Aguardando...", "warn")
            await dormir_cancelavel(e.seconds + random.uniform(4.0, 9.0), cancel_event)
            tentativa -= 1
        except asyncio.CancelledError:
            raise
        except (ConnectionError, OSError, asyncio.TimeoutError, RPCError, RuntimeError) as e:
            if tentativa >= 5:
                raise
            backoff = min(45.0, 5.0 * tentativa)
            state.log(f"Erro temporário em {arquivo.name}: {e}. Retentando em {backoff:.0f}s...", "warn")
            await dormir_cancelavel(backoff, cancel_event)


# ======================== FILTRO .PDF/.MP4 & SCANNER REMOTO ========================

def eh_pdf_ou_mp4_path(path_str: str) -> bool:
    return Path(path_str).suffix.lower() in ALLOWED_ORGANIZE_EXTS


def eh_pdf_ou_mp4_msg(msg) -> bool:
    """Aceita exclusivamente arquivos .pdf e .mp4 (ignora imagens, stickers, zips, mkv, etc.)."""
    if not msg or not msg.media or getattr(msg, "sticker", None):
        return False
    f = getattr(msg, "file", None)
    if not f:
        return False
    nome = (getattr(f, "name", None) or "").lower()
    ext = (getattr(f, "ext", None) or "").lower()
    mime = (getattr(f, "mime_type", None) or "").lower()
    if nome.endswith(".pdf") or nome.endswith(".mp4"):
        return True
    if ext in ALLOWED_ORGANIZE_EXTS:
        return True
    if mime in ALLOWED_ORGANIZE_MIMES:
        return True
    return False


import unicodedata


def _texto_canonico(texto: str) -> str:
    """Remove acentos, converte ª/º e pontuação para comparação robusta."""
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


async def listar_topicos_forum(user_client: TelegramClient, entity) -> List[dict]:
    if not (isinstance(entity, Channel) and getattr(entity, "forum", False)):
        return []

    input_ent = await user_client.get_input_entity(entity)
    kw = {"peer": input_ent} if FORUM_USES_PEER else {"channel": input_ent}
    topicos: List[dict] = []

    try:
        res = await user_client(
            GetForumTopicsRequest(
                **kw,
                offset_date=None,
                offset_id=0,
                offset_topic=0,
                limit=100,
            )
        )
        for t in getattr(res, "topics", []):
            tid = getattr(t, "id", None)
            title = getattr(t, "title", None)
            if tid is not None and title:
                topicos.append({"id": tid, "title": title})
    except Exception as e:
        logging.warning(f"Falha ao listar tópicos do fórum: {e}")
        state.log(f"Aviso ao listar tópicos do fórum: {e}", "warn")

    topicos.sort(key=lambda x: (0 if x["id"] == 1 else 1, natural_sort_key(x["title"])))
    return topicos


async def escanear_arquivos_no_destino(
    user_client: TelegramClient,
    dest_id: int,
    raiz: Path,
    modo: str,
    max_messages: Optional[int] = None,
) -> dict:
    """
    Scanner completo do destino (funciona mesmo sem DB ativo).
    Identifica arquivos já enviados por:
      1) Nome exato do arquivo
      2) Nome canônico (sem acentos/pontuação)
      3) Tamanho exato em bytes + categoria (pega nomes truncados/alterados)
      4) Nome canônico contido na legenda da mensagem (pega uploads com ícone/#TAG/numeração)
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

    # Índices globais de reserva (usados para nomes específicos ou quando o tópico não casa)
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

    # Associa cada pasta local ao tópico correspondente no Telegram (exato ou por contenção)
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

    def _buscar_em_legendas(
        lista: List[Tuple[str, dict]], canon_stem: str
    ) -> Optional[dict]:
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
            or (
                tamanhos_remotos.get((chave_topico, tam_local, cat))
                if tam_local >= 4096
                else None
            )
            or _buscar_em_legendas(
                legendas_por_topico.get((chave_topico, cat), []), canon_stem
            )
        )

        # Fallback global seguro: se o tópico não casou ou se o arquivo tem nome/tamanho específico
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
# ======================== MOTOR DE ORGANIZAÇÃO EM NOVO CANAL ========================

def _chave_ordem_item_organizacao(item: dict):
    """Ordena pela hierarquia completa de subpastas (rel_path) em ordem natural crescente."""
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
    Lê subpastas/módulos de um canal/grupo ou de um tópico específico de Fórum.
    Ordena módulos e arquivos em ordem natural pela hierarquia de pastas (rel_path),
    garantindo a sequência correta mesmo para subpastas enviadas fora de ordem cronológica.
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

    # ---- MODO 1: TÓPICO ESPECÍFICO DE UM GRUPO FÓRUM ----
    if topic_id is not None and eh_forum:
        topicos = await listar_topicos_forum(user_client, source_ent)
        mapa_topicos = {t["id"]: t["title"] for t in topicos}
        titulo_topico = mapa_topicos.get(topic_id, f"Tópico {topic_id}")

        if topic_id == 1:
            iterador = user_client.iter_messages(source_ent, reverse=True)
        else:
            iterador = user_client.iter_messages(source_ent, reply_to=topic_id, reverse=True)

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

            if m_key not in modulos_mapa:
                modulos_mapa[m_key] = {"key": m_key, "title": m_title, "items": []}
            modulos_mapa[m_key]["items"].append(
                {
                    "msg_id": msg.id,
                    "name": nome_arq,
                    "rel_path": rel_path_real,
                    "tag": tag_salva,
                }
            )

    # ---- MODO 2: GRUPO / CANAL INTEIRO (VIA DB COM FILTRO .PDF/.MP4) ----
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

            if m_key not in modulos_mapa:
                modulos_mapa[m_key] = {"key": m_key, "title": m_title, "items": []}
            modulos_mapa[m_key]["items"].append(
                {
                    "msg_id": row["msg_id"],
                    "name": rel_p.stem,
                    "rel_path": row["rel_path"],
                    "tag": row["lesson_tag"],
                }
            )

    # ---- MODO 3: GRUPO / CANAL INTEIRO (FALLBACK DIRETO DO TELEGRAM) ----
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

            if m_key not in modulos_mapa:
                modulos_mapa[m_key] = {"key": m_key, "title": m_title, "items": []}
            modulos_mapa[m_key]["items"].append(
                {
                    "msg_id": msg.id,
                    "name": nome_arq,
                    "rel_path": nome_arq,
                    "tag": "",
                }
            )

    if state.ghost:
        await state.ghost.forcar_offline()

    # Ordena módulos e arquivos em ordem natural (independente da ordem cronológica de upload)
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


async def executar_tarefa_organizar(params: dict, run_id: int):
    """
    Cria o novo canal (<nome> organizado), mantém exclusivamente .pdf e .mp4,
    organiza em ritmo suave (pausa leve entre envios + pausa de lote a cada 100 mensagens
    e throttling de WebSocket para não sobrecarregar o site), envia Capa Inicial/Final
    e, ao concluir, fixa e notifica a mensagem da capa inicial.
    """
    cancel_event = state.cancel_event
    state.cfg = carregar_config()

    try:
        user_client = await state.garantir_user_client()
        limits = await state.atualizar_diagnostico_conta()
        assert limits is not None

        source_id = int(params["source_id"])
        scope_mode = params.get("scope_mode", "all")
        topic_id_alvo = (
            int(params["topic_id"])
            if (scope_mode == "topic" and params.get("topic_id"))
            else None
        )

        source_ent, modulos, ignorados_filtro = await coletar_modulos_origem(
            user_client, source_id, topic_id=topic_id_alvo, only_pdf_mp4=True
        )
        if ignorados_filtro > 0:
            state.log(
                f"Filtro .pdf/.mp4 ativo: {ignorados_filtro} arquivo(s) de outros formatos foram ignorados.",
                "info",
            )
        if not modulos:
            state.log("Nenhum arquivo .pdf ou .mp4 encontrado no escopo selecionado.", "warn")
            return

        if params.get("order_mode") == "custom" and params.get("ordered_module_keys"):
            mapa = {m["key"]: m for m in modulos}
            ordenados = [mapa[k] for k in params["ordered_module_keys"] if k in mapa]
            restantes = [m for m in modulos if m["key"] not in set(params["ordered_module_keys"])]
            modulos = ordenados + restantes

        total_itens = sum(len(m["items"]) for m in modulos)
        source_title = getattr(source_ent, "title", "Acervo")
        novo_nome = (params.get("new_channel_name") or "").strip() or f"{source_title} organizado"

        state.upload_status = {
            "running": True,
            "current_file": f"Criando canal: {novo_nome}",
            "phase": "organizando",
            "file_pct": 0.0,
            "speed_mb": 0.0,
            "done": 0,
            "skipped": 0,
            "failed": 0,
            "total": total_itens,
        }
        state.emit("status", state.upload_status, force=True)

        # 1) Cria o novo canal organizado
        res_ch = await user_client(
            CreateChannelRequest(
                title=novo_nome,
                about=f"Canal organizado a partir de {source_title}",
                broadcast=True,
                megagroup=False,
            )
        )
        dest_ent = res_ch.chats[0]
        state.log(f"Novo canal criado: {novo_nome}", "ok")
        state.emit("dialogs_refresh", {})
        await dormir_cancelavel(1.5, cancel_event)

        # Ritmo gentil para não travar o site/navegador + pausa de lote a cada 100 mensagens
        organize_profile = {
            "delay_min": 0.45,
            "delay_max": 0.75,
            "batch_size": 100,
            "batch_pause": (20, 35),
        }
        antiban = AntiBanManager(organize_profile, state.log, cancel_event)

        root_pref = re.sub(
            r"[^A-Za-z0-9_]", "", (params.get("root_tag_prefix") or "MOD").upper()
        ) or "MOD"
        tag_style = state.cfg.get("tag_style", "letras000")
        tag_prefix = state.cfg.get("tag_prefix", "AA")
        max_caption = 2048 if limits.is_premium else 1024

        preset_id = state.cfg.get("active_preset_id")
        preset = next(
            (p for p in state.cfg.get("presets", []) if p["id"] == preset_id),
            DEFAULT_PRESETS[0],
        )

        global_idx = 0
        for m_idx, mod in enumerate(modulos, start=1):
            mod["root_tag"] = f"#{root_pref}{m_idx:02d}"
            for a_idx, it in enumerate(mod["items"], start=1):
                if not it.get("tag"):
                    it["tag"] = gerar_tag_aula(tag_style, tag_prefix, global_idx, m_idx, a_idx)
                global_idx += 1

        # 2) CAPA INICIAL (1ª MENSAGEM) + # PRINCIPAIS + TEXTO OPCIONAL
        cover_cfg = params.get("cover") or {}
        linhas_principais = "\n".join(
            f"{html_lib.escape(m['root_tag'])} — {html_lib.escape(m['title'])}"
            for m in modulos
        )
        bloco_hashes_capa = aplicar_formato_bloco(
            linhas_principais, cover_cfg.get("main_hash_format", "blockquote")
        )

        html_capa = bloco_hashes_capa
        if cover_cfg.get("use_text") and (cover_cfg.get("text") or "").strip():
            texto_extra = aplicar_formato_bloco(
                cover_cfg["text"].strip(), cover_cfg.get("text_block_format", "none")
            )
            html_capa = f"{bloco_hashes_capa}\n\n{texto_extra}"

        capa_msg_id = await enviar_capa_midia_com_texto(
            client=user_client,
            entity=dest_ent,
            media_type=cover_cfg.get("type", "none"),
            media_path_str=cover_cfg.get("path", ""),
            html_texto=html_capa,
            max_caption_chars=max_caption,
            cancel_event=cancel_event,
        )
        if capa_msg_id:
            state.log(f"Capa inicial e # principais publicadas ({len(modulos)} módulos).", "ok")
            await antiban.aguardar_entre_envios()

        subpanel_cfg = params.get("subpanel") or {}
        subpanel_tpl = subpanel_cfg.get("template") or "➥ **{subpasta}** ({tag_principal})\n{lista_aulas}"
        subpanel_fmt = subpanel_cfg.get("block_format", "none")

        lesson_tag_cfg = params.get("lesson_tag") or {}
        lesson_tag_tpl = lesson_tag_cfg.get("template") or "{tag_aula} — {nome}"
        lesson_tag_fmt = lesson_tag_cfg.get("block_format", "none")

        # 3) CADA SUBPASTA NA ORDEM ESCOLHIDA
        for m_idx, mod in enumerate(modulos, start=1):
            if cancel_event.is_set():
                raise asyncio.CancelledError()

            if preset.get("usar_figurinha_invisivel") and preset.get("figurinha_posicao") in ("antes", "ambos"):
                await enviar_figurinha_invisivel(
                    user_client, user_client, dest_ent, None, preset, cancel_event
                )
                await antiban.aguardar_entre_envios()

            lista_aulas_txt = "\n".join(
                f"{it['tag']} - {it['name']}" for it in mod["items"]
            )
            sub_render = renderizar_template(
                subpanel_tpl,
                {
                    "subpasta": mod["title"],
                    "pasta": mod["title"],
                    "tag_principal": mod["root_tag"],
                    "lista_aulas": lista_aulas_txt,
                    "indice": m_idx,
                    "total_pastas": len(modulos),
                    "total_arquivos": len(mod["items"]),
                },
            )
            # Divide antes de envolver com block_format para não quebrar tags abertas
            for parte_bruta in _dividir_texto_por_linhas(sub_render, 3400):
                parte_html = aplicar_formato_bloco(parte_bruta, subpanel_fmt)
                mid = await enviar_html_seguro(
                    user_client, dest_ent, parte_html, None, cancel_event, delay_apos=0.0
                )
                if mid:
                    if capa_msg_id is None:
                        capa_msg_id = mid
                    await antiban.aguardar_entre_envios()
            state.log(f"Sumário publicado: {mod['root_tag']} — {mod['title']}", "ok")

            for a_idx, it in enumerate(mod["items"], start=1):
                if cancel_event.is_set():
                    raise asyncio.CancelledError()

                processados = (
                    state.upload_status["done"]
                    + state.upload_status["skipped"]
                    + state.upload_status["failed"]
                )
                state.upload_status["current_file"] = f"{it['tag']} • {it['name']}"
                state.upload_status["phase"] = f"organizando ({m_idx}/{len(modulos)})"
                state.upload_status["file_pct"] = round(
                    (processados / max(1, total_itens)) * 100.0, 1
                )
                state.emit("status", state.upload_status)

                try:
                    orig_msg = await user_client.get_messages(source_ent, ids=it["msg_id"])
                    if not orig_msg or not eh_pdf_ou_mp4_msg(orig_msg):
                        state.log(f"Ignorado (não é .pdf/.mp4): {it['name']}", "info")
                        state.upload_status["skipped"] += 1
                        state.emit("status", state.upload_status)
                        continue

                    tag_render = renderizar_template(
                        lesson_tag_tpl,
                        {
                            "tag_aula": it["tag"],
                            "tag": it["tag"],
                            "tag_principal": mod["root_tag"],
                            "subpasta": mod["title"],
                            "nome": it["name"],
                            "indice": a_idx,
                            "total": len(mod["items"]),
                        },
                    )
                    if tag_render.strip():
                        tag_html = aplicar_formato_bloco(tag_render, lesson_tag_fmt)
                        tid = await enviar_html_seguro(
                            user_client, dest_ent, tag_html, None, cancel_event, delay_apos=0.0
                        )
                        if tid:
                            await antiban.aguardar_entre_envios()

                    for tent in range(1, 5):
                        try:
                            await user_client.send_file(
                                dest_ent,
                                file=orig_msg.media,
                                caption=orig_msg.message or None,
                                formatting_entities=orig_msg.entities or None,
                                parse_mode=None,
                            )
                            break
                        except FloodWaitError as e:
                            state.log(f"FloodWait ({e.seconds}s) na organização...", "warn")
                            await dormir_cancelavel(e.seconds + 5, cancel_event)
                        except Exception as e:
                            if tent >= 4:
                                raise
                            await dormir_cancelavel(3 * tent, cancel_event)

                    if state.ghost:
                        await state.ghost.forcar_offline()

                    state.upload_status["done"] += 1
                    processados = (
                        state.upload_status["done"]
                        + state.upload_status["skipped"]
                        + state.upload_status["failed"]
                    )
                    state.upload_status["file_pct"] = round(
                        (processados / max(1, total_itens)) * 100.0, 1
                    )
                    state.log(f"Organizado: {it['tag']} {it['name']}", "ok")
                    state.emit("status", state.upload_status)
                    await antiban.aguardar_entre_envios()

                except asyncio.CancelledError:
                    raise
                except Exception as e:
                    logging.error(f"Erro ao organizar item {it['msg_id']}: {e}")
                    state.log(f"Falha ao copiar '{it['name']}': {e}", "error")
                    state.upload_status["failed"] += 1
                    state.emit("status", state.upload_status)

            if preset.get("usar_figurinha_invisivel") and preset.get("figurinha_posicao") in ("depois", "ambos"):
                await enviar_figurinha_invisivel(
                    user_client, user_client, dest_ent, None, preset, cancel_event
                )
                await antiban.aguardar_entre_envios()

        # 4) CAPA FINAL OPCIONAL
        end_cfg = params.get("end_cover") or {}
        if end_cfg.get("enabled") and not cancel_event.is_set():
            html_final = ""
            if end_cfg.get("use_text") and (end_cfg.get("text") or "").strip():
                html_final = aplicar_formato_bloco(
                    end_cfg["text"].strip(), end_cfg.get("text_block_format", "none")
                )
            await enviar_capa_midia_com_texto(
                client=user_client,
                entity=dest_ent,
                media_type=end_cfg.get("type", "none"),
                media_path_str=end_cfg.get("path", ""),
                html_texto=html_final,
                max_caption_chars=max_caption,
                cancel_event=cancel_event,
            )
            state.log("Capa final publicada no canal organizado.", "ok")
            await antiban.aguardar_entre_envios()

        # 5) FIXA E NOTIFICA A MENSAGEM DA CAPA INICIAL PARA IR AO INÍCIO DO CANAL
        if capa_msg_id and not cancel_event.is_set():
            for tent in range(1, 4):
                try:
                    await user_client.pin_message(dest_ent, capa_msg_id, notify=True)
                    state.log(
                        "Capa inicial fixada com notificação no final do canal (atalho para o início).",
                        "ok",
                    )
                    break
                except FloodWaitError as e:
                    state.log(f"FloodWait ({e.seconds}s) ao fixar a capa inicial...", "warn")
                    await dormir_cancelavel(e.seconds + 4, cancel_event)
                except Exception as e:
                    if tent >= 3:
                        state.log(f"Aviso: não foi possível fixar a capa inicial ({e}).", "warn")
                        break
                    await dormir_cancelavel(2 * tent, cancel_event)

        done_n = state.upload_status["done"]
        skip_n = state.upload_status["skipped"]
        fail_n = state.upload_status["failed"]
        state.log(
            f"Organização concluída em '{novo_nome}'! Copiados: {done_n} | Ignorados: {skip_n} | Falhas: {fail_n}",
            "ok",
        )
    except asyncio.CancelledError:
        state.log("Organização cancelada com segurança.", "warn")
    except Exception as e:
        logging.exception(f"Erro na organização: {e}")
        state.log(f"Erro ao organizar canal: {e}", "error")
    finally:
        if state.active_run_id == run_id:
            if cancel_event.is_set():
                state.upload_status = criar_status_limpo("cancelado")
            else:
                state.upload_status["running"] = False
                state.upload_status["phase"] = "concluído"
            state.upload_task = None
            state.emit("status", state.upload_status, force=True)


# ======================== ROTAS HTTP E WEBSOCKET ========================

async def handle_index(request: web.Request):
    return web.FileResponse(STATIC_DIR / "index.html", headers={"Cache-Control": "no-store"})


async def handle_css(request: web.Request):
    return web.FileResponse(STATIC_DIR / "style.css", headers={"Cache-Control": "no-store"})


async def handle_auth_status(request: web.Request):
    authorized = False
    if state.user_client:
        try:
            authorized = await state.user_client.is_user_authorized()
            if authorized and not state.account_limits:
                await state.atualizar_diagnostico_conta()
        except Exception:
            authorized = False

    acc = None
    if state.account_limits:
        acc = {
            "nome": state.account_limits.nome,
            "username": state.account_limits.username,
            "is_premium": state.account_limits.is_premium,
            "max_gb": "4 GB" if state.account_limits.is_premium else "2 GB",
        }

    return web.json_response(
        {
            "api_id": state.cfg.get("api_id") or "",
            "api_hash_set": bool(state.cfg.get("api_hash")),
            "session_name": state.cfg.get("session_name", "conta_principal"),
            "ghost_mode": state.cfg.get("ghost_mode", True),
            "use_progress_db": state.cfg.get("use_progress_db", True),
            "enable_tables": state.cfg.get("enable_tables", True),
            "tag_style": state.cfg.get("tag_style", "letras000"),
            "tag_prefix": state.cfg.get("tag_prefix", "AA"),
            "pin_general_table": state.cfg.get("pin_general_table", True),
            "tag_blockquote": state.cfg.get("tag_blockquote", True),
            "authorized": authorized,
            "unlocked": state.verificar_token(request),
            "account": acc,
            "encoder": state.encoder,
        }
    )


async def handle_send_code(request: web.Request):
    body = await request.json()
    try:
        api_id = int(body["api_id"])
        api_hash = body["api_hash"].strip()
        phone = body["phone"].strip()
        session_name = (body.get("session_name") or "conta_principal").strip()
    except Exception:
        return web.json_response({"error": "Preencha API ID, API Hash e Telefone."}, status=400)

    if state.user_client:
        try:
            await state.user_client.disconnect()
        except Exception:
            pass
        state.user_client = None

    state.cfg["api_id"] = api_id
    state.cfg["api_hash"] = api_hash
    state.cfg["session_name"] = session_name
    salvar_config(state.cfg)

    try:
        client = await state.garantir_user_client()
        if await client.is_user_authorized():
            await state.atualizar_diagnostico_conta()
            return web.json_response({"already_authorized": True})

        sent = await client.send_code_request(phone)
        state.pending_phone = phone
        state.pending_code_hash = sent.phone_code_hash
        return web.json_response({"code_sent": True})
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


async def handle_verify_code(request: web.Request):
    body = await request.json()
    code = str(body.get("code", "")).strip()
    if not state.user_client or not state.pending_phone:
        return web.json_response({"error": "Solicite o código primeiro."}, status=400)
    try:
        await state.user_client.sign_in(
            phone=state.pending_phone,
            code=code,
            phone_code_hash=state.pending_code_hash,
        )
        await state.atualizar_diagnostico_conta()
        return web.json_response({"authorized": True})
    except SessionPasswordNeededError:
        return web.json_response({"need_password": True})
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


async def handle_verify_password(request: web.Request):
    body = await request.json()
    pwd = body.get("password", "")
    if not state.user_client:
        return web.json_response({"error": "Sessão inativa."}, status=400)
    try:
        await state.user_client.sign_in(password=pwd)
        await state.atualizar_diagnostico_conta()
        return web.json_response({"authorized": True})
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


async def handle_unlock(request: web.Request):
    body = await request.json()
    symbol = (body.get("symbol") or "").strip().lower()
    valid_symbols = {"x", "✕", "×", "✖"}

    if symbol not in valid_symbols:
        return web.json_response(
            {"error": "Critério inválido: confirme o símbolo ✕ para entrar."}, status=403
        )

    if not state.user_client or not await state.user_client.is_user_authorized():
        return web.json_response(
            {"error": "Pré-requisito pendente: registre e autentique sua conta Telegram primeiro."},
            status=403,
        )

    if not state.account_limits:
        await state.atualizar_diagnostico_conta()

    token = secrets.token_hex(24)
    state.auth_tokens.add(token)
    return web.json_response({"unlocked": True, "token": token})


async def handle_logout(request: web.Request):
    token = request.headers.get("X-Auth-Token")
    if token:
        state.auth_tokens.discard(token)
    return web.json_response({"ok": True})


def exigir_auth(handler):
    async def wrapper(request: web.Request):
        if not state.verificar_token(request):
            return web.json_response({"error": "Acesso bloqueado. Autentique pelo portal ✕."}, status=401)
        return await handler(request)
    return wrapper


@exigir_auth
async def handle_toggle_ghost(request: web.Request):
    body = await request.json()
    enabled = bool(body.get("ghost_mode", True))
    state.cfg["ghost_mode"] = enabled
    salvar_config(state.cfg)
    if state.ghost:
        state.ghost.enabled = enabled
        if enabled:
            state.ghost.iniciar()
        else:
            await state.ghost.parar()
    return web.json_response({"ghost_mode": enabled})


@exigir_auth
async def handle_progress_stats(request: web.Request):
    db = ProgressDB(DB_FILE)
    try:
        stats = db.contar_registros()
    finally:
        db.close()
    return web.json_response(
        {
            "uploads": stats["uploads"],
            "topics": stats["topics"],
            "use_progress_db": state.cfg.get("use_progress_db", True),
        }
    )


@exigir_auth
async def handle_progress_clear(request: web.Request):
    if state.upload_task and not state.upload_task.done():
        return web.json_response(
            {"error": "Pare a operação em andamento antes de limpar o banco de dados."}, status=400
        )
    db = ProgressDB(DB_FILE)
    try:
        db.limpar_tudo()
    finally:
        db.close()
    state.log("Histórico do banco de dados (progresso.db) limpo com sucesso.", "warn")
    return web.json_response({"cleared": True, "uploads": 0, "topics": 0})


@exigir_auth
async def handle_get_bots(request: web.Request):
    return web.json_response({"bots": state.cfg.get("bots", [])})


@exigir_auth
async def handle_add_bot(request: web.Request):
    body = await request.json()
    nome = (body.get("nome") or "").strip()
    token = (body.get("token") or "").strip()
    username = (body.get("username") or "").strip()
    if not nome or not token:
        return web.json_response({"error": "Nome e Token são obrigatórios."}, status=400)
    state.cfg.setdefault("bots", []).append(
        {"nome": nome, "token": token, "username": username, "ativo": True}
    )
    salvar_config(state.cfg)
    return web.json_response({"bots": state.cfg["bots"]})


@exigir_auth
async def handle_edit_bot(request: web.Request):
    idx = int(request.match_info["idx"])
    bots = state.cfg.setdefault("bots", [])
    if not (0 <= idx < len(bots)):
        return web.json_response({"error": "Bot não encontrado."}, status=404)
    body = await request.json()
    for campo in ("nome", "token", "username", "ativo"):
        if campo in body:
            bots[idx][campo] = body[campo]
    salvar_config(state.cfg)
    return web.json_response({"bots": bots})


@exigir_auth
async def handle_delete_bot(request: web.Request):
    idx = int(request.match_info["idx"])
    bots = state.cfg.setdefault("bots", [])
    if 0 <= idx < len(bots):
        bots.pop(idx)
        salvar_config(state.cfg)
    return web.json_response({"bots": bots})


@exigir_auth
async def handle_get_presets(request: web.Request):
    return web.json_response(
        {
            "presets": state.cfg.get("presets", []),
            "active_preset_id": state.cfg.get("active_preset_id"),
        }
    )


@exigir_auth
async def handle_save_preset(request: web.Request):
    body = await request.json()
    presets = state.cfg.setdefault("presets", [])
    pid = (body.get("id") or "").strip()

    novo = {
        "id": pid or f"padrao_{secrets.token_hex(4)}",
        "nome": (body.get("nome") or "Novo Padrão").strip(),
        "enviar_nome_subpasta_antes": bool(body.get("enviar_nome_subpasta_antes", True)),
        "pasta_icon": body.get("pasta_icon", "📂"),
        "pasta_template": body.get("pasta_template", "{icon} **{pasta}**"),
        "pasta_block_format": body.get("pasta_block_format", "none"),
        "usar_figurinha_invisivel": bool(body.get("usar_figurinha_invisivel", True)),
        "figurinha_posicao": body.get("figurinha_posicao", "antes"),
        "sticker_modo": body.get("sticker_modo", "auto"),
        "sticker_altura": max(32, min(512, int(body.get("sticker_altura", 120)))),
        "sticker_ref": (body.get("sticker_ref") or "").strip(),
        "video_icon": body.get("video_icon", "🎬"),
        "video_template": body.get("video_template", "{icon} **{nome}**"),
        "video_block_format": body.get("video_block_format", "none"),
        "pdf_icon": body.get("pdf_icon", "📄"),
        "pdf_template": body.get("pdf_template", "{icon} **{nome}**"),
        "pdf_block_format": body.get("pdf_block_format", "none"),
        "outros_icon": body.get("outros_icon", "📎"),
        "outros_template": body.get("outros_template", "{icon} **{nome}**"),
        "outros_block_format": body.get("outros_block_format", "none"),
    }

    idx = next((i for i, p in enumerate(presets) if p["id"] == novo["id"]), -1)
    if idx >= 0:
        presets[idx] = novo
    else:
        presets.append(novo)

    state.cfg["active_preset_id"] = novo["id"]
    salvar_config(state.cfg)
    return web.json_response({"presets": presets, "active_preset_id": novo["id"]})


@exigir_auth
async def handle_delete_preset(request: web.Request):
    pid = request.match_info["pid"]
    presets = state.cfg.setdefault("presets", [])
    if len(presets) <= 1:
        return web.json_response({"error": "Mantenha ao menos um padrão salvo."}, status=400)
    state.cfg["presets"] = [p for p in presets if p["id"] != pid]
    if state.cfg.get("active_preset_id") == pid:
        state.cfg["active_preset_id"] = state.cfg["presets"][0]["id"]
    salvar_config(state.cfg)
    return web.json_response(
        {"presets": state.cfg["presets"], "active_preset_id": state.cfg["active_preset_id"]}
    )


@exigir_auth
async def handle_select_preset(request: web.Request):
    body = await request.json()
    pid = body.get("id")
    if any(p["id"] == pid for p in state.cfg.get("presets", [])):
        state.cfg["active_preset_id"] = pid
        salvar_config(state.cfg)
    return web.json_response({"active_preset_id": state.cfg.get("active_preset_id")})


@exigir_auth
async def handle_dialogs(request: web.Request):
    client = await state.garantir_user_client()
    dialogs = await client.get_dialogs(limit=80)
    itens = []
    for d in dialogs:
        if d.is_channel or d.is_group:
            ent = d.entity
            if isinstance(ent, Channel):
                tipo = "Fórum" if getattr(ent, "forum", False) else ("Canal" if ent.broadcast else "Supergrupo")
            else:
                tipo = "Grupo Básico"
            itens.append({"id": d.id, "name": d.name, "type": tipo})
    if state.ghost:
        await state.ghost.forcar_offline()
    return web.json_response({"dialogs": itens})


@exigir_auth
async def handle_scan(request: web.Request):
    body = await request.json()
    raiz = Path((body.get("root_path") or "").strip('"')).resolve()
    modo = body.get("org_mode", "subpastas")
    if not raiz.exists() or not raiz.is_dir():
        return web.json_response({"error": "Pasta raiz não encontrada."}, status=400)

    plano = escanear_por_topicos(raiz, modo)
    resumo = []
    total_arquivos = 0
    total_bytes = 0
    total_mini_tabelas = 0
    for topico, secoes in plano:
        total_mini_tabelas += len(secoes)
        arqs_topico = [a for _, arqs in secoes for a in arqs]
        tam_t = sum(a.stat().st_size for a in arqs_topico)
        total_arquivos += len(arqs_topico)
        total_bytes += tam_t
        resumo.append(
            {
                "pasta": topico or (raiz.name or "Geral"),
                "secoes": len(secoes),
                "qtd": len(arqs_topico),
                "tamanho": formatar_tamanho(tam_t),
                "amostra": [a.name for a in arqs_topico[:4]],
            }
        )
    return web.json_response(
        {
            "total_grupos": len(plano),
            "total_mini_tabelas": total_mini_tabelas,
            "total_arquivos": total_arquivos,
            "tamanho_total": formatar_tamanho(total_bytes),
            "grupos": resumo[:60],
        }
    )


@exigir_auth
async def handle_upload_check_remote(request: web.Request):
    body = await request.json()
    raiz = Path((body.get("root_path") or "").strip('"')).resolve()
    modo = body.get("org_mode", "subpastas")
    dest_id_raw = body.get("dest_id")

    if not raiz.exists() or not raiz.is_dir():
        return web.json_response({"error": "Pasta raiz não encontrada."}, status=400)
    if not dest_id_raw:
        return web.json_response({"error": "Selecione um canal/grupo de destino."}, status=400)

    try:
        client = await state.garantir_user_client()
        state.log("Iniciando scanner do destino no Telegram...", "info")
        resultado = await escanear_arquivos_no_destino(
            client, int(dest_id_raw), raiz, modo
        )
        dest_nome = resultado["dest_name"]
        state.log(
            f"Scanner concluído ({resultado['scanned_messages']} msgs): "
            f"{resultado['existing_count']} de {resultado['total_local']} arquivo(s) já estão em '{dest_nome}' "
            f"({resultado['new_count']} novos). Clique em Iniciar Upload para começar.",
            "ok",
        )
        return web.json_response(resultado)
    except Exception as e:
        state.log(f"Erro no scanner do destino: {e}", "error")
        return web.json_response({"error": str(e)}, status=400)


@exigir_auth
async def handle_upload_start(request: web.Request):
    if state.upload_task and not state.upload_task.done():
        return web.json_response(
            {"error": "Ainda existe uma operação ativa. Aguarde ou clique em Parar."},
            status=400,
        )

    params = dict(await request.json())
    raiz = Path((params.get("root_path") or "").strip('"')).resolve()
    if not raiz.exists() or not raiz.is_dir():
        return web.json_response({"error": "Pasta raiz inválida."}, status=400)

    state.cancel_event = asyncio.Event()
    state.active_run_id += 1
    run_id = state.active_run_id
    state.upload_task = asyncio.create_task(executar_tarefa_upload(params, run_id))
    return web.json_response({"started": True, "run_id": run_id})
    if dest_mode == "existing" and not ja_confirmado and params.get("dest_id"):
        try:
            client = await state.garantir_user_client()
            state.log("Iniciando pré-scanner do destino no Telegram...", "info")
            scan = await escanear_arquivos_no_destino(
                client, int(params["dest_id"]), raiz, params.get("org_mode", "subpastas")
            )
            dest_nome = scan["dest_name"]
            if scan["existing_count"] > 0:
                state.log(
                    f"Pré-scanner concluído ({scan['scanned_messages']} msgs): "
                    f"{scan['existing_count']} de {scan['total_local']} arquivo(s) já estão em '{dest_nome}'. "
                    "Aguardando sua escolha (aproveitar ou reupar).",
                    "warn",
                )
                return web.json_response(
                    {
                        "started": False,
                        "needs_confirmation": True,
                        "message": (
                            f"Foram encontrados {scan['existing_count']} arquivo(s) já upados "
                            f"em '{dest_nome}'. Deseja aproveitar o que já foi upado ou reupar tudo?"
                        ),
                        "scan": scan,
                    }
                )
            state.log(
                f"Pré-scanner concluído ({scan['scanned_messages']} msgs): "
                f"nenhum arquivo duplicado em '{dest_nome}'. Iniciando upload...",
                "ok",
            )
        except Exception as e:
            state.log(f"Erro no pré-scanner do destino: {e}", "error")
            return web.json_response({"error": f"Erro no pré-scanner do destino: {e}"}, status=400)

    state.cancel_event = asyncio.Event()
    state.active_run_id += 1
    run_id = state.active_run_id
    state.upload_task = asyncio.create_task(executar_tarefa_upload(params, run_id))
    return web.json_response({"started": True, "run_id": run_id})

@exigir_auth
async def handle_upload_stop(request: web.Request):
    task = state.upload_task
    state.cancel_event.set()

    if task and not task.done():
        task.cancel()
        try:
            await asyncio.wait_for(asyncio.shield(task), timeout=10.0)
        except (asyncio.CancelledError, asyncio.TimeoutError, Exception):
            pass

    state.upload_task = None
    state.upload_status = criar_status_limpo("cancelado")
    state.emit("status", state.upload_status, force=True)
    return web.json_response({"stopped": True})


@exigir_auth
async def handle_organize_topics(request: web.Request):
    src_str = request.query.get("source_id", "").strip()
    if not src_str:
        return web.json_response({"error": "Selecione um canal/grupo de origem."}, status=400)
    try:
        client = await state.garantir_user_client()
        ent = await client.get_entity(int(src_str))
        eh_forum = bool(isinstance(ent, Channel) and getattr(ent, "forum", False))
        topicos = await listar_topicos_forum(client, ent) if eh_forum else []
        if state.ghost:
            await state.ghost.forcar_offline()
        return web.json_response({"is_forum": eh_forum, "topics": topicos})
    except Exception as e:
        return web.json_response({"error": str(e)}, status=400)


@exigir_auth
async def handle_organize_modules(request: web.Request):
    src_str = request.query.get("source_id", "").strip()
    topic_str = request.query.get("topic_id", "").strip()
    if not src_str:
        return web.json_response({"error": "Selecione um canal/grupo de origem."}, status=400)
    try:
        client = await state.garantir_user_client()
        topic_id = int(topic_str) if topic_str and topic_str != "all" else None
        _, modulos, ignorados = await coletar_modulos_origem(
            client, int(src_str), topic_id=topic_id, only_pdf_mp4=True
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
            {"error": "Já existe uma operação em andamento. Aguarde ou clique em Parar."},
            status=400,
        )
    params = dict(await request.json())
    if not params.get("source_id"):
        return web.json_response({"error": "Canal de origem não informado."}, status=400)

    state.cancel_event = asyncio.Event()
    state.active_run_id += 1
    run_id = state.active_run_id
    state.upload_task = asyncio.create_task(executar_tarefa_organizar(params, run_id))
    return web.json_response({"started": True, "run_id": run_id})


async def handle_ws(request: web.Request):
    ws = web.WebSocketResponse()
    await ws.prepare(request)
    if not state.verificar_token(request):
        await ws.close(code=4001, message=b"Unauthorized")
        return ws

    state.ws_clients.add(ws)
    await ws.send_str(json.dumps({"type": "status", "data": state.upload_status}))
    await ws.send_str(json.dumps({"type": "logs_init", "data": state.logs[-80:]}))

    try:
        async for msg in ws:
            if msg.type == WSMsgType.ERROR:
                break
    finally:
        state.ws_clients.discard(ws)
    return ws


async def on_startup(app: web.Application):
    await state.init_startup()


async def on_cleanup(app: web.Application):
    state.cancel_event.set()
    if state.upload_task and not state.upload_task.done():
        state.upload_task.cancel()
        try:
            await asyncio.wait_for(state.upload_task, timeout=5.0)
        except Exception:
            pass
    if state.ghost:
        await state.ghost.parar()
    if state.user_client:
        await state.user_client.disconnect()
    limpar_temporarios()


def criar_app() -> web.Application:
    app = web.Application()
    app.on_startup.append(on_startup)
    app.on_cleanup.append(on_cleanup)

    app.router.add_get("/", handle_index)
    app.router.add_get("/style.css", handle_css)
    app.router.add_get("/ws", handle_ws)

    app.router.add_get("/api/auth/status", handle_auth_status)
    app.router.add_post("/api/auth/send_code", handle_send_code)
    app.router.add_post("/api/auth/verify_code", handle_verify_code)
    app.router.add_post("/api/auth/verify_password", handle_verify_password)
    app.router.add_post("/api/auth/unlock", handle_unlock)
    app.router.add_post("/api/auth/logout", handle_logout)

    app.router.add_post("/api/account/ghost", handle_toggle_ghost)
    app.router.add_get("/api/progress/stats", handle_progress_stats)
    app.router.add_post("/api/progress/clear", handle_progress_clear)

    app.router.add_get("/api/bots", handle_get_bots)
    app.router.add_post("/api/bots", handle_add_bot)
    app.router.add_put("/api/bots/{idx}", handle_edit_bot)
    app.router.add_delete("/api/bots/{idx}", handle_delete_bot)

    app.router.add_get("/api/presets", handle_get_presets)
    app.router.add_post("/api/presets", handle_save_preset)
    app.router.add_delete("/api/presets/{pid}", handle_delete_preset)
    app.router.add_post("/api/presets/select", handle_select_preset)

    app.router.add_get("/api/dialogs", handle_dialogs)
    app.router.add_post("/api/scan", handle_scan)
    app.router.add_post("/api/upload/check_remote", handle_upload_check_remote)
    app.router.add_post("/api/upload/start", handle_upload_start)
    app.router.add_post("/api/upload/stop", handle_upload_stop)

    app.router.add_get("/api/organize/topics", handle_organize_topics)
    app.router.add_get("/api/organize/modules", handle_organize_modules)
    app.router.add_post("/api/organize/start", handle_organize_start)
    return app


if __name__ == "__main__":
    HOST, PORT = "127.0.0.1", 8080
    url = f"http://{HOST}:{PORT}"
    print(f"\n  [✕] Telegram Uploader Pro — Servidor Local ativo em: {url}\n")
    try:
        webbrowser.open(url)
    except Exception:
        pass
    web.run_app(criar_app(), host=HOST, port=PORT)