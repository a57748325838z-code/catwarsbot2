import asyncio
import heapq
import itertools
import html
import hashlib
import hmac
import json
import logging
import math
import os
import random
import sqlite3
import time
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from typing import Any, Callable, Dict, List, Optional, Tuple
from urllib.parse import parse_qsl

from aiohttp import web

from aiogram import Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ParseMode
from aiogram.exceptions import TelegramBadRequest
from aiogram.filters import Command, CommandObject
from aiogram.types import (
    CallbackQuery,
    ForceReply,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InlineQuery,
    InlineQueryResultArticle,
    InputTextMessageContent,
    LinkPreviewOptions,
    Message,
    WebAppInfo,
)

# ==============================================================================
# НАСТРОЙКИ
# ==============================================================================

BOT_TOKEN = os.getenv("BOT_TOKEN", "").strip()
DB_PATH = os.getenv("DB_PATH", "catwars.db")
MINI_APP_URL = os.getenv("MINI_APP_URL", "https://catwarsbot2.onrender.com").strip()
CHAT_URL = ""  # ссылка на игровой чат (необязательно), напр. https://t.me/xxx
DEV_URL = ""   # ссылка на чат разработки (необязательно)
SIEGE_LOBBY_SECONDS = 600   # сбор бойцов перед осадой
SIEGE_BATTLE_SECONDS = 600  # лимит боя (по истечении побеждают защитники)
GROUP_UPDATE_EVERY = 2      # обновлять трансляцию в группах раз в N ходов
RATING_PAGE = 10
BOT_USERNAME = ""           # заполняется при запуске
TICK_SECONDS = 5.0

# --- Подземелье ---
DUNGEON_LOBBY_SECONDS = 300   # сбор в подземелье
DUNGEON_BATTLE_SECONDS = 1200 # лимит прохождения
DUNGEON_MIN_PLAYERS = 3       # минимум бойцов для старта
DUNGEON_AGGRO = 3             # монстры идут на игрока, если он ближе этого (клеток)
DUNGEON_REWARD_COINS = 20     # 🪙 каждому участнику за победу
DUNGEON_REWARD_CLAN_COINS = 20   # 🪙 в казну клана
DUNGEON_REWARD_SCROLLS = 20      # 📜 свитков крепости клану
DUNGEON_EXIT_NEEDS_ALL_MOBS = False  # True — портал-выход работает, только когда убиты все монстры
DRAGON_RAGE_HP = 10           # при таком HP дракон впадает в ярость
DRAGON_RAGE_SECONDS = 5.0     # неуязвимость в ярости
BURN_SECONDS = 3.0            # длительность горения
BURN_DAMAGE = 5               # урон от горения (в конце)
MOB_TEAM = -2                 # «клан» всех монстров подземелья

# --- Дуэли и турниры (из архива: tournament/, arena/duel.js) ---
DUEL_SECONDS = 180                 # лимит дуэли, потом побеждает тот, у кого больше ❤️
DUEL_QUEUE_TTL = 300               # сколько ждёт соперника игрок из очереди
TOURNAMENT_REG_SECONDS = 30 * 60   # регистрация идёт за 30 минут до старта
TOURNAMENT_START_TIMES = [(12, 0), (20, 0)]   # старт турниров по МСК
TOURNAMENT_CHAT_ID = 0             # чат для объявлений авто-турнира (0 — только в ЛС бота, меню «Дуэль»)
MSK = timezone(timedelta(hours=3))
REGEN_SECONDS = 30.0               # столько секунд без боя/блока → +REGEN_HP ❤️ (на любой арене)
REGEN_HP = 5
CLASH_LOBBY_SECONDS = 300          # сбор на клеш — 5 минут
CLASH_BATTLE_SECONDS = 600
CLASH_RIBBONS = 10                 # награда клану в 🎗 лентах
CLASH_CHALLENGE_TTL = 600          # сколько вызов ждёт ответа
CLASH_MAP = (
    "🌳🕸🕸🕸🕸🕸🌳\n"
    "🌳🕸🕸🕸🕸🕸🌳\n"
    "🌳🪨🏠⛩🏠🪨🌳\n"
    "🕸🕸🕸🕸🕸🕸🕸\n"
    "🌳🌱🕸🌱🕸🌳🕸\n"
    "🌱🕸🌳🕸🕸🌱🕸\n"
    "🕸🕸🕸🕸🕸🌳🕸\n"
    "🌳🪨🏠⛩🏠🪨🌳\n"
    "🌳🕸🕸🕸🕸🕸🌳\n"
    "🌳🕸🕸🕸🕸🕸🌳"
)
DUEL_MAP = (
    "🌳🪨🪨🪨🌳\n"
    "🪨🕸😺🕸🪨\n"
    "🕸🕸🕸🕸🕸\n"
    "🌳🌳🕸🌳🌳\n"
    "🕸🕸🕸🕸🕸\n"
    "🪨🕸😺🕸🪨\n"
    "🌳🪨🪨🪨🌳"
)
TOURNAMENT_PRIZES = {1: 30, 2: 15}  # 🪙 за 1-е и 2-е место
DRAGON_AGGRO = 7                   # с какого расстояния дракон «просыпается» и идёт на героев
DUNGEON_AWAKE_SECONDS = 15.0       # сколько монстр преследует героев после пробуждения

# --- Переходы 🔄 ---
TRANSIT_HP = 30               # здоровье перехода (общее для обеих частей)
TRANSIT_MIN_DIST = 2          # минимум клеток между частями (соседние бессмысленны)
TRANSIT_MAX_DIST = 6          # части перехода должны стоять не дальше 6 клеток друг от друга

VASSAL_MIN_LEVEL = 2          # с этого уровня крепость может брать вассалов
MEMBERS_PAGE = 10
LORD_PAGE = 5
SG_PAGE = 6
# Меняйте тег, чтобы при следующем запуске база данных была очищена ОДИН раз.
DB_RESET_TAG = "reset-2026-11-22"

logging.basicConfig(level=logging.INFO, format="%(asctime)s [%(levelname)s] %(message)s")
logger = logging.getLogger("catwars")

# ==============================================================================
# ИГРОВЫЕ РЕСУРСЫ (ИЗ ОРИГИНАЛЬНОГО РЕПОЗИТОРИЯ)
# ==============================================================================

DEFAULT_MASKS = [
    "😼", "👷🏻‍♂️", "👷🏾‍♂️", "💂🏻‍♀️", "💂🏾‍♀️",
    "👨🏻‍⚕️", "👨🏼‍⚕️", "👨🏻‍🌾", "👩🏻‍🍳", "👩🏻‍🔧",
    "👨🏻‍🏭", "👩🏻‍💼", "👨🏻‍🔬", "👨🏻‍🎨", "👩🏻‍⚖️",
    # новые скины
    "👨🏻‍🔧", "💂🏻", "👷🏻", "👷🏻‍♀️",
    "🕵🏻", "👨🏻‍💼", "👨🏼‍💼", "🕵🏼", "🤵🏻‍♂️", "🤵🏼",
]

AVATARS = [("🏞", "🌄"), ("🌅", "🌇"), ("🏔", "🌋"), ("🌌", "🌠"), ("🏝", "🌊")]

LEVEL_PRICES = {
    1: 0, 2: 20, 3: 60, 4: 200, 5: 400,
    6: 700, 7: 1200, 8: 1800, 9: 2400, 10: 3200,
    11: 4000, 12: 5000, 13: 6000, 14: 7000, 15: 8000,
}

LEVEL_RESOURCES = {
    1: {"x": 5, "y": 5, "tree": 4},
    2: {"x": 5, "y": 6, "tree": 5, "house": 1},
    3: {"x": 5, "y": 6, "tree": 6, "house": 2, "throne": 1},
    4: {"x": 6, "y": 6, "tree": 7, "house": 2, "rock": 1, "throne": 1},
    5: {"x": 6, "y": 7, "tree": 7, "house": 3, "rock": 2, "throne": 1},
    6: {"x": 6, "y": 7, "tree": 8, "house": 4, "rock": 2, "grass": 2, "throne": 1},
    7: {"x": 6, "y": 8, "tree": 9, "house": 4, "rock": 2, "grass": 4, "throne": 1, "gates": 1},
    # С 8 уровня доступен моб (🤖 Робот)
    8: {"x": 7, "y": 8, "tree": 10, "house": 5, "rock": 2, "grass": 5, "throne": 1, "mob": 1, "gates": 1},
    9: {"x": 7, "y": 8, "tree": 11, "house": 6, "rock": 2, "grass": 6, "throne": 1, "mob": 1, "gates": 1, "ladder": 2},
    10: {"x": 7, "y": 8, "tree": 11, "house": 6, "rock": 3, "grass": 6, "throne": 1, "mob": 1, "gates": 2, "ladder": 2},
    11: {"x": 7, "y": 8, "tree": 12, "house": 7, "rock": 3, "grass": 7, "throne": 1, "mob": 1, "gates": 2, "ladder": 2},
    12: {"x": 7, "y": 9, "tree": 13, "house": 8, "rock": 3, "grass": 8, "throne": 1, "mob": 1, "gates": 2, "ladder": 2, "transit": 4},
    13: {"x": 8, "y": 9, "tree": 14, "house": 8, "rock": 4, "grass": 8, "throne": 1, "mob": 2, "gates": 2, "ladder": 2, "transit": 4},
    14: {"x": 8, "y": 10, "tree": 15, "house": 9, "rock": 4, "grass": 9, "throne": 1, "mob": 2, "gates": 3, "ladder": 2, "transit": 4},
    15: {"x": 8, "y": 10, "tree": 16, "house": 10, "rock": 5, "grass": 10, "throne": 1, "mob": 2, "gates": 3, "ladder": 2, "transit": 4},
}

MOB_MIN_LEVEL = 8


def max_vassals(level: int) -> int:
    return 3 + 2 * level


def loot_range(level: int) -> Tuple[int, int]:
    """(сколько можно потерять, сколько можно взять) — как в finish_game."""
    return max(5, level ** 2 * 2), max(5, (level + 1) ** 2 * 2)


ITEMS_BOOK = {
    "gift": {"emoji": "🎁", "title": "Подарок"},
    # ---- из архива (inventory/showcase.js) ----
    "bomb": {"emoji": "💣", "title": "Бомба"},
    "poop": {"emoji": "💩", "title": "Какашка"},
    "robot": {"emoji": "🤖", "title": "Робот"},
    "rock": {"emoji": "🪨", "title": "Камень"},
    "dynamite": {"emoji": "🧨", "title": "Динамит"},
    "lootbox": {"emoji": "🎁", "title": "Лутбокс"},
    "light": {"emoji": "💡", "title": "Лампочка"},
    "sands": {"emoji": "⏳", "title": "Песок"},
    "disk": {"emoji": "📀", "title": "Диск"},
    "donut": {"emoji": "🍩", "title": "Пончик"},
    "balloon": {"emoji": "🎈", "title": "Шарик"},
    "puzzle": {"emoji": "🧩", "title": "Пазл"},
    "diamond": {"emoji": "💎", "title": "Алмаз"},
    "scissors": {"emoji": "✂️", "title": "Ножницы"},
    "needle": {"emoji": "🪡", "title": "Иголка"},
    "saw": {"emoji": "🪚", "title": "Пила"},
    "bucket": {"emoji": "🪣", "title": "Ведро"},
}
ITEM_ABOUT = {
    "lootbox": "Совсем новый подарок, интересно, что в нем? (Открыть пока нельзя)",
    "gift": "Откройте — внутри 5–25 🪙.",
}
# Витрина магазина «🏪 Товары для дома и для 🤡 врагов» (цены из архива, в 🪙)
STORE_SHOWCASE = [
    ("bomb", 15), ("poop", 12), ("robot", 9), ("rock", 5), ("dynamite", 5), ("lootbox", 20),
    ("light", 5), ("sands", 7), ("disk", 100), ("donut", 150), ("balloon", 200), ("puzzle", 250),
    ("diamond", 1000), ("scissors", 990), ("needle", 990), ("saw", 990), ("bucket", 990),
]
# Мастерская. В архиве craftBook закомментирован (файла нет) — схемы ниже подобраны под предметы магазина.
CRAFT_BOOK = [
    {"name": "dynamite", "amount": 1, "ingredients": [("rock", 1), ("sands", 1)]},
    {"name": "bomb", "amount": 1, "ingredients": [("dynamite", 2), ("light", 1)]},
    {"name": "balloon", "amount": 1, "ingredients": [("poop", 1), ("sands", 1)]},
    {"name": "puzzle", "amount": 1, "ingredients": [("disk", 1), ("donut", 1)]},
    {"name": "diamond", "amount": 1, "ingredients": [("puzzle", 2), ("donut", 1), ("balloon", 1), ("disk", 1)]},
]
CHEST_SLOTS = 20

# Часы Войны (МСК): когда на крепость можно нападать
WAR_HOURS = [
    ("🕛 Круглосуточно", None),
    ("🌅 06:00–18:00", (6, 18)),
    ("🌇 12:00–00:00", (12, 24)),
    ("🌙 18:00–06:00", (18, 6)),
    ("🌃 00:00–12:00", (0, 12)),
]

DEFAULT_CASTLE = (
    "🕸🕸🕸🕸🕸\n"
    "🕸😼🕸😼🕸\n"
    "🌳🌳🕸🌳🌳\n"
    "🕸🕸🕸🕸🕸\n"
    "🕸🕸🕸🕸🕸"
)

MATERIALS_BOOK = {
    "tree": {"emoji": "🌳", "low_emoji": "🪵", "title": "Дерево", "hp": 25},
    "grass": {"emoji": "🌱", "low_emoji": "🪵", "title": "Трава", "hp": 1},
    "house": {"emoji": "🏠", "low_emoji": "🏚", "title": "Дом", "hp": 30},
    "ruin": {"emoji": "🏚", "low_emoji": "🏚", "title": "Руины", "hp": 15},
    "brick": {"emoji": "🧱", "low_emoji": "🧱", "title": "Развалины стены", "hp": 10},
    "ladder": {"emoji": "🪜", "low_emoji": "🪜", "title": "Лестница", "hp": 5},
    "rock": {"emoji": "🪨", "low_emoji": "🪨", "title": "Камень", "hp": 45},
    "concrete": {"emoji": "⬜", "low_emoji": "⬜", "title": "Бетон", "hp": 1000},
    "throne": {"emoji": "👑", "low_emoji": "👑", "title": "Трон", "hp": 30},
    "gates": {"emoji": "⛩", "low_emoji": "⛩", "title": "Ворота", "hp": 45},
    "door": {"emoji": "🚪", "low_emoji": "🚪", "title": "Дверь", "hp": 1},
    "transit": {"emoji": "🔄", "low_emoji": "🔃", "title": "Переход", "hp": TRANSIT_HP},
    # декор Подземелья (в крепостях недоступен: нет в LEVEL_RESOURCES)
    "tomb": {"emoji": "🪦", "low_emoji": "🪦", "title": "Надгробие", "hp": 1000},
    "statue": {"emoji": "🗿", "low_emoji": "🗿", "title": "Статуя", "hp": 1000},
    "crate": {"emoji": "📦", "low_emoji": "📦", "title": "Ящик", "hp": 20},
    "empty": {"emoji": "🕸", "btn": "\u2063", "title": "", "hp": 0},
    "character": {"emoji": "😼", "title": "Персонаж", "hp": 0, "is_char": True},
    "mob": {"emoji": "🤖", "title": "Робот", "hp": 0, "is_mob": True},
}

# Из архива: пронумерованные места спавна 1️⃣…🔟 — бойцы занимают их по порядку (1 — самый сильный/приоритетный).
SPAWN_DIGITS = ["1️⃣", "2️⃣", "3️⃣", "4️⃣", "5️⃣", "6️⃣", "7️⃣", "8️⃣", "9️⃣", "🔟"]
for _i, _e in enumerate(SPAWN_DIGITS, start=1):
    MATERIALS_BOOK[f"spawn{_i}"] = {"emoji": _e, "title": "Персонаж", "hp": 0, "is_char": True, "order": _i}

EMOJI_TO_MATERIAL = {v["emoji"]: k for k, v in MATERIALS_BOOK.items()}
EMOJI_TO_MATERIAL["👾"] = "mob"   # из архива: 👾 — место появления моба
EMOJI_TO_MATERIAL["😺"] = "character"   # 😺 — спавн игроков (карта дуэли)
# варианты записи цифр без VS16 (как в оригинале: «1⃣»)
for _i in range(1, 10):
    EMOJI_TO_MATERIAL[f"{_i}\u20e3"] = f"spawn{_i}"

WEAPONS = {
    "sword": {
        "type": "attack", "emoji": "🗡", "title": "Меч",
        "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.5,
    },
    # 🏹 Оружие класса «Лучник»: 4 урона, бьёт по прямой на 4 клетки
    "archer_bow": {
        "type": "attack", "emoji": "🏹", "title": "Лук",
        "damage": 4, "range": 4, "relax": 3.0, "repeat": 5.0, "shock": 3.0,
    },
    "shield": {
        "type": "block", "emoji": "🛡", "title": "Щит",
        "block_time": 3.0, "relax": 3.0, "repeat": 5.0,
    },
}

# Классы героев. Выбираются в профиле. Лучник: 16 ❤️, 4 урона, дальность 4, БЕЗ щита.
HERO_CLASSES = {
    "warrior": {"emoji": "🗡", "title": "Воин", "hp": 20, "weapon": "sword", "shield": True},
    "archer": {"emoji": "🏹", "title": "Лучник", "hp": 16, "weapon": "archer_bow", "shield": False},
}

MOBS_BOOK = {
    "robot": {
        "emoji": "🤖", "title": "Робот", "hp": 30, "respawn": 40.0,
        "weapon": {"type": "attack", "emoji": "⚡", "title": "Разряд", "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        "strategy": [
            {"triggers": [["hit_success"]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "rat": {
        "emoji": "🐀", "title": "Крыса", "hp": 5, "respawn": 20.0,
        "weapon": {"type": "attack", "emoji": "🐾", "title": "Лапа", "damage": 4, "range": 1, "relax": 2.5, "repeat": 4.0, "shock": 2.5},
        "strategy": [
            {"triggers": [["enemies", 1, 2]], "actions": [["move_away"], ["attack"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "dog": {
        "emoji": "🐕", "title": "Пёс", "hp": 12, "respawn": 25.0,
        "weapon": {"type": "attack", "emoji": "🐾", "title": "Укус", "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        "strategy": [
            {"triggers": [["enemies", 2, 2]], "actions": [["move_away"], ["attack"]]},
            {"triggers": [["hp", 5]], "actions": [["move_away"], ["attack"]]},
            {"triggers": [["hit_success"]], "actions": [["block"]]},
            {"triggers": [["hit_blocked"]], "actions": [["move_away"], ["attack"]]},
            {"triggers": [["i_blocked"]], "actions": [["move_closer"], ["attack"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "sheep": {
        # У овцы нет щита: она постоянно бодается (спамит атакой)
        "emoji": "🐑", "title": "Овечка", "hp": 15, "respawn": 45.0, "shield": False,
        "weapon": {"type": "attack", "emoji": "💋", "title": "Бодание", "damage": 1, "range": 1, "relax": 1.0, "repeat": 1.5, "shock": 0.5},
        "strategy": [
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    # ---- мобы Подземелья ----
    "vampire": {
        "emoji": "🧛🏻", "title": "Вампир", "hp": 15, "respawn": 0, "reward": 2,
        "weapon": {"type": "attack", "emoji": "🗡", "title": "Клыки", "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        # хитрый: иногда закрывается щитом, при малом ❤️ может отступить
        "strategy": [
            {"triggers": [["hp", 5], ["%", 25]], "actions": [["move_away"]]},
            {"triggers": [["i_got_hit"], ["%", 15]], "actions": [["block"]]},
            {"triggers": [["hit_success"], ["%", 15]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "zombie": {
        "emoji": "🧟", "title": "Зомби", "hp": 10, "respawn": 0, "reward": 2,
        "weapon": {"type": "attack", "emoji": "🗡", "title": "Удар", "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        "strategy": [
            {"triggers": [["i_got_hit"], ["%", 10]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "ogre": {
        "emoji": "🧌", "title": "Огр", "hp": 30, "respawn": 0, "reward": 4,
        "weapon": {"type": "attack", "emoji": "🗡", "title": "Дубина", "damage": 10, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        # attack-block из архива: пока дубина «остывает» — прикрывается щитом
        "strategy": [
            {"triggers": [["i_got_hit"], ["%", 10]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack-block"]]},
        ],
    },
    "dragon": {
        "emoji": "🐉", "title": "Дракон", "hp": 75, "respawn": 0, "reward": 10,
        "weapon": {"type": "attack", "emoji": "🔥", "title": "Огонь", "damage": 5, "range": 1, "relax": 3.0, "repeat": 6.0,
                   "shock": 0.0, "burn": BURN_SECONDS},
        # дракон ходит к героям, дышит огнём (в коде DungeonGame) и иногда прикрывается крылом-щитом
        "strategy": [
            {"triggers": [["i_got_hit"], ["%", 12]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"]]},
        ],
    },
    # ---- мобы из архива ----
    "ogre_arena": {   # 👹 Огр (mobs.js): 50 ❤️, удар 19, шок 5, респаун 6 минут
        "emoji": "👹", "title": "Огр", "hp": 50, "respawn": 360.0,
        "weapon": {"type": "attack", "emoji": "🐾", "title": "Лапа", "damage": 19, "range": 1, "relax": 3.0, "repeat": 6.0, "shock": 5.0},
        "strategy": [
            {"triggers": [["hit_success"], ["%", 12]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "bandit_cat": {   # 😾 Бандит (resources/mobs.js)
        "emoji": "😾", "title": "Бандит", "hp": 20, "respawn": 0,
        "weapon": {"type": "attack", "emoji": "🗡", "title": "Кинжал", "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        "strategy": [
            {"triggers": [["hit_success"]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "beggar": {       # 👨🏽‍🌾 Попрошайка из обучения (tutorial/userFight.js)
        "emoji": "👨🏽‍🌾", "title": "Попрошайка", "hp": 10, "respawn": 0,
        "weapon": {"type": "attack", "emoji": "🗡", "title": "Кулак", "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        "strategy": [
            {"triggers": [["hit_success"]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "bandit_boss": {  # 🦹🏼‍♂️ Бандит (hp 20) из обучения
        "emoji": "🦹🏼‍♂️", "title": "Бандит", "hp": 20, "respawn": 0,
        "weapon": {"type": "attack", "emoji": "🗡", "title": "Кинжал", "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        "strategy": [
            {"triggers": [["hit_success"]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
    "bandit": {
        "emoji": "🥷🏼", "title": "Бандит", "hp": 15, "respawn": 0,
        "weapon": {"type": "attack", "emoji": "🗡", "title": "Кинжал", "damage": 5, "range": 1, "relax": 3.0, "repeat": 5.0, "shock": 3.0},
        "strategy": [
            {"triggers": [["hit_success"]], "actions": [["block"]]},
            {"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]},
        ],
    },
}

CLOCK_EMOJIS = ["🕛", "🕐", "🕑", "🕒", "🕓", "🕔", "🕕", "🕖", "🕗", "🕘", "🕙", "🕚"]

# План Подземелья (13x11). Логово дракона — справа в центре, вход в него слева.
#   @ — вход 🌀        # — стена 🧱 (10 ❤️, можно сломать)   X — ящик 📦 (20 ❤️)
#   T — надгробие 🪦   S — статуя 🗿 (непробиваемые)
#   D 🐉  V 🧛🏻  Z 🧟  O 🧌 — места появления монстров
#   b 🦴  s 💀  c 🪔  m 🍄  g 🪙  j 💎 — украшения на полу (по ним можно ходить)
DUNGEON_MAP = [
    "@.b..S.m..T..",
    ".s..Z...c..X.",
    "..m..#######.",
    ".Z.b.#g.j.g#.",
    "...T.#..D..#.",
    "b..O..V...V#.",
    "..m..#######.",
    ".V..c..S..V..",
    "b.T...Z...O.m",
    ".s...c...b...",
    "m..T..j..T..m",
]
DUNGEON_FLOOR = "⬛"
DUNGEON_MOB_CODES = {"D": "dragon", "V": "vampire", "Z": "zombie", "O": "ogre"}
DUNGEON_WALLS = {"#": "brick", "T": "tomb", "S": "statue", "X": "crate"}
DUNGEON_DECO = {"b": "🦴", "s": "💀", "c": "🪔", "m": "🍄", "g": "🪙", "j": "💎"}
# Сколько кого спавнится (по описанию). Точки на плане — предпочтительные места спавна.
DUNGEON_COUNTS = {"dragon": 1, "ogre": 2, "vampire": 4, "zombie": 3}
assert all(len(r) == len(DUNGEON_MAP[0]) for r in DUNGEON_MAP)

# ==============================================================================
# БАЗА ДАННЫХ (SQLITE)
# ==============================================================================


class Database:
    def __init__(self, path: str):
        self.conn = sqlite3.connect(path, check_same_thread=False)
        self.conn.row_factory = sqlite3.Row
        self._init_tables()

    def _init_tables(self):
        cur = self.conn.cursor()
        cur.execute("""
            CREATE TABLE IF NOT EXISTS users (
                user_id INTEGER PRIMARY KEY,
                name TEXT NOT NULL,
                username TEXT,
                mask TEXT DEFAULT '😼',
                clan_id INTEGER DEFAULT NULL,
                money INTEGER DEFAULT 0,
                castle_score INTEGER DEFAULT 0,
                created_at REAL
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS clans (
                clan_id INTEGER PRIMARY KEY,
                title TEXT NOT NULL,
                level INTEGER DEFAULT 1,
                money INTEGER DEFAULT 0,
                scroll INTEGER DEFAULT 0,
                castle_score INTEGER DEFAULT 0,
                castle TEXT NOT NULL,
                last_war REAL DEFAULT 0
            )
        """)
        cur.execute("""
            CREATE TABLE IF NOT EXISTS stats (
                id INTEGER PRIMARY KEY AUTOINCREMENT,
                entity_id INTEGER NOT NULL,
                action TEXT NOT NULL,
                amount INTEGER DEFAULT 1,
                ts REAL NOT NULL
            )
        """)
        self.conn.commit()
        self._migrate_users()
        self._maybe_reset()

    def _migrate_users(self):
        cols = {r["name"] for r in self.conn.execute("PRAGMA table_info(users)").fetchall()}
        new_cols = {
            "coins": "INTEGER DEFAULT 0",
            "photo": "TEXT DEFAULT NULL",
            "bio": "TEXT DEFAULT ''",
            "battle_buttons": "INTEGER DEFAULT 1",
            "log_pos": "INTEGER DEFAULT 1",   # 1 = лог сверху, 0 = снизу
            "avatar": "INTEGER DEFAULT 0",
            "hero_class": "TEXT DEFAULT 'warrior'",   # warrior | archer
            "tutorial": "INTEGER DEFAULT 0",          # 1 — обучение уже показано
        }
        for name, ddl in new_cols.items():
            if name not in cols:
                self.conn.execute(f"ALTER TABLE users ADD COLUMN {name} {ddl}")
        clan_cols = {r["name"] for r in self.conn.execute("PRAGMA table_info(clans)").fetchall()}
        for name, ddl in {
            "photo": "TEXT DEFAULT NULL",
            "description": "TEXT DEFAULT ''",
            "invite": "TEXT DEFAULT ''",
            "war_hours": "INTEGER DEFAULT 0",
            "lord_id": "INTEGER DEFAULT NULL",
            "welcomed": "INTEGER DEFAULT 0",   # приветствие-обучение в группе показано
        }.items():
            if name not in clan_cols:
                self.conn.execute(f"ALTER TABLE clans ADD COLUMN {name} {ddl}")
        self.conn.execute(
            "CREATE TABLE IF NOT EXISTS inventory ("
            "user_id INTEGER NOT NULL, item TEXT NOT NULL, qty INTEGER DEFAULT 0, "
            "PRIMARY KEY (user_id, item))"
        )
        self.conn.execute(
            "CREATE TABLE IF NOT EXISTS vassal_requests ("
            "vassal_id INTEGER NOT NULL, lord_id INTEGER NOT NULL, ts REAL, "
            "PRIMARY KEY (vassal_id, lord_id))"
        )
        self.conn.execute("CREATE TABLE IF NOT EXISTS meta (k TEXT PRIMARY KEY, v TEXT)")
        self.conn.commit()

    def _maybe_reset(self):
        """Полная очистка базы — один раз для каждого значения DB_RESET_TAG."""
        row = self.conn.execute("SELECT v FROM meta WHERE k = 'reset_tag'").fetchone()
        if row is None or row[0] != DB_RESET_TAG:
            for table in ("users", "clans", "stats", "inventory", "vassal_requests"):
                self.conn.execute(f"DELETE FROM {table}")
            try:
                self.conn.execute("DELETE FROM sqlite_sequence")
            except sqlite3.Error:
                pass
            self.conn.execute(
                "INSERT OR REPLACE INTO meta (k, v) VALUES ('reset_tag', ?)", (DB_RESET_TAG,))
            self.conn.commit()
            logger.warning("База данных очищена (%s).", DB_RESET_TAG)

    def ensure_user(self, user_id: int, name: str, username: Optional[str] = None) -> dict:
        cur = self.conn.cursor()
        row = cur.execute("SELECT * FROM users WHERE user_id = ?", (user_id,)).fetchone()
        if not row:
            mask = random.choice(DEFAULT_MASKS)
            cur.execute(
                "INSERT INTO users (user_id, name, username, mask, created_at) VALUES (?, ?, ?, ?, ?)",
                (user_id, name, username, mask, time.time()),
            )
            self.conn.commit()
            self.add_item(user_id, "gift", 1)  # подарок новичку
            row = cur.execute("SELECT * FROM users WHERE user_id = ?", (user_id,)).fetchone()
        else:
            if row["name"] != name or row["username"] != username:
                cur.execute(
                    "UPDATE users SET name = ?, username = ? WHERE user_id = ?",
                    (name, username, user_id),
                )
                self.conn.commit()
        return dict(row)

    def get_user(self, user_id: int) -> Optional[dict]:
        row = self.conn.execute("SELECT * FROM users WHERE user_id = ?", (user_id,)).fetchone()
        return dict(row) if row else None

    def update_user(self, user_id: int, **kwargs):
        if not kwargs:
            return
        cols = ", ".join(f"{k} = ?" for k in kwargs)
        vals = list(kwargs.values()) + [user_id]
        self.conn.execute(f"UPDATE users SET {cols} WHERE user_id = ?", vals)
        self.conn.commit()

    def add_user_item(self, user_id: int, field_name: str, delta: int, min_val: int = 0):
        user = self.get_user(user_id)
        if not user:
            return
        new_val = max(min_val, user[field_name] + delta)
        self.update_user(user_id, **{field_name: new_val})

    def get_inventory(self, user_id: int) -> Dict[str, int]:
        rows = self.conn.execute(
            "SELECT item, qty FROM inventory WHERE user_id = ? AND qty > 0", (user_id,)
        ).fetchall()
        return {r["item"]: r["qty"] for r in rows}

    def add_item(self, user_id: int, item: str, delta: int):
        self.conn.execute(
            "INSERT INTO inventory (user_id, item, qty) VALUES (?, ?, MAX(0, ?)) "
            "ON CONFLICT(user_id, item) DO UPDATE SET qty = MAX(0, qty + ?)",
            (user_id, item, delta, delta),
        )
        self.conn.commit()

    def ensure_clan(self, clan_id: int, title: str) -> dict:
        cur = self.conn.cursor()
        row = cur.execute("SELECT * FROM clans WHERE clan_id = ?", (clan_id,)).fetchone()
        if not row:
            cur.execute(
                "INSERT INTO clans (clan_id, title, castle) VALUES (?, ?, ?)",
                (clan_id, title, DEFAULT_CASTLE),
            )
            self.conn.commit()
            row = cur.execute("SELECT * FROM clans WHERE clan_id = ?", (clan_id,)).fetchone()
        elif row["title"] != title:
            cur.execute("UPDATE clans SET title = ? WHERE clan_id = ?", (title, clan_id))
            self.conn.commit()
        return dict(row)

    def get_clan(self, clan_id: int) -> Optional[dict]:
        row = self.conn.execute("SELECT * FROM clans WHERE clan_id = ?", (clan_id,)).fetchone()
        return dict(row) if row else None

    def update_clan(self, clan_id: int, **kwargs):
        if not kwargs:
            return
        cols = ", ".join(f"{k} = ?" for k in kwargs)
        vals = list(kwargs.values()) + [clan_id]
        self.conn.execute(f"UPDATE clans SET {cols} WHERE clan_id = ?", vals)
        self.conn.commit()

    def add_clan_item(self, clan_id: int, field_name: str, delta: int, min_val: int = 0):
        clan = self.get_clan(clan_id)
        if not clan:
            return
        new_val = max(min_val, clan[field_name] + delta)
        self.update_clan(clan_id, **{field_name: new_val})

    def get_clan_members(self, clan_id: int) -> List[dict]:
        rows = self.conn.execute(
            "SELECT * FROM users WHERE clan_id = ? ORDER BY castle_score DESC", (clan_id,)
        ).fetchall()
        return [dict(r) for r in rows]

    def top_users(self, by: str = "castle_score", limit: int = 10, offset: int = 0) -> List[dict]:
        by = by if by in ("castle_score", "money") else "castle_score"
        rows = self.conn.execute(
            f"SELECT * FROM users ORDER BY {by} DESC, user_id LIMIT ? OFFSET ?", (limit, offset)
        ).fetchall()
        return [dict(r) for r in rows]

    def top_clans(self, by: str = "castle_score", limit: int = 10, offset: int = 0) -> List[dict]:
        by = by if by in ("castle_score", "money", "level") else "castle_score"
        rows = self.conn.execute(
            f"SELECT * FROM clans ORDER BY {by} DESC, clan_id LIMIT ? OFFSET ?", (limit, offset)
        ).fetchall()
        return [dict(r) for r in rows]

    # ---- вассалы ----
    _LORD_ORDER = {
        "level": "c.level",
        "score": "c.castle_score",
        "money": "c.money",
        "members": "(SELECT COUNT(*) FROM users u WHERE u.clan_id = c.clan_id)",
        "vassals": "(SELECT COUNT(*) FROM clans v WHERE v.lord_id = c.clan_id)",
    }
    _LORD_WHERE = (
        "c.clan_id != ? AND c.level >= ? AND (c.lord_id IS NULL OR c.lord_id != ?) "
        "AND (SELECT COUNT(*) FROM clans v WHERE v.lord_id = c.clan_id) < 3 + 2 * c.level"
    )

    def get_vassals(self, lord_id: int) -> List[dict]:
        rows = self.conn.execute(
            "SELECT * FROM clans WHERE lord_id = ? ORDER BY castle_score DESC, clan_id", (lord_id,)
        ).fetchall()
        return [dict(r) for r in rows]

    def count_vassals(self, lord_id: int) -> int:
        return self.conn.execute("SELECT COUNT(*) FROM clans WHERE lord_id = ?", (lord_id,)).fetchone()[0]

    def lord_candidates(self, me: int, by: str, limit: int, offset: int) -> List[dict]:
        order = self._LORD_ORDER.get(by, self._LORD_ORDER["money"])
        rows = self.conn.execute(
            f"SELECT c.*, {order} AS metric FROM clans c WHERE {self._LORD_WHERE} "
            "ORDER BY metric DESC, c.clan_id LIMIT ? OFFSET ?",
            (me, VASSAL_MIN_LEVEL, me, limit, offset),
        ).fetchall()
        return [dict(r) for r in rows]

    def count_lord_candidates(self, me: int) -> int:
        return self.conn.execute(
            f"SELECT COUNT(*) FROM clans c WHERE {self._LORD_WHERE}", (me, VASSAL_MIN_LEVEL, me)
        ).fetchone()[0]

    def add_vassal_request(self, vassal_id: int, lord_id: int):
        self.conn.execute(
            "INSERT OR REPLACE INTO vassal_requests (vassal_id, lord_id, ts) VALUES (?, ?, ?)",
            (vassal_id, lord_id, time.time()))
        self.conn.commit()

    def has_vassal_request(self, vassal_id: int, lord_id: int) -> bool:
        return self.conn.execute(
            "SELECT 1 FROM vassal_requests WHERE vassal_id = ? AND lord_id = ?", (vassal_id, lord_id)
        ).fetchone() is not None

    def del_vassal_requests(self, vassal_id: int, lord_id: Optional[int] = None):
        if lord_id is None:
            self.conn.execute("DELETE FROM vassal_requests WHERE vassal_id = ?", (vassal_id,))
        else:
            self.conn.execute(
                "DELETE FROM vassal_requests WHERE vassal_id = ? AND lord_id = ?", (vassal_id, lord_id))
        self.conn.commit()

    def count_users(self) -> int:
        return self.conn.execute("SELECT COUNT(*) FROM users").fetchone()[0]

    def count_clans(self) -> int:
        return self.conn.execute("SELECT COUNT(*) FROM clans").fetchone()[0]

    def rank_user(self, user_id: int, by: str) -> int:
        by = by if by in ("castle_score", "money") else "castle_score"
        row = self.get_user(user_id)
        if not row:
            return 1
        return self.conn.execute(f"SELECT COUNT(*) FROM users WHERE {by} > ?", (row[by],)).fetchone()[0] + 1

    def rank_clan(self, clan_id: int, by: str) -> int:
        by = by if by in ("castle_score", "money") else "castle_score"
        row = self.get_clan(clan_id)
        if not row:
            return 1
        return self.conn.execute(f"SELECT COUNT(*) FROM clans WHERE {by} > ?", (row[by],)).fetchone()[0] + 1

    def log_stat(self, entity_id: int, action: str, amount: int = 1):
        self.conn.execute(
            "INSERT INTO stats (entity_id, action, amount, ts) VALUES (?, ?, ?, ?)",
            (entity_id, action, amount, time.time()),
        )
        self.conn.commit()

    def count_stat_since(self, entity_id: int, action: str, seconds_ago: float) -> int:
        since = time.time() - seconds_ago
        row = self.conn.execute(
            "SELECT COUNT(*) as c FROM stats WHERE entity_id = ? AND action = ? AND ts >= ?",
            (entity_id, action, since),
        ).fetchone()
        return row["c"] if row else 0


db = Database(DB_PATH)

# ==============================================================================
# ПАРСЕР КРЕПОСТЕЙ И ПОИСК ПУТИ A*
# ==============================================================================


def get_level_res(level: int) -> dict:
    return dict(LEVEL_RESOURCES.get(level, LEVEL_RESOURCES[max(LEVEL_RESOURCES.keys())]))


def pair_transits(cells: List[Tuple[int, int]]) -> Dict[Tuple[int, int], Tuple[int, int]]:
    """Сопоставляет 🔄 парами: ближайшие друг к другу, расстояние от TRANSIT_MIN_DIST до TRANSIT_MAX_DIST."""
    cand = []
    for i, a in enumerate(cells):
        for b in cells[i + 1:]:
            d = abs(a[0] - b[0]) + abs(a[1] - b[1])
            if TRANSIT_MIN_DIST <= d <= TRANSIT_MAX_DIST:
                cand.append((d, a, b))
    cand.sort()
    used: set = set()
    link: Dict[Tuple[int, int], Tuple[int, int]] = {}
    for _, a, b in cand:
        if a in used or b in used:
            continue
        used.update((a, b))
        link[a], link[b] = b, a
    return link


def parse_castle_text(text: str, level: Optional[int] = None) -> List[List[Optional[dict]]]:
    limits = get_level_res(level) if level else {"x": 8, "y": 10}
    max_w = limits["x"]
    max_h = limits["y"]
    available = dict(limits) if level else None

    lines = [ln.strip() for ln in text.strip().splitlines() if ln.strip()]
    grid_emojis: List[List[str]] = []

    for line in lines[:max_h]:
        row: List[str] = []
        i = 0
        while i < len(line):
            matched = None
            for emo in sorted(EMOJI_TO_MATERIAL.keys(), key=len, reverse=True):
                if line.startswith(emo, i):
                    matched = emo
                    i += len(emo)
                    break
            if matched:
                row.append(matched)
            else:
                i += 1
        if row:
            grid_emojis.append(row)

    while len(grid_emojis) < 4:
        grid_emojis.append([])

    width = max((len(r) for r in grid_emojis), default=5)
    width = max(5, min(width, max_w))

    result: List[List[Optional[dict]]] = []
    for y, row in enumerate(grid_emojis[:max_h]):
        row = row[:width] + ["🕸"] * max(0, width - len(row))
        out_row: List[Optional[dict]] = []
        for x, emo in enumerate(row):
            mat_name = EMOJI_TO_MATERIAL.get(emo, "empty")
            mat = MATERIALS_BOOK[mat_name]
            if mat_name == "empty":
                out_row.append(None)
            elif available is not None:
                if mat.get("is_char"):
                    out_row.append({"name": mat_name, **mat})
                elif available.get(mat_name, 0) > 0:
                    available[mat_name] -= 1
                    out_row.append({"name": mat_name, **mat})
                else:
                    out_row.append(None)
            else:
                out_row.append({"name": mat_name, **mat})
        result.append(out_row)

    # 🔄 Переходы работают только парами (не дальше TRANSIT_MAX_DIST клеток) — одиночные убираем
    t_cells = [(x, y) for y, r in enumerate(result) for x, c in enumerate(r) if c and c["name"] == "transit"]
    if t_cells:
        link = pair_transits(t_cells)
        for (x, y) in t_cells:
            if (x, y) not in link:
                result[y][x] = None

    # Обязательный трон, если доступен на уровне
    if level and limits.get("throne", 0) > 0:
        has_throne = any(cell and cell["name"] == "throne" for r in result for cell in r)
        if not has_throne:
            rx = random.randint(0, width - 1)
            result[0][rx] = {"name": "throne", **MATERIALS_BOOK["throne"]}

    return result


def grid_to_text(grid: List[List[Optional[dict]]]) -> str:
    rows = []
    for r in grid:
        rows.append("".join(c["emoji"] if c else "🕸" for c in r))
    return "\n".join(rows)


def generate_random_castle(width: int = 7, height: int = 8, fullness: float = 0.35) -> str:
    walls = ["tree", "tree", "rock", "grass", "house"]
    grid: List[List[Optional[dict]]] = [[None for _ in range(width)] for _ in range(height)]
    cx = random.randint(0, width - 1)
    path = set()
    for y in range(height):
        path.add((cx, y))
        cx = max(0, min(width - 1, cx + random.choice([-1, 0, 1])))
    for y in range(height):
        for x in range(width):
            if (x, y) in path:
                continue
            if random.random() < fullness:
                m = random.choice(walls)
                grid[y][x] = {"name": m, **MATERIALS_BOOK[m]}
    return grid_to_text(grid)


def a_star(
    width: int,
    height: int,
    start: Tuple[int, int],
    target: Tuple[int, int],
    is_blocked: Callable[[int, int], bool],
) -> List[Tuple[int, int]]:
    def h(a: Tuple[int, int], b: Tuple[int, int]) -> int:
        return abs(a[0] - b[0]) + abs(a[1] - b[1])

    open_heap = [(h(start, target), 0, start)]
    came_from: Dict[Tuple[int, int], Tuple[int, int]] = {}
    g_score = {start: 0}
    closed = set()

    while open_heap:
        _, g, current = heapq.heappop(open_heap)
        if current == target:
            path = []
            while current in came_from:
                path.append(current)
                current = came_from[current]
            path.reverse()
            return path
        if current in closed:
            continue
        closed.add(current)

        cx, cy = current
        for nx, ny in ((cx, cy - 1), (cx, cy + 1), (cx - 1, cy), (cx + 1, cy)):
            if not (0 <= nx < width and 0 <= ny < height):
                continue
            if (nx, ny) != target and is_blocked(nx, ny):
                continue
            ng = g + 1
            if ng < g_score.get((nx, ny), 10**9):
                g_score[(nx, ny)] = ng
                came_from[(nx, ny)] = current
                heapq.heappush(open_heap, (ng + h((nx, ny), target), ng, (nx, ny)))
    return []


def calculate_elo(rating_a: int, rating_b: int, k: int = 8) -> Tuple[int, int]:
    exp_a = 1 / (1 + 10 ** ((rating_b - rating_a) / 400))
    diff_a = max(1, round(k * (1 - exp_a)))
    diff_b = -diff_a
    return diff_a, diff_b


# ==============================================================================
# БОЕВОЙ ДВИЖОК (CASTLEWAR)
# ==============================================================================


@dataclass
class MaterialObj:
    name: str
    emoji: str
    low_emoji: str
    title: str
    hp: int
    initial_hp: int
    clan_id: Optional[int] = None
    link: Optional[Tuple[int, int]] = None   # вторая часть перехода 🔄

    @property
    def icon(self) -> str:
        if self.hp <= 0:
            return "✖️"
        return self.low_emoji if self.hp <= self.initial_hp / 2 else self.emoji


@dataclass
class Fighter:
    key: str  # str(user_id) или mob_xxx
    name: str
    emoji: str
    hp: int = 20
    initial_hp: int = 20
    x: int = 0
    y: int = 0
    next_pos: Optional[Tuple[int, int]] = None
    clan_id: Optional[int] = None
    is_mob: bool = False
    mob_type: Optional[str] = None
    user_id: Optional[int] = None
    dead: bool = False
    kills: int = 0
    deaths: int = 0
    damage_dealt: int = 0
    weapon: dict = field(default_factory=lambda: dict(WEAPONS["sword"]))
    strategy: list = field(default_factory=list)
    timing: Dict[str, float] = field(default_factory=dict)
    fight_events: Dict[str, float] = field(default_factory=dict)
    last_tap_tick: int = -1
    msg_id: Optional[int] = None
    burn_by: Optional[str] = None   # кто поджёг
    enraged: bool = False           # дракон уже впадал в ярость
    transit_to: Optional[Tuple[int, int]] = None   # стоит на 🔄: на следующем ходу окажется здесь
    can_block: bool = True          # у лучника и некоторых мобов щита нет
    regen: bool = True              # восстанавливает ❤️ вне боя (дракон и зомби — нет)
    last_combat: float = field(default_factory=time.time)   # последний удар/блок
    hero_class: str = ""

    @property
    def icon(self) -> str:
        return "⚰️" if self.dead or self.hp <= 0 else self.emoji

    @property
    def shield_mark(self) -> str:
        """🛡 рядом с иконкой, пока боец держит блок."""
        return "🛡" if (not self.dead and self.timing.get("in_block", 0) > time.time()) else ""

    @property
    def transit_mark(self) -> str:
        return "🔄" if (not self.dead and self.transit_to) else ""

    @property
    def weapon_mark(self) -> str:
        """Оружие бойца — показывается в клетке рядом с ним (🗡, 🏹, 🐾…)."""
        return "" if self.dead else str((self.weapon or {}).get("emoji", ""))

    @property
    def cell_marks(self) -> str:
        """Всё, что показываем в клетке рядом с бойцом: оружие, 🛡 (блок) и 🔄 (входит в переход)."""
        return f"{self.weapon_mark}{self.shield_mark}{self.transit_mark}"

    @property
    def short_name(self) -> str:
        n = html.escape(self.name[:12])
        return f"<s>{n}</s>" if self.dead else n

    @property
    def life_str(self) -> str:
        if self.dead or self.hp <= 0:
            return "☠️"
        base = f"{self.hp}💔" if self.hp < self.initial_hp else f"{self.hp}❤️"
        if self.timing.get("burn_until", 0) > time.time():
            base += "🔥"
        return base + self.shield_mark


class BattleGame:
    def __init__(
        self,
        game_id: str,
        mode: str,
        title: str,
        castle_text: str,
        bot: Bot,
        attacker_clan: Optional[int] = None,
        defender_clan: Optional[int] = None,
        grid: Optional[List[List[Optional[dict]]]] = None,
    ):
        self.game_id = game_id
        self.mode = mode  # 'arena', 'quest', 'attack'
        self.title = title
        self.bot = bot
        self.attacker_clan = attacker_clan
        self.defender_clan = defender_clan

        parsed = grid if grid is not None else parse_castle_text(castle_text)
        self.height = len(parsed)
        self.width = len(parsed[0])
        self.materials: List[List[Optional[MaterialObj]]] = [
            [None for _ in range(self.width)] for _ in range(self.height)
        ]
        self.char_spawns: List[Tuple[int, int]] = []
        self.mob_spawns: List[Tuple[int, int]] = []
        self._spawn_order: Dict[Tuple[int, int], int] = {}

        for y in range(self.height):
            for x in range(self.width):
                cell = parsed[y][x]
                if not cell:
                    continue
                if cell.get("is_char"):
                    self.char_spawns.append((x, y))
                    self._spawn_order[(x, y)] = cell.get("order", 99)
                elif cell.get("is_mob"):
                    self.mob_spawns.append((x, y))
                else:
                    self.materials[y][x] = MaterialObj(
                        name=cell["name"],
                        emoji=cell["emoji"],
                        low_emoji=cell.get("low_emoji", cell["emoji"]),
                        title=cell["title"],
                        hp=cell["hp"],
                        initial_hp=cell["hp"],
                        clan_id=((attacker_clan if (mode == "clash" and y < self.height // 2) else defender_clan)
                                 if cell["name"] in ("throne", "gates", "ladder", "transit") else None),
                    )

        # места спавна: по номерам 1️⃣…🔟, затем обычные 😼 (в порядке чтения)
        self.char_spawns.sort(key=lambda p: self._spawn_order.get(p, 99))

        # 🔄 связываем части переходов в пары
        t_cells = [(x, y) for y in range(self.height) for x in range(self.width)
                   if self.materials[y][x] and self.materials[y][x].name == "transit"]
        for a, b in pair_transits(t_cells).items():
            self.materials[a[1]][a[0]].link = b
        for (x, y) in t_cells:                      # без пары переход не нужен
            if not self.materials[y][x].link:
                self.materials[y][x] = None

        self.char_spawns_all = list(self.char_spawns)
        self.fighters: Dict[str, Fighter] = {}
        self.logs: List[str] = ["⚔️ Битва началась!"]
        self.tick = 0
        self.next_tick_ts = time.time() + TICK_SECONDS
        self.finished = False
        self._tick_task: Optional[asyncio.Task] = None
        self._ai_task: Optional[asyncio.Task] = None
        self._lobby_task: Optional[asyncio.Task] = None
        # осада: лобби -> бой -> итоги
        self.phase = "battle"
        self.lobby_deadline = 0.0
        self.battle_deadline = float("inf")
        self.ready: set = set()
        self.group_msgs: Dict[int, int] = {}
        self.clans: Dict[int, dict] = {}
        self.potential_loot = 0
        self.result: Optional[dict] = None
        self.portal: Optional[Tuple[int, int]] = None       # вход (спавн) в подземелье
        self.exit_portal: Optional[Tuple[int, int]] = None  # выход, открывается после дракона
        self.priority: Dict[str, int] = {}                  # приоритет бойцов (задаёт админ)
        self._bc_dues: List[float] = []
        self._bc_runner: Optional[asyncio.Task] = None
        self._last_forced_bc = 0.0
        self._last_group_bc = 0.0
        # Блокировки: именно из-за гонки «отправить первое сообщение» раньше
        # сообщения осады приходили по нескольку раз.
        self._group_lock = asyncio.Lock()
        self._dm_lock = asyncio.Lock()

    def start(self):
        self._tick_task = asyncio.create_task(self._tick_loop())
        self._ai_task = asyncio.create_task(self._ai_loop())

    def stop(self):
        self.finished = True
        cur = asyncio.current_task()
        for t in (self._tick_task, self._ai_task, self._lobby_task, self._bc_runner):
            if t and t is not cur:
                t.cancel()

    @property
    def is_war(self) -> bool:
        """Осада и клеш — командные бои двух кланов с лобби."""
        return self.mode in ("attack", "clash")

    def get_fighter_at(self, x: int, y: int) -> Optional[Fighter]:
        for f in self.fighters.values():
            if not f.dead and f.x == x and f.y == y:
                return f
        return None

    def is_reserved_next(self, x: int, y: int, exclude_key: str) -> bool:
        for f in self.fighters.values():
            if not f.dead and f.key != exclude_key and f.next_pos == (x, y):
                return True
        return False

    def find_empty_cell(self, preferred_rows: Optional[List[int]] = None) -> Tuple[int, int]:
        candidates = []
        rows = preferred_rows if preferred_rows else list(range(self.height))
        for y in rows:
            for x in range(self.width):
                if self.materials[y][x] is None and self.get_fighter_at(x, y) is None:
                    candidates.append((x, y))
        if not candidates:
            for y in range(self.height):
                for x in range(self.width):
                    if self.get_fighter_at(x, y) is None:
                        candidates.append((x, y))
        return random.choice(candidates) if candidates else (0, 0)

    def _spawn_cell(self, clan_id: Optional[int]) -> Tuple[int, int]:
        if self.mode == "clash":
            rows = [0, 1] if clan_id == self.attacker_clan else [self.height - 2, self.height - 1]
            return self.find_empty_cell(rows)
        if self.mode == "attack":
            if clan_id == self.defender_clan and self.char_spawns:
                return self.char_spawns.pop(0)
            if clan_id == self.attacker_clan:
                return self.find_empty_cell([self.height - 1])
            return self.find_empty_cell([0, 1])
        if self.char_spawns:
            return self.char_spawns.pop(0)
        return self.find_empty_cell()

    def add_player(self, user: dict, clan_id: Optional[int] = None) -> Fighter:
        key = str(user["user_id"])
        x, y = self._spawn_cell(clan_id)
        cls_key = user.get("hero_class") or "warrior"
        cls = HERO_CLASSES.get(cls_key) or HERO_CLASSES["warrior"]
        fighter = Fighter(
            key=key,
            weapon=dict(WEAPONS[cls["weapon"]]),
            name=user["name"],
            emoji=user["mask"] or "😼",
            hp=cls["hp"],
            initial_hp=cls["hp"],
            x=x,
            y=y,
            clan_id=clan_id,
            is_mob=False,
            user_id=user["user_id"],
            can_block=cls["shield"],
            hero_class=cls_key if cls_key in HERO_CLASSES else "warrior",
        )
        self.fighters[key] = fighter
        if self.mode not in ("attack", "dungeon", "duel"):
            self.add_log(f"🏟 {fighter.icon}{fighter.short_name} вступает в бой!")
        return fighter

    def add_mob(self, mob_type: str, clan_id: Optional[int] = None,
                pos: Optional[Tuple[int, int]] = None) -> Fighter:
        spec = MOBS_BOOK[mob_type]
        key = f"mob_{mob_type}_{random.randint(1000, 9999)}"
        while key in self.fighters:
            key = f"mob_{mob_type}_{random.randint(1000, 99999)}"
        if pos:
            x, y = pos
        elif self.mob_spawns:
            x, y = self.mob_spawns.pop(0)
        else:
            x, y = self.find_empty_cell()
        fighter = Fighter(
            key=key,
            name=spec["title"],
            emoji=spec["emoji"],
            hp=spec["hp"],
            initial_hp=spec["hp"],
            x=x,
            y=y,
            clan_id=clan_id,
            is_mob=True,
            mob_type=mob_type,
            weapon=dict(spec["weapon"]),
            strategy=spec.get("strategy", []),
            can_block=spec.get("shield", True),
            regen=spec.get("regen", mob_type not in ("dragon", "zombie")),
        )
        self.fighters[key] = fighter
        return fighter

    def add_log(self, text: str):
        self.logs.append(text)
        if len(self.logs) > 12:
            self.logs = self.logs[-12:]

    def is_ally(self, f1: Fighter, f2: Fighter) -> bool:
        if f1.key == f2.key:
            return True
        if f1.clan_id is not None and f1.clan_id == f2.clan_id:
            return True
        return False

    def render_text(self, viewer: Fighter) -> str:
        if self.is_war:
            return self.render_siege_text(viewer, broadcast=False)
        clock = CLOCK_EMOJIS[self.tick % len(CLOCK_EMOJIS)]
        lines = [f"<b>{self.title}</b> {clock}"]
        settings = db.get_user(viewer.user_id) if viewer.user_id else None
        log_up = (settings or {}).get("log_pos", 1) == 1
        log_block = "<i>Лог боя:</i>\n" + "\n".join(self.logs[-4:])
        if log_up:
            lines.append(log_block)
            lines.append("")
        # Список участников
        fighters_sorted = sorted(
            self.fighters.values(),
            key=lambda f: (f.dead, -f.kills, -f.hp),
        )
        for f in fighters_sorted[:8]:
            frags = f" {f.kills}🏴" if f.kills else ""
            lines.append(f"{f.icon}{f.short_name} {f.life_str}{frags}")

        if not log_up:
            lines.append("")
            lines.append(log_block)
        lines.append("\n<i>Нажмите на клетку — идти, на врага — бить 🗡, на себя — блок 🛡</i>")
        return "\n".join(lines)

    def _cell_label_empty(self, x: int, y: int) -> str:
        return "🌀" if self._is_portal(x, y) else "\u2063"

    def _empty_glyph(self, x: int, y: int) -> str:
        """Пустая клетка в текстовой карте."""
        return "🌀" if self._is_portal(x, y) else "🕸"

    def render_kb(self, viewer: Fighter) -> InlineKeyboardMarkup:
        if self.is_war and self.phase == "lobby":
            return self.lobby_pm_kb(viewer)
        # В Telegram не больше 8 кнопок в ряд: у широких карт показываем окно
        # из 8 колонок вокруг игрока (клики всё равно используют абсолютные координаты).
        vw = min(self.width, 8)
        x0 = max(0, min(viewer.x - vw // 2, self.width - vw))
        rows = []
        for y in range(self.height):
            row_btns = []
            for x in range(x0, x0 + vw):
                f = self.get_fighter_at(x, y)
                m = self.materials[y][x]
                if f:
                    prefix = "·" if f.key == viewer.key else ("!" if not self.is_ally(viewer, f) else "")
                    label = f"{prefix}{f.icon}{f.cell_marks}"
                elif m:
                    label = m.icon
                else:
                    label = self._cell_label_empty(x, y)
                row_btns.append(
                    InlineKeyboardButton(
                        text=label,
                        callback_data=f"tap:{self.game_id}:{x}:{y}",
                    )
                )
            rows.append(row_btns)

        settings = db.get_user(viewer.user_id) if viewer.user_id else None
        if (settings or {}).get("battle_buttons", 1):
            ctl = []
            if viewer.can_block:
                ctl.append(InlineKeyboardButton(text="🛡 Блок", callback_data=f"tap:{self.game_id}:{viewer.x}:{viewer.y}"))
            ctl.append(InlineKeyboardButton(text="🔜 Выйти", callback_data=f"leave_game:{self.game_id}"))
            rows.append(ctl)
        return InlineKeyboardMarkup(inline_keyboard=rows)

    async def ensure_player_msg(self, f: Fighter) -> bool:
        """Первое сообщение бойцу в ЛС — строго один раз (под блокировкой)."""
        async with self._dm_lock:
            if f.msg_id:
                return True
            try:
                m = await self.bot.send_message(f.user_id, self.render_text(f), reply_markup=self.render_kb(f))
                f.msg_id = m.message_id
                return True
            except Exception:
                return False

    async def broadcast(self, final: bool = False):
        persistent = self.mode in ("attack", "clash", "dungeon", "duel")
        async with self._dm_lock:
            for f in list(self.fighters.values()):
                if f.is_mob or not f.user_id:
                    continue
                if f.dead and not persistent:
                    continue
                text = self.render_text(f)
                if persistent and (f.dead or final):
                    kb = InlineKeyboardMarkup(inline_keyboard=[])
                else:
                    kb = self.render_kb(f)
                try:
                    if f.msg_id:
                        await self.bot.edit_message_text(
                            chat_id=f.user_id,
                            message_id=f.msg_id,
                            text=text,
                            reply_markup=kb,
                        )
                    else:
                        msg = await self.bot.send_message(f.user_id, text, reply_markup=kb)
                        f.msg_id = msg.message_id
                except TelegramBadRequest:
                    pass
                except Exception as e:
                    logger.warning(f"Broadcast error to {f.user_id}: {e}")

    # ------------------------------------------------------------------
    # ОСАДА: лобби, трансляция в группы, итоги
    # ------------------------------------------------------------------

    @staticmethod
    def _clock(sec: float) -> str:
        sec = max(0, int(sec))
        return f"{sec // 60}:{sec % 60:02d}"

    @staticmethod
    def _clan_info(cid: int) -> dict:
        c = db.get_clan(cid) or {}
        return {
            "id": cid, "title": c.get("title", "—"), "level": c.get("level", 1),
            "score": c.get("castle_score", 0), "money": c.get("money", 0),
            "invite": (c.get("invite") or "").strip(),
        }

    def enter_lobby(self):
        self.phase = "lobby"
        self.lobby_deadline = time.time() + (CLASH_LOBBY_SECONDS if self.mode == "clash" else SIEGE_LOBBY_SECONDS)
        self.logs = []
        self.clans = {
            self.attacker_clan: self._clan_info(self.attacker_clan),
            self.defender_clan: self._clan_info(self.defender_clan),
        }
        a, d = self.clans[self.attacker_clan], self.clans[self.defender_clan]
        max_loot = max(5, (min(a["level"] + 1, d["level"]) ** 2) * 2)
        self.potential_loot = min(max_loot, d["money"])
        self._lobby_task = asyncio.create_task(self._lobby_loop())

    def _is_portal(self, x: int, y: int) -> bool:
        return (x, y) == self.portal or (x, y) == self.exit_portal

    def schedule_broadcast(self, delay: float, key: str = ""):
        """Внеочередное обновление экранов — щит появляется/пропадает в клетке сразу у ЛЮБОГО бойца.

        Все запросы собираются в один раннер: близкие по времени склеиваются, между рассылками
        пауза ≥ 1 с (защита от флуда Telegram). Для Подземелья/осады заодно обновляем и группу.
        """
        due = time.time() + delay
        if any(abs(d - due) < 0.3 for d in self._bc_dues):
            return
        self._bc_dues.append(due)
        if self._bc_runner is None or self._bc_runner.done():
            self._bc_runner = asyncio.create_task(self._bc_run())

    async def _bc_run(self):
        try:
            while self._bc_dues and not self.finished:
                nxt = min(self._bc_dues)
                await asyncio.sleep(max(0.0, nxt - time.time(), self._last_forced_bc + 1.0 - time.time()))
                if self.finished:
                    break
                now = time.time()
                self._bc_dues = [d for d in self._bc_dues if d > now]
                self._last_forced_bc = now
                await self.broadcast()
                if self.mode in ("attack", "clash", "dungeon") and now - self._last_group_bc > 4.0:
                    self._last_group_bc = now
                    await self.update_group_msgs()
        except asyncio.CancelledError:
            pass

    def _assign_defender_spawns(self):
        """Бойцы с приоритетом первыми занимают заготовленные места 😼 в крепости."""
        defenders = sorted(
            self.humans(self.defender_clan),
            key=lambda f: (-self.priority.get(f.key, 0),
                           -((db.get_user(f.user_id) or {}).get("castle_score", 0))),
        )
        for f in defenders:
            f.x, f.y = -1, -1
        free = list(self.char_spawns_all)
        for f in defenders:
            if free:
                f.x, f.y = free.pop(0)
            else:
                f.x, f.y = self.find_empty_cell([0, 1])

    def humans(self, clan_id: Optional[int] = None) -> List[Fighter]:
        return [f for f in self.fighters.values()
                if not f.is_mob and f.user_id and (clan_id is None or f.clan_id == clan_id)]

    def all_ready(self) -> bool:
        # Досрочный старт — только когда на обеих сторонах есть бойцы и все готовы.
        hs = self.humans()
        return (bool(self.humans(self.attacker_clan)) and bool(self.humans(self.defender_clan))
                and all(f.key in self.ready for f in hs))

    async def _lobby_loop(self):
        try:
            while self.phase == "lobby" and not self.finished:
                left = self.lobby_deadline - time.time()
                if left <= 0:
                    await self.begin_battle()
                    break
                await self.update_group_msgs()
                await self.broadcast()
                await asyncio.sleep(min(10.0, max(1.0, left)))
        except asyncio.CancelledError:
            pass

    async def begin_battle(self):
        if self.phase != "lobby" or self.finished:
            return
        if self.mode == "clash":
            if not self.humans(self.attacker_clan) or not self.humans(self.defender_clan):
                return await self.cancel_lobby("Клеш отменён: одна из команд не собралась.")
            self.phase = "battle"
            self.battle_deadline = time.time() + CLASH_BATTLE_SECONDS
            self.logs = []
            self.add_log("<i>Клеш начался! Уничтожьте всю команду противника.</i>")
            if self._lobby_task and self._lobby_task is not asyncio.current_task():
                self._lobby_task.cancel()
            self.start()
            await self.update_group_msgs()
            return
        if not self.humans(self.attacker_clan):
            return await self.cancel_lobby("Осада отменена: нападающие не пришли.")
        self.phase = "battle"
        self.battle_deadline = time.time() + SIEGE_BATTLE_SECONDS
        if not self.humans(self.defender_clan):
            # За защитников никто не вышел — автоматическая победа нападающих
            self.logs = []
            self.add_log("🛡 На защиту никто не вышел — победа нападающих!")
            return await self.finish_game(winner_clan=self.attacker_clan)
        self._assign_defender_spawns()
        dfn = self.clans[self.defender_clan]
        if dfn["level"] >= MOB_MIN_LEVEL:
            n_mobs = min(len(self.mob_spawns), get_level_res(dfn["level"]).get("mob", 0))
            for _ in range(n_mobs):
                self.add_mob("robot", clan_id=self.defender_clan)
        # из архива (aiSpawn.attack): если защитников не больше, чем нападающих — им помогают 🐀 и 🐕
        if len(self.humans(self.defender_clan)) <= len(self.humans(self.attacker_clan)):
            for mt in ("rat", "dog"):
                self.add_mob(mt, clan_id=self.defender_clan, pos=self.find_empty_cell([0, 1]))
        self.logs = []
        self.add_log("<i>Битва началась!</i>")
        if self._lobby_task and self._lobby_task is not asyncio.current_task():
            self._lobby_task.cancel()
        self.start()
        await self.update_group_msgs()

    async def cancel_lobby(self, reason: str):
        if self.finished:
            return
        self.stop()
        self.phase = "finished"
        if self.mode == "clash":
            text = f"⚔️ <b>Клеш</b>\n\n{reason}"
        else:
            text = f"🪝 <b>Осада крепости {html.escape(self.clans[self.defender_clan]['title'])}</b>\n\n{reason}"
        empty = InlineKeyboardMarkup(inline_keyboard=[])
        targets = [(cid, mid) for cid, mid in self.group_msgs.items()]
        targets += [(f.user_id, f.msg_id) for f in self.humans() if f.msg_id]
        for chat_id, mid in targets:
            try:
                await self.bot.edit_message_text(chat_id=chat_id, message_id=mid, text=text, reply_markup=empty)
            except Exception:
                pass
        GAMES.pop(self.game_id, None)

    async def on_player_left(self):
        if self.finished:
            return
        if self.phase == "lobby":
            if not self.humans():
                # вышли все (с обеих сторон) — победа защищающихся
                self.add_log("🏁 Все покинули осаду — победа защищающихся!")
                return await self.finish_game(winner_clan=self.defender_clan)
            if not self.humans(self.attacker_clan):
                return await self.cancel_lobby("Осада отменена: все нападающие ушли.")
            if self.all_ready():
                return await self.begin_battle()
            await self.update_group_msgs()
        elif self.phase == "battle":
            await self._check_team_wipe()

    async def toggle_ready(self, key: str):
        if key in self.ready:
            self.ready.discard(key)
        else:
            self.ready.add(key)
        if self.all_ready():
            await self.begin_battle()
        else:
            await self.broadcast()

    # ---- клавиатуры ----

    def lobby_pm_kb(self, viewer: Fighter) -> InlineKeyboardMarkup:
        settings = db.get_user(viewer.user_id) if viewer.user_id else None
        log_up = (settings or {}).get("log_pos", 1) == 1
        info = self.clans.get(viewer.clan_id) or {}
        link = info.get("invite")
        if link:
            clan_btn = InlineKeyboardButton(text=f"🏯 {info.get('title', '')[:20]}", url=link)
        else:
            clan_btn = InlineKeyboardButton(text=f"🏯 {info.get('title', '')[:20]}", callback_data="siege:noinvite")
        ready = viewer.key in self.ready
        return InlineKeyboardMarkup(inline_keyboard=[
            [
                InlineKeyboardButton(text=f"{viewer.emoji} {viewer.name[:12]}", callback_data="siege:me"),
                InlineKeyboardButton(text="⬆️" if log_up else "⬇️", callback_data="siege:log"),
                InlineKeyboardButton(text="💡", callback_data="siege:hint"),
            ],
            [
                InlineKeyboardButton(text="✅ Готов" if ready else "❓ Готовность ❓",
                                     callback_data=f"siege:ready:{self.game_id}"),
                clan_btn,
            ],
            [InlineKeyboardButton(
                text=f"⏳{self._clock(self.lobby_deadline - time.time())} Уйти ➡️",
                callback_data=f"leave_game:{self.game_id}",
            )],
        ])

    def lobby_group_kb(self, side: str) -> InlineKeyboardMarkup:
        cid = self.attacker_clan if side == "a" else self.defender_clan
        title = self.clans[cid]["title"][:28]
        label = f"🕘{self._clock(self.lobby_deadline - time.time())} ⚔️Драться за {title}"
        return InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text=label, url=f"https://t.me/{BOT_USERNAME}?start=siege_{self.game_id}_{side}")],
            [InlineKeyboardButton(text="🛠 Состав (админ)", callback_data=f"sg:panel:{self.game_id}:{side}:0")],
        ])

    # ---- тексты ----

    def grid_text(self) -> str:
        rows = []
        for y in range(self.height):
            row = ""
            for x in range(self.width):
                f = self.get_fighter_at(x, y)
                m = self.materials[y][x]
                row += (f.icon + f.cell_marks) if f else (m.icon if m else self._empty_glyph(x, y))
            rows.append(row)
        return "\n".join(rows)

    def _side_header(self, info: dict, defender: bool) -> str:
        t = html.escape(info["title"])
        r = self.result
        if r and self.mode == "clash":
            if r.get("draw"):
                return f"🤝 {t}"
            return f"+{r['d_win']}🎗🎉 {t}" if info["id"] == r["winner"] else f"🔻{t}"
        if r:
            if info["id"] == r["winner"]:
                gain = f"+{r['d_win']}🎗" if r["d_win"] else ""
                return f"{gain}🎉 {t} +{r['loot']}🪙"
            lose = f"-{r['d_lose']}🎗 " if r["d_lose"] else ""
            return f"{lose}🔻{t} -{r['loot']}🪙"
        head = f"{info['score']}🎗{info['level']}🀄 {t}"
        if defender and self.phase == "lobby" and self.mode == "attack":
            head += f"   🗃{self.potential_loot}🪙"
        return head

    def _fighter_lines(self, clan_id: int) -> List[str]:
        out = []
        for f in sorted(self.fighters.values(), key=lambda x: -self.priority.get(x.key, 0)):
            if f.clan_id != clan_id:
                continue
            if self.phase == "lobby":
                mark = "⚔️" if clan_id == self.attacker_clan else "🛡"
                u = db.get_user(f.user_id) if f.user_id else None
                ready = (" ⬆️" if self.priority.get(f.key, 0) else "") + (" ✅" if f.key in self.ready else "")
                out.append(f"{mark}{f.emoji} <code>{html.escape(f.name[:20])}</code> {(u or {}).get('castle_score', 0)}🎗{ready}")
                continue
            kills = f" {f.kills}🏴" if f.kills else ""
            dmg = f" {f.damage_dealt}💢"
            if f.dead:
                out.append(f"⚰️{f.short_name}{kills}{dmg}")
            else:
                hp = f"{f.hp}💔" if f.hp < f.initial_hp else f"{f.hp}❤️"
                out.append(f"{f.icon}{f.short_name} {hp}{kills}{dmg}")
        return out

    def render_siege_text(self, viewer: Optional[Fighter], broadcast: bool) -> str:
        if self.phase == "finished" and self.result:
            return self.result_text()
        D = self.clans.get(self.defender_clan) or self._clan_info(self.defender_clan)
        A = self.clans.get(self.attacker_clan) or self._clan_info(self.attacker_clan)
        lobby = self.phase == "lobby"
        if self.mode == "clash":
            title_line = f"⚔️ <b>Клеш: {html.escape(A['title'])} vs {html.escape(D['title'])}</b>"
        else:
            title_line = f"🪝 <b>Осада крепости {html.escape(D['title'])}</b>"
        head = f"{'🎥' if broadcast else ''}{title_line}"
        head += f" ! ⏳{self._clock(self.lobby_deadline - time.time())}" if lobby else "!"

        sides = [self._side_header(D, True)] + self._fighter_lines(self.defender_clan) + [""] \
            + [self._side_header(A, False)] + self._fighter_lines(self.attacker_clan)

        logs = self.logs[-8:]
        if lobby:
            log_block = "💬<b>Чат:</b>" + ("\n" + "\n".join(logs) if logs else "")
        else:
            log_block = "\n".join(logs)

        settings = db.get_user(viewer.user_id) if (viewer and viewer.user_id) else None
        log_up = bool(viewer) and not broadcast and not lobby and (settings or {}).get("log_pos", 1) == 1

        lines = [head, ""]
        if log_up:
            lines += [log_block, ""]
        lines += sides
        if broadcast and not lobby:
            lines += ["", self.grid_text()]
        if not log_up:
            lines += ["", log_block]
        if viewer and not broadcast and self.phase == "battle":
            lines.append("\n<i>Нажмите на клетку — идти, на врага — бить 🗡, на себя — блок 🛡</i>")
        return "\n".join(lines)

    def _result_lines(self, clan_id: int) -> List[str]:
        out = []
        for f in self.humans(clan_id):
            k = f"{f.kills}🏴" if f.kills else "🤫"
            d = f"{f.damage_dealt}💢" if f.damage_dealt else "🤫"
            if f.dead:
                out.append(f"⚰️{f.short_name}{k}{d}")
            else:
                out.append(f"{f.emoji} {html.escape(f.name[:13])} {f.life_str} {k}{d}")
        return out

    def result_text(self) -> str:
        r = self.result
        if self.mode == "clash":
            w, l = self.clans[r["winner"]], self.clans[r["loser"]]
            if r.get("draw"):
                lines = [f"🎆 Клеш <b>{html.escape(w['title'])}</b> vs <b>{html.escape(l['title'])}</b> — 🤝 ничья!", ""]
            else:
                lines = [f"🎆 Клеш окончен!", "", f"+{r['d_win']}🎗🎉 {html.escape(w['title'])}"]
            lines += self._result_lines(r["winner"])
            lines += ["", f"🔻{html.escape(l['title'])}"]
            lines += self._result_lines(r["loser"])
            return "\n".join(lines)
        D = self.clans[self.defender_clan]
        w, l = self.clans[r["winner"]], self.clans[r["loser"]]
        w_gain = f"+{r['d_win']}🎗" if r["d_win"] else ""
        l_lose = f"-{r['d_lose']}🎗 " if r["d_lose"] else ""
        lines = [
            f"🎆 Осада <b>{html.escape(D['title'])}</b> окончена!",
            "",
            f"{w_gain}🎉 {html.escape(w['title'])} +{r['loot']}🪙",
        ]
        lines += self._result_lines(r["winner"])
        lines += ["", f"{l_lose}🔻{html.escape(l['title'])} -{r['loot']}🪙"]
        lines += self._result_lines(r["loser"])
        return "\n".join(lines)

    async def update_group_msgs(self):
        if self.phase == "finished":
            return
        text = self.render_siege_text(None, broadcast=True)
        async with self._group_lock:
            for side, cid in (("a", self.attacker_clan), ("d", self.defender_clan)):
                markup = self.lobby_group_kb(side) if self.phase == "lobby" else InlineKeyboardMarkup(inline_keyboard=[])
                mid = self.group_msgs.get(cid)
                try:
                    if mid:
                        await self.bot.edit_message_text(chat_id=cid, message_id=mid, text=text, reply_markup=markup)
                    else:
                        m = await self.bot.send_message(cid, text, reply_markup=markup)
                        self.group_msgs[cid] = m.message_id
                except TelegramBadRequest:
                    pass
                except Exception as e:
                    logger.warning(f"Siege broadcast error to {cid}: {e}")

    def check_timing(self, fighter: Fighter, weapon: dict) -> Optional[str]:
        now = time.time()
        if fighter.timing.get("shock", 0) > now:
            rem = round(fighter.timing["shock"] - now, 1)
            return f"🤕 Вы в шоке после удара! Ждать {rem}с."
        if fighter.timing.get("relax", 0) > now:
            rem = round(fighter.timing["relax"] - now, 1)
            return f"🕙 Слишком часто! Ждать {rem}с."
        wtype = weapon["type"]
        if fighter.timing.get(wtype, 0) > now:
            rem = round(fighter.timing[wtype] - now, 1)
            return f"🕙 {weapon['emoji']} перезаряжается: {rem}с."
        fighter.timing["relax"] = now + weapon.get("relax", 3.0)
        fighter.timing[wtype] = now + weapon.get("repeat", 5.0)
        return None

    async def handle_tap(self, fighter: Fighter, tx: int, ty: int) -> str:
        if self.finished:
            return "Битва уже окончена."
        if self.phase == "lobby":
            return "⏳ Осада ещё не началась."
        if fighter.dead:
            return "✖️ Мертвецы не машут лапками!"

        now = time.time()
        fighter.last_tap_tick = self.tick

        # Нажатие на себя -> Щит
        if tx == fighter.x and ty == fighter.y:
            if not fighter.can_block:
                return "🏹 У этого бойца нет щита!"
            err = self.check_timing(fighter, WEAPONS["shield"])
            if err:
                return err
            fighter.timing["in_block"] = now + WEAPONS["shield"]["block_time"]
            fighter.last_combat = now
            self.schedule_broadcast(0.2, f"on:{fighter.key}")
            self.schedule_broadcast(WEAPONS["shield"]["block_time"] + 0.3, f"off:{fighter.key}")
            return f"🛡 Щит поднят на {WEAPONS['shield']['block_time']}с!"

        # Проверка дружественной цели
        target_f = self.get_fighter_at(tx, ty)
        if target_f and self.is_ally(fighter, target_f):
            return f"🔰 Союзник: {target_f.icon}{target_f.name} ({target_f.hp} HP)"

        # 🏹 Лук: цель на одной линии (до 6 клеток) без преград — стреляем, не подходя
        if fighter.weapon.get("range", 1) > 1 and abs(tx - fighter.x) + abs(ty - fighter.y) > 1:
            shot = self._bow_target(fighter, tx, ty)
            if shot == "f":
                return await self._perform_attack(fighter, target_f=self.get_fighter_at(tx, ty))
            if shot == "m":
                return await self._perform_attack(fighter, target_mat=(tx, ty, self.materials[ty][tx]))

        # Если клетка не соседняя — ищем путь через A*
        if abs(tx - fighter.x) + abs(ty - fighter.y) > 1:
            def is_blocked(cx: int, cy: int) -> bool:
                mat = self.materials[cy][cx]
                if mat and not (mat.name in ("gates", "ladder") and mat.clan_id == fighter.clan_id):
                    return True
                if self.get_fighter_at(cx, cy) is not None:
                    return True
                return False

            path = a_star(self.width, self.height, (fighter.x, fighter.y), (tx, ty), is_blocked)
            if not path:
                fighter.next_pos = None
                return "❌ Туда невозможно добраться!"
            tx, ty = path[0]

        # Проверяем выход через дверь в квесте
        mat = self.materials[ty][tx]
        if self.mode == "quest" and mat and mat.name == "door":
            await self.finish_game(escaped_user=fighter.user_id)
            return "💨 Вы сбежали через дверь!"

        # Атака врага или разрушаемой стены
        target_f = self.get_fighter_at(tx, ty)
        if target_f and not self.is_ally(fighter, target_f):
            return await self._perform_attack(fighter, target_f=target_f)
        if mat and not self._own_passable(mat, fighter):
            return await self._perform_attack(fighter, target_mat=(tx, ty, mat))

        # Резервирование хода
        if self.is_reserved_next(tx, ty, fighter.key):
            return "🕗 Клетка занята другим игроком на следующий ход."

        fighter.next_pos = (tx, ty)
        rem = max(0.1, round(self.next_tick_ts - now, 1))
        return f"🐾 Шаг запланирован. Ход через {rem}с."

    @staticmethod
    def _own_passable(mat: Optional[MaterialObj], f: Fighter) -> bool:
        """Свои ворота/лестницы и 🔄 (только живым бойцам клана, не мобам) — можно наступать."""
        if not mat:
            return False
        if mat.name in ("gates", "ladder"):
            return mat.clan_id == f.clan_id
        if mat.name == "transit":
            return (not f.is_mob) and f.clan_id is not None and mat.clan_id == f.clan_id
        return False

    def _bow_target(self, f: Fighter, tx: int, ty: int) -> Optional[str]:
        """'f' / 'm' — по цели можно стрелять из лука (прямая линия, нет преград), иначе None."""
        if tx != f.x and ty != f.y:
            return None
        dist = abs(tx - f.x) + abs(ty - f.y)
        if dist > f.weapon.get("range", 1):
            return None
        sx = (tx > f.x) - (tx < f.x)
        sy = (ty > f.y) - (ty < f.y)
        cx, cy = f.x + sx, f.y + sy
        while (cx, cy) != (tx, ty):
            if self.materials[cy][cx] or self.get_fighter_at(cx, cy):
                return None
            cx, cy = cx + sx, cy + sy
        tf = self.get_fighter_at(tx, ty)
        if tf:
            return "f" if not self.is_ally(f, tf) else None
        mat = self.materials[ty][tx]
        if mat and not self._own_passable(mat, f):
            return "m"
        return None

    async def _perform_attack(
        self,
        attacker: Fighter,
        target_f: Optional[Fighter] = None,
        target_mat: Optional[Tuple[int, int, MaterialObj]] = None,
    ) -> str:
        weapon = attacker.weapon
        if target_f and target_f.timing.get("invuln", 0) > time.time():
            return f"✨ {target_f.icon}{target_f.name} сейчас неуязвим!"
        err = self.check_timing(attacker, weapon)
        if err:
            return err

        now = time.time()
        dmg = weapon.get("damage", 5)

        if target_f:
            return await self._strike(attacker, target_f, weapon)

        if target_mat:
            mx, my, mat = target_mat
            partner: Optional[MaterialObj] = None
            if mat.name == "transit":
                if attacker.clan_id is not None and attacker.clan_id == mat.clan_id:
                    return "🔄 Свой переход нельзя ломать — только враг."
                if mat.link:
                    partner = self.materials[mat.link[1]][mat.link[0]]
            mat.hp = max(0, mat.hp - dmg)
            if partner and partner.name == "transit":
                partner.hp = mat.hp          # оба конца делят одно здоровье
            msg = f"{attacker.icon}{weapon['emoji']}-{dmg} {mat.hp}{mat.icon}{mat.title}"
            if mat.hp <= 0:
                self.materials[my][mx] = None
                if partner and mat.link:
                    self.materials[mat.link[1]][mat.link[0]] = None
                msg = f"{attacker.icon}💥 Разрушено: {mat.title}" + (" (обе части)!" if partner else "!")
                if mat.name == "throne":
                    self.add_log(msg)
                    await self.finish_game(winner_clan=attacker.clan_id)
                    return msg
            self.add_log(msg)
            return msg

        return "Мимо!"

    async def _strike(self, attacker: Fighter, target_f: Fighter, weapon: dict) -> str:
        """Удар по бойцу (щит, неуязвимость, вампиризм, горение, ярость дракона)."""
        now = time.time()
        dmg = weapon.get("damage", 5)
        attacker.last_combat = now
        target_f.last_combat = now

        if target_f.timing.get("invuln", 0) > now:
            msg = f"{attacker.icon}{weapon['emoji']}✨ {target_f.icon}{target_f.short_name} неуязвим!"
            self.add_log(msg)
            return msg

        if target_f.timing.get("in_block", 0) > now:
            attacker.fight_events["hit_blocked"] = now
            target_f.fight_events["i_blocked"] = now
            msg = f"{attacker.icon}🛡 {target_f.hp}{target_f.icon}{target_f.short_name}"
            self.add_log(msg)
            return msg

        actual_dmg = min(dmg, target_f.hp)
        target_f.hp -= actual_dmg
        attacker.damage_dealt += actual_dmg
        if target_f.mob_type != "dragon":  # босса нельзя «залочить» шоком
            target_f.timing["shock"] = now + weapon.get("shock", 3.0)
        attacker.fight_events["hit_success"] = now
        target_f.fight_events["i_got_hit"] = now

        extra = ""
        # Вампир: высасывает 1 ❤️ у игрока (если удар не заблокирован щитом)
        if attacker.mob_type == "vampire" and not target_f.is_mob and target_f.hp > 0:
            target_f.hp -= 1
            attacker.hp = min(attacker.initial_hp, attacker.hp + 1)
            extra += " 🩸-1"
        # Огонь дракона: накладывает горение
        if weapon.get("burn") and target_f.hp > 0 and not target_f.is_mob:
            target_f.timing["burn_until"] = now + weapon["burn"]
            target_f.burn_by = attacker.key
            extra += "🔥"
        # Дракон впадает в ярость на 10 ❤️
        if target_f.mob_type == "dragon" and not target_f.enraged and 0 < target_f.hp <= DRAGON_RAGE_HP:
            target_f.enraged = True
            target_f.timing["invuln"] = now + DRAGON_RAGE_SECONDS
            self.add_log(f"🐉💢 Дракон в ярости! Неуязвим {int(DRAGON_RAGE_SECONDS)}с!")

        if target_f.hp <= 0:
            target_f.hp = 0
            target_f.dead = True
            target_f.deaths += 1
            attacker.kills += 1
            gain_txt = loss_txt = ""
            if not attacker.is_mob and not target_f.is_mob and attacker.user_id and target_f.user_id:
                u1 = db.get_user(attacker.user_id)
                u2 = db.get_user(target_f.user_id)
                if u1 and u2:
                    da, _ = calculate_elo(u1["castle_score"], u2["castle_score"], k=4)
                    loss = min(da, u2["castle_score"])
                    db.add_user_item(attacker.user_id, "castle_score", da)
                    db.add_user_item(target_f.user_id, "castle_score", -loss)
                    gain_txt = f"+{da}🎗 "
                    loss_txt = f" -{loss}🎗" if loss else ""

            msg = f"{gain_txt}{attacker.icon}{weapon['emoji']}-{actual_dmg}{extra} ☠️0 ⚰️{target_f.short_name}{loss_txt}"
            self.add_log(msg)
            await self._on_kill(attacker, target_f)
            return msg

        msg = f"{attacker.icon}{weapon['emoji']}-{actual_dmg}{extra}💔{target_f.hp}{target_f.icon}{target_f.short_name}"
        self.add_log(msg)
        return msg

    async def _process_burns(self):
        """Горение: в конце срока дебафф снимает 5 ❤️ и пропадает."""
        now = time.time()
        for f in list(self.fighters.values()):
            until = f.timing.get("burn_until", 0)
            if not until or until > now:
                continue
            f.timing["burn_until"] = 0
            if f.dead or f.hp <= 0 or self.finished:
                continue
            src = self.fighters.get(f.burn_by or "") or f
            dmg = min(BURN_DAMAGE, f.hp)
            f.hp -= dmg
            if src is not f:
                src.damage_dealt += dmg
            if f.hp <= 0:
                f.hp = 0
                f.dead = True
                f.deaths += 1
                if src is not f:
                    src.kills += 1
                self.add_log(f"🔥-{dmg} ☠️0 ⚰️{f.short_name}")
                await self._on_kill(src, f)
            else:
                self.add_log(f"🔥-{dmg}💔{f.hp}{f.icon}{f.short_name}")

    async def _on_kill(self, killer: Fighter, target: Fighter):
        if target.is_mob and self.mode == "arena" and target.mob_type:
            respawn = MOBS_BOOK[target.mob_type].get("respawn", 25.0)
            if respawn > 0:
                asyncio.create_task(self._respawn_mob(target.mob_type, respawn))
        elif not target.is_mob and target.user_id:
            try:
                await self.bot.send_message(
                    target.user_id,
                    f"☠️ Вас победил <b>{killer.icon}{killer.short_name}</b>!",
                )
            except Exception:
                pass
            if self.mode == "quest":
                await self.finish_game(winner_clan=-1)
            elif self.is_war:
                await self._check_team_wipe()
            elif self.mode == "duel":
                await self.finish_game(winner_clan=killer.clan_id)

        if self.mode == "quest":
            mobs_alive = [f for f in self.fighters.values() if f.is_mob and not f.dead]
            if not mobs_alive:
                await self.finish_game(winner_clan=1)

    async def _respawn_mob(self, mob_type: str, delay: float):
        await asyncio.sleep(delay)
        if not self.finished:
            self.add_mob(mob_type)

    async def _check_team_wipe(self):
        if not self.is_war:
            return
        atk_alive = any(not f.dead and f.clan_id == self.attacker_clan for f in self.fighters.values())
        def_alive = any(not f.dead and f.clan_id == self.defender_clan for f in self.fighters.values())
        if not atk_alive:
            await self.finish_game(winner_clan=self.defender_clan)
        elif not def_alive:
            await self.finish_game(winner_clan=self.attacker_clan)

    async def finish_game(self, winner_clan: Optional[int] = None, escaped_user: Optional[int] = None):
        if self.finished:
            return
        self.stop()

        if self.mode == "quest":
            for f in self.fighters.values():
                if not f.is_mob and f.user_id:
                    if escaped_user == f.user_id:
                        txt = "💨 Вы бежали быстрее лесных 🐿Белок! Ваша скорость спасает вашу жизнь, честь и достоинство настоящего воина! +5🪙"
                        db.add_user_item(f.user_id, "money", 5)
                    elif winner_clan == 1:
                        txt = "🗡 Бандиты пережили не лучший день своей жизни. Уходите, не мешайте 🐀Крысам ужинать! Награда: +15🪙 и +5🎗"
                        db.add_user_item(f.user_id, "money", 15)
                        db.add_user_item(f.user_id, "castle_score", 5)
                    else:
                        txt = "🙀 Убирайтесь с улицы до темноты, пока не вернулись 🐀Крысы и не начали ужинать."
                    try:
                        await self.bot.send_message(
                            f.user_id, txt,
                            reply_markup=InlineKeyboardMarkup(inline_keyboard=[[
                                InlineKeyboardButton(text="🏚 <- Домой", callback_data="pm:menu")]]))
                    except Exception:
                        pass

        elif self.mode == "clash":
            await self._finish_clash(winner_clan)

        elif self.mode == "attack" and self.attacker_clan and self.defender_clan:
            atk = db.get_clan(self.attacker_clan)
            dfn = db.get_clan(self.defender_clan)
            if atk and dfn:
                min_lvl = min(atk["level"] + 1, dfn["level"])
                max_loot = max(5, (min_lvl ** 2) * 2)
                won = winner_clan == self.attacker_clan
                if won:
                    loot = min(max_loot, dfn["money"])
                    w_id, l_id, w_clan, l_clan = self.attacker_clan, self.defender_clan, atk, dfn
                else:
                    loot = math.ceil(min(max_loot, atk["money"]) / 5)
                    w_id, l_id, w_clan, l_clan = self.defender_clan, self.attacker_clan, dfn, atk
                db.add_clan_item(l_id, "money", -loot)
                db.add_clan_item(w_id, "money", loot)
                d_win, _ = calculate_elo(w_clan["castle_score"], l_clan["castle_score"], k=4)
                d_lose = min(d_win, l_clan["castle_score"])
                db.add_clan_item(w_id, "castle_score", d_win)
                db.add_clan_item(l_id, "castle_score", -d_lose)
                db.log_stat(self.attacker_clan, "atk_win" if won else "atk_lose")
                db.log_stat(self.defender_clan, "def_lose" if won else "def_win")

                self.result = {"winner": w_id, "loser": l_id, "loot": loot, "d_win": d_win, "d_lose": d_lose}
                self.phase = "finished"
                if not self.clans:
                    self.clans = {self.attacker_clan: self._clan_info(self.attacker_clan),
                                  self.defender_clan: self._clan_info(self.defender_clan)}
                await self.broadcast(final=True)    # итог в ЛС бойцам (правкой, без новых сообщений)
                kb = InlineKeyboardMarkup(inline_keyboard=[
                    [
                        InlineKeyboardButton(text="🏆 Топ Кланов", callback_data="clan:rating"),
                        InlineKeyboardButton(text="⚙️ Крепость", callback_data="clan:castle"),
                    ],
                    [
                        InlineKeyboardButton(text="🏯 <- Меню", callback_data="clan:menu"),
                        InlineKeyboardButton(text="🪓 Атаковать", callback_data="clan:attack_list"),
                    ],
                ])
                text = self.result_text()
                # В группе остаётся ровно одно сообщение: живую трансляцию убираем, шлём итог.
                async with self._group_lock:
                    for cid in (self.attacker_clan, self.defender_clan):
                        mid = self.group_msgs.get(cid)
                        if mid:
                            try:
                                await self.bot.delete_message(chat_id=cid, message_id=mid)
                            except Exception:
                                pass
                        try:
                            await self.bot.send_message(cid, text, reply_markup=kb)
                        except Exception:
                            pass

        GAMES.pop(self.game_id, None)

    async def _finish_clash(self, winner_clan: Optional[int]):
        a, d = self.attacker_clan, self.defender_clan
        draw = winner_clan not in (a, d)
        w_id = a if draw else winner_clan
        l_id = d if w_id == a else a
        if not draw:
            db.add_clan_item(w_id, "castle_score", CLASH_RIBBONS)   # награда клану — ленты 🎗
            db.log_stat(w_id, "clash_win")
            db.log_stat(l_id, "clash_lose")
        self.result = {"winner": w_id, "loser": l_id, "loot": 0, "draw": draw,
                       "d_win": 0 if draw else CLASH_RIBBONS, "d_lose": 0}
        self.phase = "finished"
        if not self.clans:
            self.clans = {a: self._clan_info(a), d: self._clan_info(d)}
        await self.broadcast(final=True)
        kb = InlineKeyboardMarkup(inline_keyboard=[
            [InlineKeyboardButton(text="🏆 Топ Кланов", callback_data="clan:rating"),
             InlineKeyboardButton(text="⚙️ Крепость", callback_data="clan:castle")],
            [InlineKeyboardButton(text="🏯 <- Меню", callback_data="clan:menu"),
             InlineKeyboardButton(text="🚩⚔️ Клеш", callback_data="clan:clash")],
        ])
        text = self.result_text()
        async with self._group_lock:
            for cid in (a, d):
                mid = self.group_msgs.get(cid)
                if mid:
                    try:
                        await self.bot.delete_message(chat_id=cid, message_id=mid)
                    except Exception:
                        pass
                try:
                    await self.bot.send_message(cid, text, reply_markup=kb)
                except Exception:
                    pass

    async def _on_tick(self) -> bool:
        """Хук тика. True — игра закончилась."""
        if self.mode == "clash" and time.time() > self.battle_deadline:
            def side(cid):
                fs = [f for f in self.fighters.values() if f.clan_id == cid and not f.dead]
                return len(fs), sum(f.hp for f in fs)
            sa, sd = side(self.attacker_clan), side(self.defender_clan)
            self.add_log("⌛ Время вышло!")
            winner = self.attacker_clan if sa > sd else self.defender_clan if sd > sa else None
            await self.finish_game(winner_clan=winner)
            return True
        if self.mode == "attack" and time.time() > self.battle_deadline:
            self.add_log("⌛ Время вышло — крепость выстояла!")
            await self.finish_game(winner_clan=self.defender_clan)
            return True
        return False

    def _regen_step(self):
        """На любой арене: 30 с без ударов/блока (удары по предметам не мешают) → +5 ❤️, не выше максимума."""
        now = time.time()
        for f in self.fighters.values():
            if f.dead or not f.regen or f.mob_type == "dragon" or f.hp >= f.initial_hp:
                continue
            if f.timing.get("burn_until", 0) > now:
                continue
            if now - f.last_combat >= REGEN_SECONDS:
                gain = min(REGEN_HP, f.initial_hp - f.hp)
                f.hp += gain
                f.last_combat = now          # следующие +5 — ещё через 30 с покоя
                if not f.is_mob:
                    self.add_log(f"💚 {f.icon}{f.short_name} +{gain}❤️")

    async def _effects_step(self):
        await self._process_burns()
        self._regen_step()

    async def _on_move(self, f: Fighter):
        """Хук: боец закончил ход."""
        return None

    def _transit_step(self):
        """🔄 Боец, вставший на переход на прошлом ходу, на этом ходу оказывается у его пары."""
        for f in list(self.fighters.values()):
            if not f.transit_to:
                continue
            dx, dy = f.transit_to
            here = self.materials[f.y][f.x] if (0 <= f.y < self.height and 0 <= f.x < self.width) else None
            dest = self.materials[dy][dx]
            if f.dead or not here or here.name != "transit" or not dest or dest.name != "transit":
                f.transit_to = None          # переход разрушен или боец погиб
                continue
            if self.get_fighter_at(dx, dy) is not None:
                continue                     # выход занят союзником — ждём следующий ход
            f.x, f.y = dx, dy
            f.next_pos = None
            f.transit_to = None
            self.add_log(f"🔄 {f.icon}{f.short_name} вышел из перехода")

    async def _tick_loop(self):
        try:
            while not self.finished:
                self.tick += 1
                self.next_tick_ts = time.time() + TICK_SECONDS
                self._transit_step()
                for f in list(self.fighters.values()):
                    if not f.dead and f.next_pos:
                        nx, ny = f.next_pos
                        mat = self.materials[ny][nx]
                        if mat and mat.name == "ladder":
                            # 🪜 союзник перепрыгивает лестницу за один ход
                            lx, ly = nx + (nx - f.x), ny + (ny - f.y)
                            if (0 <= lx < self.width and 0 <= ly < self.height
                                    and self.materials[ly][lx] is None and self.get_fighter_at(lx, ly) is None):
                                f.x, f.y = lx, ly
                        elif (mat is None or self._own_passable(mat, f)) and self.get_fighter_at(nx, ny) is None:
                            f.x, f.y = nx, ny
                            if mat and mat.name == "transit" and mat.link:
                                f.transit_to = mat.link
                                self.add_log(f"🔄 {f.icon}{f.short_name} входит в переход")
                        f.next_pos = None
                        await self._on_move(f)
                        if self.finished:
                            return
                if await self._on_tick():
                    return
                await self.broadcast()
                if self.mode in ("attack", "clash", "dungeon") and self.tick % GROUP_UPDATE_EVERY == 0:
                    await self.update_group_msgs()
                await asyncio.sleep(TICK_SECONDS)
        except asyncio.CancelledError:
            pass

    async def _ai_loop(self):
        try:
            while not self.finished:
                await asyncio.sleep(0.8)
                if self.finished:
                    break
                await self._effects_step()
                for mob in list(self.fighters.values()):
                    if self.finished:
                        break
                    if not mob.is_mob or mob.dead:
                        continue
                    await self._ai_step(mob)
        except asyncio.CancelledError:
            pass

    # ------------------------------------------------------------------
    # ИИ мобов (триггеры и действия — как в aiStrategy.js архива)
    # триггеры: always, hp, enemies, friends, hit_success, hit_blocked, i_blocked,
    #           i_got_hit, last_combat, dead_end, % (шанс), «!» перед именем — отрицание
    # действия: move_closer, move_away, attack, block, attack-block, block-attack, stop_move
    # ------------------------------------------------------------------

    def _escape_cell(self, mob: Fighter, enemies: List[Fighter]) -> Optional[Tuple[int, int]]:
        best, best_score = None, -1.0
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            nx, ny = mob.x + dx, mob.y + dy
            if not (0 <= nx < self.width and 0 <= ny < self.height):
                continue
            if self.materials[ny][nx] is not None or self.get_fighter_at(nx, ny) is not None:
                continue
            ways = sum(
                1 for ax, ay in ((1, 0), (-1, 0), (0, 1), (0, -1))
                if 0 <= nx + ax < self.width and 0 <= ny + ay < self.height
                and self.materials[ny + ay][nx + ax] is None
            )
            score = sum(math.hypot(e.x - nx, e.y - ny) for e in enemies) + ways * 0.01
            if score > best_score and score > 1:
                best, best_score = (nx, ny), score
        return best

    def _triggers_ok(self, mob: Fighter, triggers: list, enemies: List[Fighter], friends: List[Fighter],
                     escape: Optional[Tuple[int, int]], now: float) -> bool:
        events = ("hit_success", "hit_blocked", "i_blocked", "i_got_hit")
        for trig in triggers:
            raw = str(trig[0])
            neg = raw.startswith("!")
            name = raw.lstrip("!").lower().replace("allways", "always")
            if name == "always":
                continue
            if name == "%":
                if random.random() * 100 > float(trig[1]):
                    return False
                continue
            if name == "hp":
                ok = mob.hp <= trig[1]
            elif name in ("enemies", "friends"):
                group = enemies if name == "enemies" else friends
                r_dist, r_cnt = trig[1], (trig[2] if len(trig) > 2 else 1)
                ok = sum(1 for e in group if abs(e.x - mob.x) + abs(e.y - mob.y) <= r_dist) >= r_cnt
            elif name in events:
                ok = mob.fight_events.get(name, 0) > now - 5.0
            elif name == "last_combat":
                last = max((mob.fight_events.get(e, 0) for e in events), default=0)
                ok = now > last + float(trig[1])
            elif name == "dead_end":
                ok = escape is None
            else:
                continue
            if neg:
                ok = not ok
            if not ok:
                return False
        return True

    async def _do_action(self, mob: Fighter, act: list, nearest: Fighter, dist: int,
                         escape: Optional[Tuple[int, int]], now: float):
        name = str(act[0]).lower()
        fresh_move = mob.last_tap_tick != self.tick
        if name == "stop_move":
            mob.next_pos = None
        elif name == "move_closer":
            if dist > 1 and fresh_move:
                await self.handle_tap(mob, nearest.x, nearest.y)
        elif name == "move_away":
            if escape and fresh_move:
                await self.handle_tap(mob, escape[0], escape[1])
        elif name in ("attack", "block", "attack-block", "block-attack"):
            if mob.timing.get("relax", 0) > now or mob.timing.get("shock", 0) > now:
                return
            if name == "attack-block":
                name = "block" if mob.timing.get("attack", 0) > now else "attack"
            elif name == "block-attack":
                name = "attack" if mob.timing.get("block", 0) > now else "block"
            if name == "attack":
                if dist == 1:
                    await self.handle_tap(mob, nearest.x, nearest.y)
            elif mob.can_block:
                await self.handle_tap(mob, mob.x, mob.y)

    async def _run_strategy(self, mob: Fighter):
        enemies = [f for f in self.fighters.values() if not f.dead and not self.is_ally(mob, f)]
        if not enemies:
            return
        enemies.sort(key=lambda e: abs(e.x - mob.x) + abs(e.y - mob.y))
        nearest = enemies[0]
        dist = abs(nearest.x - mob.x) + abs(nearest.y - mob.y)
        friends = [f for f in self.fighters.values() if not f.dead and f is not mob and self.is_ally(mob, f)]
        escape = self._escape_cell(mob, enemies)
        now = time.time()
        strategy = mob.strategy or [{"triggers": [["always"]], "actions": [["move_closer"], ["attack"]]}]
        for rule in strategy:
            if not self._triggers_ok(mob, rule.get("triggers", []), enemies, friends, escape, now):
                continue
            for act in rule.get("actions", []):
                await self._do_action(mob, act, nearest, dist, escape, now)
            break

    async def _ai_step(self, mob: Fighter):
        await self._run_strategy(mob)


class DungeonGame(BattleGame):
    """🧌 Подземелье: кооперативный рейд клана (от 3 бойцов) на монстров и дракона."""

    def __init__(self, game_id: str, clan_id: int, clan_title: str, bot: Bot):
        h, w = len(DUNGEON_MAP), len(DUNGEON_MAP[0])
        grid: List[List[Optional[dict]]] = [[None] * w for _ in range(h)]
        portal: Tuple[int, int] = (0, 0)
        spots: Dict[str, List[Tuple[int, int]]] = {}
        deco: Dict[Tuple[int, int], str] = {}
        for y, row in enumerate(DUNGEON_MAP):
            for x, ch in enumerate(row):
                if ch in DUNGEON_WALLS:
                    kind = DUNGEON_WALLS[ch]
                    grid[y][x] = {"name": kind, **MATERIALS_BOOK[kind]}
                elif ch == "@":
                    portal = (x, y)
                elif ch in DUNGEON_MOB_CODES:
                    spots.setdefault(DUNGEON_MOB_CODES[ch], []).append((x, y))
                elif ch in DUNGEON_DECO:
                    deco[(x, y)] = DUNGEON_DECO[ch]
        super().__init__(game_id, "dungeon", "🧌 Подземелье", "", bot, grid=grid)
        self.portal = portal
        self.mob_spots = spots
        self.deco = deco
        self.dungeon_clan = clan_id
        self.clan_title = clan_title
        self.phase = "lobby"
        self.logs = []
        self.earned: Dict[int, int] = {}   # user_id -> 🎗, полученные за убийства
        self.final_text = ""

    # ---- спавн ----

    def _spawn_cell(self, clan_id: Optional[int]) -> Tuple[int, int]:
        px, py = self.portal or (0, 0)
        cells = sorted(
            (abs(x - px) + abs(y - py), x, y)
            for y in range(self.height) for x in range(self.width)
            if self.materials[y][x] is None
        )
        for _, x, y in cells:
            if self.get_fighter_at(x, y) is None:
                return x, y
        return px, py

    def _empty_glyph(self, x: int, y: int) -> str:
        if self._is_portal(x, y):
            return "🌀"
        return self.deco.get((x, y), DUNGEON_FLOOR)

    def _cell_label_empty(self, x: int, y: int) -> str:
        return self._empty_glyph(x, y)

    def _random_far_cell(self) -> Tuple[int, int]:
        px, py = self.portal or (0, 0)
        cells = [
            (x, y) for y in range(self.height) for x in range(self.width)
            if self.materials[y][x] is None and self.get_fighter_at(x, y) is None
            and abs(x - px) + abs(y - py) >= 6
        ]
        return random.choice(cells) if cells else self.find_empty_cell()

    def spawn_mobs(self):
        for mtype, n in DUNGEON_COUNTS.items():
            pool = list(self.mob_spots.get(mtype, []))
            random.shuffle(pool)
            for _ in range(n):
                pos = pool.pop() if pool else self._random_far_cell()
                self.add_mob(mtype, clan_id=MOB_TEAM, pos=pos)

    # ---- лобби ----

    def enter_lobby(self):
        self.phase = "lobby"
        self.lobby_deadline = time.time() + DUNGEON_LOBBY_SECONDS
        self.logs = []
        self._lobby_task = asyncio.create_task(self._lobby_loop())

    def can_start_early(self) -> bool:
        hs = self.humans()
        return len(hs) >= DUNGEON_MIN_PLAYERS and all(f.key in self.ready for f in hs)

    async def _lobby_loop(self):
        try:
            while self.phase == "lobby" and not self.finished:
                left = self.lobby_deadline - time.time()
                if left <= 0:
                    await self.begin_dungeon()
                    break
                await self.update_group_msgs()
                await self.broadcast()
                await asyncio.sleep(min(10.0, max(1.0, left)))
        except asyncio.CancelledError:
            pass

    async def toggle_ready(self, key: str):
        if key in self.ready:
            self.ready.discard(key)
        else:
            self.ready.add(key)
        if self.can_start_early():
            await self.begin_dungeon()
        else:
            await self.broadcast()
            await self.update_group_msgs()

    async def begin_dungeon(self):
        if self.phase != "lobby" or self.finished:
            return
        n = len(self.humans())
        if n < DUNGEON_MIN_PLAYERS:
            return await self.cancel_lobby(
                f"Подземелье отменено: нужно минимум {DUNGEON_MIN_PLAYERS} человека, собралось {n}.")
        self.phase = "battle"
        self.battle_deadline = time.time() + DUNGEON_BATTLE_SECONDS
        self.ready.clear()
        self.spawn_mobs()
        self.logs = []
        self.add_log("🌀 <i>Герои вошли в Подземелье!</i>")
        if self._lobby_task and self._lobby_task is not asyncio.current_task():
            self._lobby_task.cancel()
        self.start()
        await self.update_group_msgs()
        await self.broadcast()

    async def cancel_lobby(self, reason: str):
        if self.finished:
            return
        self.stop()
        self.phase = "finished"
        text = f"🧌 <b>Подземелье клана {html.escape(self.clan_title)}</b>\n\n{reason}"
        self.final_text = text
        empty = InlineKeyboardMarkup(inline_keyboard=[])
        targets = list(self.group_msgs.items())
        targets += [(f.user_id, f.msg_id) for f in self.humans() if f.msg_id]
        for chat_id, mid in targets:
            try:
                await self.bot.edit_message_text(chat_id=chat_id, message_id=mid, text=text, reply_markup=empty)
            except Exception:
                pass
        GAMES.pop(self.game_id, None)

    async def on_player_left(self):
        if self.finished:
            return
        if self.phase == "lobby":
            if not self.humans():
                return await self.cancel_lobby("Подземелье отменено: все бойцы ушли.")
            if self.can_start_early():
                return await self.begin_dungeon()
            await self.update_group_msgs()
        elif self.phase == "battle":
            if not self.humans():
                return await self.finish_dungeon(False, "Все бойцы покинули Подземелье.")
            await self._check_dungeon_end()

    # ---- клавиатуры ----

    def dungeon_group_kb(self) -> InlineKeyboardMarkup:
        label = f"🕘{self._clock(self.lobby_deadline - time.time())} 🧌 Войти в Подземелье"
        return InlineKeyboardMarkup(inline_keyboard=[[
            InlineKeyboardButton(text=label, url=f"https://t.me/{BOT_USERNAME}?start=dungeon_{self.game_id}")
        ]])

    def dungeon_pm_kb(self, viewer: Fighter) -> InlineKeyboardMarkup:
        settings = db.get_user(viewer.user_id) if viewer.user_id else None
        log_up = (settings or {}).get("log_pos", 1) == 1
        ready = viewer.key in self.ready
        return InlineKeyboardMarkup(inline_keyboard=[
            [
                InlineKeyboardButton(text=f"{viewer.emoji} {viewer.name[:12]}", callback_data="siege:me"),
                InlineKeyboardButton(text="⬆️" if log_up else "⬇️", callback_data="siege:log"),
                InlineKeyboardButton(text="💡", callback_data="dg:hint"),
            ],
            [InlineKeyboardButton(text="✅ Готов" if ready else "❓ Готовность ❓",
                                  callback_data=f"dg:ready:{self.game_id}")],
            [InlineKeyboardButton(
                text=f"⏳{self._clock(self.lobby_deadline - time.time())} Уйти ➡️",
                callback_data=f"leave_game:{self.game_id}",
            )],
        ])

    def render_kb(self, viewer: Fighter) -> InlineKeyboardMarkup:
        if self.phase == "lobby":
            return self.dungeon_pm_kb(viewer)
        return super().render_kb(viewer)

    # ---- тексты ----

    def _mobs_status(self) -> str:
        parts = []
        for mtype in ("dragon", "vampire", "zombie", "ogre"):
            group = [f for f in self.fighters.values() if f.mob_type == mtype]
            if not group:
                continue
            emoji = MOBS_BOOK[mtype]["emoji"]
            if mtype == "dragon":
                d = group[0]
                if d.dead:
                    parts.append(f"{emoji}☠️")
                else:
                    rage = "✨" if d.timing.get("invuln", 0) > time.time() else ""
                    parts.append(f"{emoji}{d.hp}/{d.initial_hp}❤️{rage}")
            else:
                alive = sum(1 for f in group if not f.dead)
                parts.append(f"{emoji}{alive}/{len(group)}")
        return "  ".join(parts)

    def _player_lines(self) -> List[str]:
        out = []
        for f in self.humans():
            kills = f" {f.kills}🏴" if f.kills else ""
            out.append(f"{f.icon}{f.short_name} {f.life_str}{kills} {f.damage_dealt}💢")
        return out

    def _lobby_text(self) -> str:
        left = self._clock(self.lobby_deadline - time.time())
        hs = self.humans()
        monsters = "  ".join(f"{MOBS_BOOK[t]['emoji']}×{n}" for t, n in DUNGEON_COUNTS.items())
        lines = [
            f"🕯🧌 <b>Подземелье клана {html.escape(self.clan_title)}</b> 🕯 ! ⏳{left}",
            "<i>Сырые своды, запах гари и костей… Где-то глубже спит дракон.</i>",
            "",
            f"👥 Бойцов: {len(hs)} (нужно от {DUNGEON_MIN_PLAYERS})",
            f"👹 {monsters}",
            f"🏆 За победу: {DUNGEON_REWARD_COINS}🪙 каждому, клану +{DUNGEON_REWARD_CLAN_COINS}🪙 +{DUNGEON_REWARD_SCROLLS}📜",
            "",
        ]
        for f in hs:
            u = db.get_user(f.user_id) if f.user_id else None
            ready = " ✅" if f.key in self.ready else ""
            cls = HERO_CLASSES.get(f.hero_class or "warrior", HERO_CLASSES["warrior"])["emoji"]
            lines.append(f"⚔️{f.emoji}{cls} <code>{html.escape(f.name[:20])}</code> {(u or {}).get('castle_score', 0)}🎗{ready}")
        lines += ["", "🗺 <i>План Подземелья:</i>", self.grid_text(), "<i>🪦🗿 — непробиваемы, 🧱📦 — можно сломать</i>"]
        if self.logs:
            lines += ["", "💬<b>Чат:</b>"] + self.logs[-6:]
        return "\n".join(lines)

    def _battle_text(self, viewer: Optional[Fighter]) -> str:
        broadcast = viewer is None
        left = self._clock(self.battle_deadline - time.time())
        clock = CLOCK_EMOJIS[self.tick % len(CLOCK_EMOJIS)]
        head = f"{'🎥' if broadcast else ''}🕯🧌 <b>Подземелье клана {html.escape(self.clan_title)}</b> 🕯 {clock} ⏳{left}"
        log_block = "\n".join(self.logs[-5:]) or "…"
        settings = db.get_user(viewer.user_id) if (viewer and viewer.user_id) else None
        log_up = bool(viewer) and (settings or {}).get("log_pos", 1) == 1
        lines = [head, ""]
        if log_up:
            lines += [log_block, ""]
        lines += [self._mobs_status(), ""] + self._player_lines() + ["", self.grid_text()]
        if not log_up:
            lines += ["", log_block]
        if viewer:
            lines.append("\n<i>Нажмите на клетку — идти, на врага — бить 🗡, на себя — блок 🛡. "
                         "Кнопки показывают 8 колонок рядом с вами.</i>")
        return "\n".join(lines)

    def render_text(self, viewer: Fighter) -> str:
        if self.phase == "finished" and self.final_text:
            return self.final_text
        if self.phase == "lobby":
            return self._lobby_text()
        return self._battle_text(viewer)

    async def update_group_msgs(self):
        if self.phase == "finished":
            return
        cid = self.dungeon_clan
        async with self._group_lock:
            if self.phase == "lobby":
                text, markup = self._lobby_text(), self.dungeon_group_kb()
            else:
                text, markup = self._battle_text(None), InlineKeyboardMarkup(inline_keyboard=[])
            mid = self.group_msgs.get(cid)
            try:
                if mid:
                    await self.bot.edit_message_text(chat_id=cid, message_id=mid, text=text, reply_markup=markup)
                else:
                    m = await self.bot.send_message(cid, text, reply_markup=markup)
                    self.group_msgs[cid] = m.message_id
            except TelegramBadRequest:
                pass
            except Exception as e:
                logger.warning(f"Dungeon broadcast error to {cid}: {e}")

    # ---- ИИ монстров ----

    async def _on_tick(self) -> bool:
        if self.phase == "battle" and time.time() > self.battle_deadline:
            self.add_log("⌛ Время вышло!")
            await self.finish_dungeon(False, "Время вышло — Подземелье поглотило героев.")
            return True
        return False

    async def _dragon_attack(self, dragon: Fighter) -> bool:
        """Огонь бьёт по 4 соседним клеткам (крест) вокруг дракона. True — дракон дохнул."""
        cells = {(dragon.x + dx, dragon.y + dy) for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1))}
        victims = [f for f in self.fighters.values()
                   if not f.dead and not self.is_ally(dragon, f) and (f.x, f.y) in cells]
        if not victims:
            return False
        if dragon.timing.get("in_block", 0) > time.time() or self.check_timing(dragon, dragon.weapon):
            return False
        self.add_log("🐉🔥 Дракон дышит огнём!")
        for v in victims:
            if self.finished:
                return True
            await self._strike(dragon, v, dragon.weapon)
        return True

    async def _ai_step(self, mob: Fighter):
        enemies = [f for f in self.fighters.values() if not f.dead and not self.is_ally(mob, f)]
        if not enemies:
            return
        nearest = min(enemies, key=lambda e: abs(e.x - mob.x) + abs(e.y - mob.y))
        dist = abs(nearest.x - mob.x) + abs(nearest.y - mob.y)
        now = time.time()
        aggro = DRAGON_AGGRO if mob.mob_type == "dragon" else DUNGEON_AGGRO
        # монстр просыпается, если герой рядом или по нему ударили, и какое-то время преследует
        if dist <= aggro or mob.fight_events.get("i_got_hit", 0) > now - 12 or mob.fight_events.get("i_blocked", 0) > now - 12:
            mob.timing["awake"] = now + DUNGEON_AWAKE_SECONDS
        if mob.timing.get("awake", 0) <= now:
            return
        if mob.mob_type == "dragon" and await self._dragon_attack(mob):
            return
        await self._run_strategy(mob)

    async def _on_kill(self, killer: Fighter, target: Fighter):
        if target.is_mob:
            if target.mob_type == "dragon":
                self.add_log("🐉☠️ Дракон повержен!")
                self.exit_portal = (target.x, target.y)
                self.add_log("🌀 На месте дракона открылся портал — это выход!")
            reward = MOBS_BOOK.get(target.mob_type or "", {}).get("reward", 0)
            if reward and killer and not killer.is_mob and killer.user_id:
                db.add_user_item(killer.user_id, "castle_score", reward)
                self.earned[killer.user_id] = self.earned.get(killer.user_id, 0) + reward
                self.add_log(f"+{reward}🎗 {killer.icon}{killer.short_name}")
        elif target.user_id:
            try:
                await self.bot.send_message(
                    target.user_id, f"☠️ Вас победил <b>{killer.icon}{killer.short_name}</b>!")
            except Exception:
                pass
        await self._check_dungeon_end()

    async def _on_move(self, f: Fighter):
        if (self.phase == "battle" and self.exit_portal == (f.x, f.y)
                and not f.is_mob and not f.dead and f.user_id):
            if DUNGEON_EXIT_NEEDS_ALL_MOBS and any(m.is_mob and not m.dead for m in self.fighters.values()):
                self.add_log("🌀 Портал закрыт: сначала убейте всех монстров!")
                return
            self.add_log(f"🌀 {f.icon}{f.short_name} шагнул в портал — Подземелье пройдено!")
            await self.finish_dungeon(True)

    async def _check_dungeon_end(self):
        if self.finished or self.phase != "battle":
            return
        if not any(not f.dead for f in self.humans()):
            await self.finish_dungeon(False, "Все герои пали.")

    async def finish_dungeon(self, victory: bool, reason: str = ""):
        if self.finished:
            return
        self.stop()
        self.phase = "finished"
        title = html.escape(self.clan_title)
        humans = self.humans()
        if victory:
            lines = ["🏆 <b>Подземелье пройдено!</b>", f"🏯 {title}", "",
                     f"+{DUNGEON_REWARD_COINS}🪙 каждому, клану +{DUNGEON_REWARD_CLAN_COINS}🪙 +{DUNGEON_REWARD_SCROLLS}📜:"]
            for f in humans:
                db.add_user_item(f.user_id, "money", DUNGEON_REWARD_COINS)
                rib = self.earned.get(f.user_id, 0)
                mark = "⚰️" if f.dead else f.emoji
                lines.append(f"{mark} <code>{html.escape(f.name[:13])}</code> +{DUNGEON_REWARD_COINS}🪙"
                             + (f" +{rib}🎗" if rib else "") + f" {f.kills}🏴{f.damage_dealt}💢")
            db.add_clan_item(self.dungeon_clan, "money", DUNGEON_REWARD_CLAN_COINS)
            db.add_clan_item(self.dungeon_clan, "scroll", DUNGEON_REWARD_SCROLLS)
            db.log_stat(self.dungeon_clan, "dungeon_win")
        else:
            lines = ["💀 <b>Подземелье не пройдено</b>", f"🏯 {title}", "", reason, ""]
            for f in humans:
                rib = self.earned.get(f.user_id, 0)
                mark = "⚰️" if f.dead else f.emoji
                lines.append(f"{mark} <code>{html.escape(f.name[:13])}</code>"
                             + (f" +{rib}🎗" if rib else "") + f" {f.kills}🏴{f.damage_dealt}💢")
            db.log_stat(self.dungeon_clan, "dungeon_lose")
        self.final_text = "\n".join(lines)
        await self.broadcast(final=True)
        kb = InlineKeyboardMarkup(inline_keyboard=[[
            InlineKeyboardButton(text="🏯 <- Меню", callback_data="clan:menu"),
            InlineKeyboardButton(text="🧌 Подземелье", callback_data="clan:dungeon"),
        ]])
        async with self._group_lock:
            cid = self.dungeon_clan
            mid = self.group_msgs.get(cid)
            if mid:
                try:
                    await self.bot.delete_message(chat_id=cid, message_id=mid)
                except Exception:
                    pass
            try:
                await self.bot.send_message(cid, self.final_text, reply_markup=kb)
            except Exception:
                pass
        GAMES.pop(self.game_id, None)


# Глобальное хранилище активных игр и состояний
GAMES: Dict[str, BattleGame] = {}
SIEGE_IDS = itertools.count(1)
DUNGEON_IDS = itertools.count(1)
ARENA_ID = "main_arena"
BUILD_STATE: Dict[int, int] = {}  # user_id -> clan_id (ожидание шаблона крепости)

# ==============================================================================
# РОУТЕР И ОБРАБОТЧИКИ TELEGRAM
# ==============================================================================

router = Router()


def clan_icon_line(user: dict) -> str:
    """Короткая строка-«герб» клана для профиля и меню."""
    if user.get("clan_id"):
        clan = db.get_clan(user["clan_id"])
        if clan:
            return f"🏯 {html.escape(clan['title'])}"
    return "🏯 Без клана"


def get_pm_menu_text(user: dict) -> str:
    lines = [
        "🏯 <b>Крепости Котов!</b> Как играть: /help",
        "",
        "🧱 Постройте <b>Крепость</b> в группе и станьте лидерами Мурланда!",
        "🪓 <b>Грабьте</b> чужие Крепости или набирайте 🔰 Вассалов",
        "🏟 <i>Сражайся самостоятельно на Арене!</i>",
    ]
    if CHAT_URL:
        lines += ["", f'Найди крепость и друзей в игровом чате: <a href="{CHAT_URL}">Котград, общение</a>💬']
    if DEV_URL:
        lines.append(f'Отзывы и разработка: 🔧<a href="{DEV_URL}">Разработка Крепостей</a>')
    arena = GAMES.get(ARENA_ID)
    cnt = sum(1 for f in arena.fighters.values() if not f.is_mob and not f.dead) if arena else 0
    lines += ["", f"🏟({user['castle_score']}) {clan_icon_line(user)}", f"🏟{cnt}"]
    return "\n".join(lines)


def get_pm_menu_kb(user: dict) -> InlineKeyboardMarkup:
    arena = GAMES.get(ARENA_ID)
    arena_cnt = sum(1 for f in arena.fighters.values() if not f.is_mob and not f.dead) if arena else 0
    arena_label = f"🔥{arena_cnt} 🏟 Арена" if arena_cnt else "🏟 Арена"
    return InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="🎮 Открыть CatWars", web_app=WebAppInfo(url=MINI_APP_URL))],
        [
            InlineKeyboardButton(text="🏆 Рейтинги", callback_data="pm:rating:castle_score"),
            InlineKeyboardButton(text=f"{user['mask']} Персонаж", callback_data="pm:profile"),
        ],
        [InlineKeyboardButton(text=clan_icon_line(user), callback_data="pm:myclan")],
        [InlineKeyboardButton(text=arena_label, callback_data="arena:join")],
        [
            InlineKeyboardButton(text="👾 Моб Арена", callback_data="quest:start"),
            InlineKeyboardButton(text="🥊 Дуэль", callback_data="pm:duel"),
        ],
    ])


def get_clan_menu_kb(members_count: int) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="🏆 Топ Кланов", callback_data="clan:rating"),
            InlineKeyboardButton(text="🧱⚙️ Крепость", callback_data="clan:castle"),
        ],
        [
            InlineKeyboardButton(text="⛏🪙 Добыть", callback_data="clan:mine"),
            InlineKeyboardButton(text=f"({members_count}) 👤 Участники", callback_data="clan:members"),
            InlineKeyboardButton(text="🙇 Вассалы", callback_data="clan:vassals"),
        ],
        [
            InlineKeyboardButton(text="🚩⚔️ Клеш", callback_data="clan:clash"),
            InlineKeyboardButton(text="🪓 Атаковать", callback_data="clan:attack_list"),
        ],
        [InlineKeyboardButton(text="🧌 Подземелье", callback_data="clan:dungeon")],
    ])


async def send_clan_menu(target: Message | CallbackQuery, clan: dict):
    members = db.get_clan_members(clan["clan_id"])
    desc = (clan.get("description") or "").strip()
    text = (
        f"🏯 <b>Крепость {html.escape(clan['title'])}:</b>\n"
        + (f"<i>{html.escape(desc)}</i>\n" if desc else "")
        + f"\n🀄️{clan['level']} 🎗{clan['castle_score']} 📜{clan['scroll']} 🪙{clan['money']} 👤{len(members)} ℹ️{db.count_vassals(clan['clan_id'])}\n\n"
        f"{clan['castle']}\n\n"
        "🔰 Вступить: /join\n"
        "🔜 Покинуть: /leave\n"
        "⛏🪙 Добыть: /mine"
    )
    await render(target, text, get_clan_menu_kb(len(members)), clan.get("photo"))


@router.message(Command("start"))
async def cmd_start(message: Message, command: CommandObject, bot: Bot):
    user = db.ensure_user(message.from_user.id, message.from_user.full_name, message.from_user.username)
    args = (command.args or "") if command else ""
    if args.startswith("siege_") and message.chat.type == "private":
        parts = args.split("_")
        if len(parts) >= 3:
            ok, err = await siege_join(bot, user, parts[1], parts[2])
            if not ok:
                await message.answer(f"❌ {err}")
            return
    if args.startswith("dungeon_") and message.chat.type == "private":
        ok, err = await dungeon_join(bot, user, args.split("_", 1)[1])
        if not ok:
            await message.answer(f"❌ {err}")
        return
    if message.chat.type == "private":
        if not user.get("tutorial"):
            db.update_user(user["user_id"], tutorial=1)
            return await play_tutorial(bot, message.chat.id, "enter", key=user["user_id"])
        await message.answer(get_pm_menu_text(user), reply_markup=get_pm_menu_kb(user),
                             link_preview_options=LinkPreviewOptions(is_disabled=True))
    else:
        clan = db.ensure_clan(message.chat.id, message.chat.title or "Клан")
        if not clan.get("welcomed"):
            db.update_clan(clan["clan_id"], welcomed=1)
            return await play_tutorial(bot, message.chat.id, "group_enter", key=message.chat.id,
                                       title=html.escape(clan["title"]))
        await send_clan_menu(message, clan)


@router.message(Command("help"))
async def cmd_help(message: Message):
    text = (
        "<b>📖 Как играть в CatWars:</b>\n\n"
        "1. <b>В ЛС:</b> /start — меню: рейтинги, персонаж, 🏟 Арена, 👾 Моб Арена. Профиль — команда <b>кп</b>.\n"
        "2. <b>В группе:</b> /start — меню клана, /join — вступить, /mine — добыть серебро, /castle — улучшить или перестроить крепость.\n"
        "3. <b>В бою:</b> нажимайте на клетки поля, чтобы двигаться (ход раз в 5 сек), на врага — удар 🗡, на себя — щит 🛡.\n"
        "4. Команда /stop — выйти с Арены.\n"
        "5. В группе слово <b>кл</b> — карточка клана.\n"
        "6. 🧌 <b>Подземелье</b> — кнопка в меню крепости: соберите от 3 бойцов клана, победите дракона 🐉 и выйдите через портал.\n"
        "7. 🙇 <b>Вассалы</b> — в меню клана: найдите Лорда или принимайте вассалов (нужен 2 уровень). Решают админы группы.\n"
        "8. 🔄 <b>Переходы</b> (с 12 уровня, 4 шт.) — ставятся парами не дальше 6 клеток. Встаньте на один — на следующем ходу окажетесь у второго. "
        "30 ❤️ на пару, ломать может только враг.\n"
        "9. 🏹 <b>Классы</b> (профиль → «Класс»): 🗡 Воин — 20❤️, меч 5💥, щит 🛡. 🏹 Лучник — 16❤️, лук 4💥 на 4 клетки по прямой, <b>без щита</b>.\n"
        "10. 1️⃣…🔟 в шаблоне крепости — места появления защитников по порядку (1 — у самого приоритетного/сильного).\n"
        "11. 💚 <b>Восстановление</b>: 30 с без ударов и блока — +5❤️ (до максимума). Удары по предметам не мешают. Дракон и зомби не лечатся.\n"
        "12. ⚔️ <b>Клеш</b> — меню клана: бросьте вызов клану, админ принимает, сбор 5 минут, награда клану — 🎗.\n"
        "13. 🥊 <b>Дуэль</b> — вызов через inline: <code>@бот</code> (+ ставка). 🏟 /arena — выйти на арену. 🏆 Турниры в 12:00 и 20:00 МСК."
    )
    await message.answer(text)


@router.message(Command("top"))
async def cmd_top(message: Message):
    if message.chat.type == "private":
        await show_user_rating(message)
    else:
        await show_clan_rating(message)


def _by_code(code: str) -> str:
    return "money" if code == "m" else "castle_score"


async def show_rating(target: Message | CallbackQuery, kind: str = "u", by: str = "castle_score", page: int = 0):
    by = by if by in ("castle_score", "money") else "castle_score"
    code = "m" if by == "money" else "c"
    total = db.count_users() if kind == "u" else db.count_clans()
    pages = max(1, math.ceil(total / RATING_PAGE))
    page = max(0, min(page, pages - 1))
    off = page * RATING_PAGE
    rows = db.top_users(by, RATING_PAGE, off) if kind == "u" else db.top_clans(by, RATING_PAGE, off)
    sign = "🎗" if by == "castle_score" else "🪙"
    what = "Рейтингу" if by == "castle_score" else "Серебру"
    lines = [f"<i>Топ {'котов' if kind == 'u' else 'кланов'} по {sign}{what}:</i>", ""]
    medals = ["🥇", "🥈", "🥉"]
    for i, r in enumerate(rows):
        rank = off + i + 1
        m = medals[rank - 1] if rank <= 3 else f"{rank}. "
        if kind == "u":
            name = html.escape(r["name"])
            if r.get("username"):
                name = f'<a href="https://t.me/{r["username"]}">{name}</a>'
            lines.append(f"{m}{name} {r[by]}{sign}")
        else:
            lines.append(f"{m}{html.escape(r['title'])} (🀄️{r['level']}) {r[by]}{sign}")
    if not rows:
        lines.append("Пока пусто.")

    other = "c" if kind == "u" else "u"
    in_pm = (target.message.chat.type if isinstance(target, CallbackQuery) else target.chat.type) == "private"
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="<", callback_data=f"rt:{kind}:{code}:{max(0, page - 1)}"),
            InlineKeyboardButton(text=f"💡 Стр. {page + 1}", callback_data=f"rti:{page + 1}:{pages}"),
            InlineKeyboardButton(text="📮 Me", callback_data=f"rt:{kind}:{code}:me"),
            InlineKeyboardButton(text=">", callback_data=f"rt:{kind}:{code}:{min(pages - 1, page + 1)}"),
        ],
        [
            InlineKeyboardButton(text=("✅" if by == "castle_score" else "") + "🎗 Рейтинг", callback_data=f"rt:{kind}:c:{page}"),
            InlineKeyboardButton(text=("✅" if by == "money" else "") + "🪙 Серебро", callback_data=f"rt:{kind}:m:{page}"),
        ],
        [
            InlineKeyboardButton(text="🏠 <- Меню", callback_data="pm:menu" if in_pm else "clan:menu"),
            InlineKeyboardButton(text="🏯📈 Кланы" if kind == "u" else "🐱📈 Коты", callback_data=f"rt:{other}:{code}:0"),
        ],
    ])
    await render(target, "\n".join(lines), kb)


async def show_user_rating(target: Message | CallbackQuery, by: str = "castle_score"):
    await show_rating(target, "u", by, 0)


async def show_clan_rating(target: Message | CallbackQuery):
    await show_rating(target, "c", "castle_score", 0)


@router.callback_query(F.data.startswith("rt:"))
async def cb_rating(cb: CallbackQuery):
    _, kind, code, p = cb.data.split(":")
    by = _by_code(code)
    if p == "me":
        user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
        if kind == "u":
            rank = db.rank_user(user["user_id"], by)
        else:
            if not user["clan_id"]:
                return await cb.answer("Вы не состоите в клане.", show_alert=True)
            rank = db.rank_clan(user["clan_id"], by)
        page = (rank - 1) // RATING_PAGE
    else:
        page = int(p)
    await show_rating(cb, kind, by, page)
    await cb.answer()


@router.callback_query(F.data.startswith("rti:"))
async def cb_rating_info(cb: CallbackQuery):
    _, p, pages = cb.data.split(":")
    await cb.answer(f"Страница {p} из {pages}")


# ==============================================================================
# ПРОФИЛЬ И СКИНЫ
# ==============================================================================


INPUT_STATE: Dict[int, Tuple[str, Optional[int]]] = {}  # user_id -> (вид ввода, id клана)
BIO_MAX = 100
DESC_MAX = 200
NOPREVIEW = LinkPreviewOptions(is_disabled=True)


async def safe_edit(msg: Message, text: str, kb: Optional[InlineKeyboardMarkup] = None):
    try:
        await msg.edit_text(text, reply_markup=kb, link_preview_options=NOPREVIEW)
    except TelegramBadRequest as e:
        if "not modified" not in str(e):
            raise


async def render(target: Message | CallbackQuery, text: str, kb: Optional[InlineKeyboardMarkup], photo: Optional[str] = None):
    """Экран с фото-подписью или обычным текстом. Для callback правим на месте,
    а если тип сообщения (фото/текст) не совпадает — пересоздаём."""
    if photo and len(text) > 1000:
        photo = None
    if isinstance(target, CallbackQuery):
        msg = target.message
        if bool(msg.photo) == bool(photo):
            try:
                if photo:
                    await msg.edit_caption(caption=text, reply_markup=kb)
                else:
                    await msg.edit_text(text, reply_markup=kb, link_preview_options=NOPREVIEW)
            except TelegramBadRequest as e:
                if "not modified" not in str(e):
                    raise
            return
        try:
            await msg.delete()
        except Exception:
            pass
    else:
        msg = target
    if photo:
        try:
            await msg.answer_photo(photo, caption=text, reply_markup=kb)
            return
        except TelegramBadRequest:
            pass
    await msg.answer(text, reply_markup=kb, link_preview_options=NOPREVIEW)


def date_str(ts: Optional[float]) -> str:
    return time.strftime("%Y.%m.%d", time.localtime(ts or time.time()))


def build_card(user: dict) -> Tuple[str, InlineKeyboardMarkup, Optional[str]]:
    """Карточка профиля по команде «кп»."""
    text = (
        f"{user['mask']} <code>{html.escape(user['name'])}</code>\n"
        f"{user['money']} 🪙 {user['castle_score']} 🎗 ⛵<i>{date_str(user.get('created_at'))}</i>\n"
        f"{clan_icon_line(user)}"
    )
    bio = (user.get("bio") or "").strip()
    if bio:
        text += f"\n\n<i>{html.escape(bio)}</i>"
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="✖️ Закрыть", callback_data=f"close:{user['user_id']}")]
    ])
    return text, kb, user.get("photo")


def build_profile(user: dict) -> Tuple[str, InlineKeyboardMarkup]:
    """Экран «Профиль и настройки» (из меню → Персонаж)."""
    bio = (user.get("bio") or "").strip()
    text = (
        "<b>👤Профиль и настройки</b>\n"
        f"{user['mask']} <i>{html.escape(user['name'])}</i>\n"
        f"{user['money']} 🪙 {user['castle_score']} 🎗 ⛵<i>{date_str(user.get('created_at'))}</i>\n"
        f"{clan_icon_line(user)}"
    )
    if bio:
        text += f"\n\n<i>{html.escape(bio)}</i>"
    on = lambda v: "✅" if v else "❌"
    ckey = user.get("hero_class") if user.get("hero_class") in HERO_CLASSES else "warrior"
    cls = HERO_CLASSES[ckey]
    cweapon = WEAPONS[cls["weapon"]]
    clan_btn = InlineKeyboardButton(text="🏯", callback_data="pm:myclan")
    if user.get("clan_id"):
        clan = db.get_clan(user["clan_id"])
        if clan:
            clan_btn = InlineKeyboardButton(text=f"🏯 {clan['title'][:10]}", callback_data="pm:myclan")
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text=f"{user['mask']} Базовый скин", callback_data="pm:skins")],
        [
            InlineKeyboardButton(text=f"🏞 Аватар {'✅' if user.get('photo') else '🌄'}", callback_data="pm:avatar"),
            InlineKeyboardButton(text=f"📝 О себе {on(bio)}", callback_data="pm:bio"),
        ],
        [
            InlineKeyboardButton(text=f"⌨️ Кнопки боя {on(user.get('battle_buttons', 1))}", callback_data="pm:tgl:buttons"),
            InlineKeyboardButton(text=f"📋 Лог боя: {'⬆️' if user.get('log_pos', 1) else '⬇️'}", callback_data="pm:tgl:log"),
        ],
        [InlineKeyboardButton(
            text=f"{cls['emoji']} Класс: {cls['title']} ({cls['hp']}❤️ {cweapon['damage']}💥 {cweapon['range']}📏"
                 f"{'' if cls['shield'] else ' без🛡'})",
            callback_data="pm:tgl:class")],
        [
            InlineKeyboardButton(text="🏠 <-Меню", callback_data="pm:menu"),
            InlineKeyboardButton(text="🧳 Сундук", callback_data="pm:chest"),
            clan_btn,
        ],
    ])
    return text, kb


async def show_profile(target: Message | CallbackQuery):
    tg_user = target.from_user
    user = db.ensure_user(tg_user.id, tg_user.full_name, tg_user.username)
    text, kb = build_profile(user)
    await render(target, text, kb)


# Профиль по слову «кп» (с / или без, регистр не важен) — работает и в группах
@router.message(F.text.regexp(r"(?i)^\s*/?кп(@\w+)?\s*$"))
async def cmd_kp(message: Message):
    INPUT_STATE.pop(message.from_user.id, None)
    user = db.ensure_user(message.from_user.id, message.from_user.full_name, message.from_user.username)
    text, kb, photo = build_card(user)
    await render(message, text, kb, photo)


def clan_card_text(clan: dict) -> str:
    """Карточка клана по команде «кл»."""
    members = db.get_clan_members(clan["clan_id"])
    nxt = LEVEL_PRICES.get(clan["level"] + 1)
    progress = f"⏫{clan['money'] + clan['scroll']}/{nxt}" if nxt else "🔝MAX"
    vassals = db.count_vassals(clan["clan_id"])
    return (
        f"🏯 {html.escape(clan['title'])}:\n"
        f"🀄️{clan['level']} 🎗{clan['castle_score']} 👤{len(members)} ℹ️{vassals}\n"
        f"📜{clan['scroll']} 🪙{clan['money']} {progress}"
    )


# «кл» (с / или без, регистр не важен) — только в группе клана
@router.message(F.text.regexp(r"(?i)^\s*/?кл(@\w+)?\s*$"))
async def cmd_kl(message: Message):
    INPUT_STATE.pop(message.from_user.id, None)
    if message.chat.type == "private":
        return await message.answer("🏯 Команда «кл» работает только в группе клана.")
    clan = db.ensure_clan(message.chat.id, message.chat.title or "Клан")
    await message.reply(clan_card_text(clan), link_preview_options=NOPREVIEW)


@router.callback_query(F.data.startswith("close:"))
async def cb_close(cb: CallbackQuery):
    owner = int(cb.data.split(":")[1])
    if cb.from_user.id != owner:
        return await cb.answer("Это окно открыл другой игрок.", show_alert=True)
    try:
        await cb.message.delete()
    except Exception:
        try:
            await cb.message.edit_reply_markup(reply_markup=None)
        except Exception:
            pass
    await cb.answer()


@router.callback_query(F.data.startswith("card:"))
async def cb_card(cb: CallbackQuery):
    target = db.get_user(int(cb.data.split(":")[1]))
    if not target:
        return await cb.answer("Игрок не найден.", show_alert=True)
    text, kb, photo = build_card(target)
    # карточка открывается кнопкой «Закрыть» для того, кто нажал
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="✖️ Закрыть", callback_data=f"close:{cb.from_user.id}")]
    ])
    await render(cb.message, text, kb, photo)
    await cb.answer()


@router.callback_query(F.data == "pm:menu")
async def cb_pm_menu(cb: CallbackQuery):
    INPUT_STATE.pop(cb.from_user.id, None)
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    await render(cb, get_pm_menu_text(user), get_pm_menu_kb(user))
    await cb.answer()


@router.callback_query(F.data.startswith("pm:rating:"))
async def cb_pm_rating(cb: CallbackQuery):
    by = cb.data.split(":")[2]
    await show_user_rating(cb, by=by)
    await cb.answer()


@router.callback_query(F.data == "pm:profile")
async def cb_pm_profile(cb: CallbackQuery):
    INPUT_STATE.pop(cb.from_user.id, None)
    await show_profile(cb)
    await cb.answer()


@router.callback_query(F.data.startswith("pm:tgl:"))
async def cb_pm_toggle(cb: CallbackQuery):
    what = cb.data.split(":")[2]
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    if what == "buttons":
        db.update_user(user["user_id"], battle_buttons=0 if user.get("battle_buttons", 1) else 1)
    elif what == "log":
        db.update_user(user["user_id"], log_pos=0 if user.get("log_pos", 1) else 1)
    elif what == "class":
        db.update_user(user["user_id"], hero_class="archer" if (user.get("hero_class") or "warrior") == "warrior" else "warrior")
    await show_profile(cb)
    await cb.answer()


async def input_prompt(cb: CallbackQuery, kind: str, text: str, has_value: bool, del_cb: str):
    """Запрос ввода в личке: правим сообщение, кнопки «Удалить» и «Назад»."""
    INPUT_STATE[cb.from_user.id] = (kind, None)
    rows = []
    if has_value:
        rows.append([InlineKeyboardButton(text="🗑 Удалить", callback_data=del_cb)])
    rows.append([InlineKeyboardButton(text="↩️ Назад", callback_data="pm:profile")])
    await render(cb, text, InlineKeyboardMarkup(inline_keyboard=rows))
    await cb.answer()


@router.callback_query(F.data == "pm:avatar")
async def cb_pm_avatar(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    await input_prompt(cb, "avatar", "🏞 Отправьте свою <b>фотографию</b> сообщением — она появится в вашей карточке (кп).",
                       bool(user.get("photo")), "pm:avatar_del")


@router.callback_query(F.data == "pm:avatar_del")
async def cb_pm_avatar_del(cb: CallbackQuery):
    INPUT_STATE.pop(cb.from_user.id, None)
    db.update_user(cb.from_user.id, photo=None)
    await show_profile(cb)
    await cb.answer("Аватар удалён")


@router.callback_query(F.data == "pm:bio")
async def cb_pm_bio(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    await input_prompt(cb, "bio", f"📝 Отправьте сообщением текст «О себе» (до {BIO_MAX} символов).",
                       bool((user.get("bio") or "").strip()), "pm:bio_del")


@router.callback_query(F.data == "pm:bio_del")
async def cb_pm_bio_del(cb: CallbackQuery):
    INPUT_STATE.pop(cb.from_user.id, None)
    db.update_user(cb.from_user.id, bio="")
    await show_profile(cb)
    await cb.answer("Удалено")


# ---- Сундук ----

async def show_chest(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    inv = db.get_inventory(user["user_id"])
    items = [(k, q) for k, q in inv.items() if k in ITEMS_BOOK][:CHEST_SLOTS]
    rows = []
    for i in range(0, max(len(items), 1), 5):
        chunk = items[i:i + 5]
        row = [InlineKeyboardButton(text=ITEMS_BOOK[k]["emoji"] + (f"{q}" if q > 1 else ""), callback_data=f"pm:item:{k}")
               for k, q in chunk]
        row += [InlineKeyboardButton(text="\u2063", callback_data="pm:noop")] * (5 - len(row))
        rows.append(row)
    money = (db.get_user(user["user_id"]) or {}).get("money", 0)
    text = (
        f"🧳 <b>Сундук вещей:</b> 🪙{money} {user['mask']}\n\n"
        "Нажмите на вещь, чтобы узнать о ней. Купить — 🏪 Магазин, создать — ⚒ Крафт."
    )
    kb = InlineKeyboardMarkup(inline_keyboard=rows + [[
        InlineKeyboardButton(text="🕹 <- Меню", callback_data="pm:menu"),
        InlineKeyboardButton(text="⚒ Крафт", callback_data="pm:craft"),
        InlineKeyboardButton(text="🏪 Магазин", callback_data="pm:store:0"),
    ]])
    await render(cb, text, kb)


@router.callback_query(F.data == "pm:chest")
async def cb_pm_chest(cb: CallbackQuery):
    await show_chest(cb)
    await cb.answer()


@router.callback_query(F.data == "pm:item:gift")
async def cb_pm_open_gift(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    if db.get_inventory(user["user_id"]).get("gift", 0) < 1:
        await cb.answer("Подарка уже нет.")
        return await show_chest(cb)
    db.add_item(user["user_id"], "gift", -1)
    reward = random.randint(5, 25)
    db.add_user_item(user["user_id"], "money", reward)
    await cb.answer(f"🎁 Подарок открыт! +{reward}🪙", show_alert=True)
    await show_chest(cb)


@router.callback_query(F.data.startswith("pm:item:"))
async def cb_pm_item_info(cb: CallbackQuery):
    k = cb.data.split(":", 2)[2]
    it = ITEMS_BOOK.get(k)
    if not it:
        return await cb.answer()
    qty = db.get_inventory(cb.from_user.id).get(k, 0)
    await cb.answer(f"{it['emoji']} {it['title']} ×{qty}\n{ITEM_ABOUT.get(k, 'Предмет для коллекции и шуток над 🤡 врагами.')}",
                    show_alert=True)


async def show_store(cb: CallbackQuery, page: int = 0):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    per = 6
    pages = (len(STORE_SHOWCASE) + per - 1) // per
    page %= pages
    rows = []
    for k, price in STORE_SHOWCASE[page * per:(page + 1) * per]:
        it = ITEMS_BOOK[k]
        rows.append([
            InlineKeyboardButton(text=f"{it['emoji']}{it['title']} ❔", callback_data=f"pm:about:{k}"),
            InlineKeyboardButton(text=f"🛒{price}🪙", callback_data=f"pm:buy:{k}:{page}"),
        ])
    rows.append([
        InlineKeyboardButton(text="◀️", callback_data=f"pm:store:{page - 1}"),
        InlineKeyboardButton(text=f"{page + 1}/{pages}", callback_data="pm:noop"),
        InlineKeyboardButton(text="▶️", callback_data=f"pm:store:{page + 1}"),
    ])
    rows.append([
        InlineKeyboardButton(text="🕹 <- Меню", callback_data="pm:menu"),
        InlineKeyboardButton(text="🧳 Вещи", callback_data="pm:chest"),
        InlineKeyboardButton(text="⚒ Крафт", callback_data="pm:craft"),
    ])
    money = (db.get_user(user["user_id"]) or {}).get("money", 0)
    await render(cb, f"🏪 <b>Товары для дома и для 🤡 врагов:</b> 🪙{money}", InlineKeyboardMarkup(inline_keyboard=rows))


@router.callback_query(F.data.startswith("pm:store:"))
async def cb_store(cb: CallbackQuery):
    await show_store(cb, int(cb.data.split(":")[2]))
    await cb.answer()


@router.callback_query(F.data.startswith("pm:about:"))
async def cb_store_about(cb: CallbackQuery):
    k = cb.data.split(":")[2]
    it = ITEMS_BOOK.get(k)
    if it:
        await cb.answer(f"{it['emoji']} {it['title']}\n{ITEM_ABOUT.get(k, 'Предмет для коллекции и шуток над 🤡 врагами.')}",
                        show_alert=True)


STORE_LAST: Dict[int, float] = {}


@router.callback_query(F.data.startswith("pm:buy:"))
async def cb_store_buy(cb: CallbackQuery):
    _, _, k, page = cb.data.split(":")
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    price = dict(STORE_SHOWCASE).get(k)
    if price is None:
        return await cb.answer()
    now = time.time()
    if STORE_LAST.get(user["user_id"], 0) > now - 1.0:
        return await cb.answer("🕘")
    STORE_LAST[user["user_id"]] = now
    money = (db.get_user(user["user_id"]) or {}).get("money", 0)
    if money < price:
        return await cb.answer("✋🏻❗️Недостаточно 🪙 Серебра!", show_alert=True)
    db.add_user_item(user["user_id"], "money", -price)
    db.add_item(user["user_id"], k, 1)
    await cb.answer(f"✔️ Вы купили {ITEMS_BOOK[k]['emoji']}{ITEMS_BOOK[k]['title']} за {price}🪙", show_alert=True)
    await show_store(cb, int(page))


def _ingr_text(ingredients) -> str:
    return "+".join((f"{n}" if n > 1 else "") + ITEMS_BOOK[k]["emoji"] for k, n in ingredients)


async def show_craft(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    inv = db.get_inventory(user["user_id"])
    rows = []
    for c in CRAFT_BOOK:
        if all(inv.get(k, 0) >= n for k, n in c["ingredients"]):
            amt = c["amount"] if c["amount"] > 1 else ""
            rows.append([InlineKeyboardButton(
                text=f"{amt}{ITEMS_BOOK[c['name']]['emoji']} из {_ingr_text(c['ingredients'])}",
                callback_data=f"pm:make:{c['name']}")])
    if not rows:
        rows.append([InlineKeyboardButton(text="❕Нет доступных крафтов❕", callback_data="pm:noop")])
    rows.append([
        InlineKeyboardButton(text="🧾 Схемы", callback_data="pm:recipes:0"),
        InlineKeyboardButton(text="🧳 Вещи", callback_data="pm:chest"),
        InlineKeyboardButton(text="🕹 Меню", callback_data="pm:menu"),
    ])
    await render(cb, "<i>⚒ Крафт-мастерская:</i>", InlineKeyboardMarkup(inline_keyboard=rows))


@router.callback_query(F.data == "pm:craft")
async def cb_craft(cb: CallbackQuery):
    await show_craft(cb)
    await cb.answer()


@router.callback_query(F.data.startswith("pm:recipes:"))
async def cb_recipes(cb: CallbackQuery):
    per = 6
    pages = (len(CRAFT_BOOK) + per - 1) // per
    page = int(cb.data.split(":")[2]) % pages
    lines = []
    for c in CRAFT_BOOK[page * per:(page + 1) * per]:
        it = ITEMS_BOOK[c["name"]]
        amt = c["amount"] if c["amount"] > 1 else ""
        lines.append(f"{amt}{it['emoji']}<code>{it['title']}</code> из <b>{_ingr_text(c['ingredients'])}</b>")
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [InlineKeyboardButton(text="◀️", callback_data=f"pm:recipes:{page - 1}"),
         InlineKeyboardButton(text=f"{page + 1}/{pages}", callback_data="pm:noop"),
         InlineKeyboardButton(text="▶️", callback_data=f"pm:recipes:{page + 1}")],
        [InlineKeyboardButton(text="⚒ Крафт", callback_data="pm:craft"),
         InlineKeyboardButton(text="🏪 Магазин", callback_data="pm:store:0")],
    ])
    await render(cb, "🧾 Схемы крафтов:\n\n" + "\n".join(lines), kb)
    await cb.answer()


CRAFT_CONFIRM: Dict[Tuple[int, str], float] = {}


@router.callback_query(F.data.startswith("pm:make:"))
async def cb_make(cb: CallbackQuery):
    name = cb.data.split(":")[2]
    craft = next((c for c in CRAFT_BOOK if c["name"] == name), None)
    uid = cb.from_user.id
    inv = db.get_inventory(uid)
    if not craft or not all(inv.get(k, 0) >= n for k, n in craft["ingredients"]):
        await cb.answer("❕✋🏻Недостаточно ресурсов", show_alert=True)
        return await show_craft(cb)
    now = time.time()
    it = ITEMS_BOOK[name]
    if CRAFT_CONFIRM.get((uid, name), 0) < now - 8:
        CRAFT_CONFIRM[(uid, name)] = now
        return await cb.answer(f"❕Нажмите ещё раз, чтобы подтвердить крафт {it['emoji']}{it['title']}❕")
    CRAFT_CONFIRM.pop((uid, name), None)
    for k, n in craft["ingredients"]:
        db.add_item(uid, k, -n)
    db.add_item(uid, name, craft["amount"])
    await cb.answer(f"🎉 {it['emoji']}{it['title']} — вы успешно создали предмет!", show_alert=True)
    await show_craft(cb)


@router.callback_query(F.data == "pm:noop")
async def cb_pm_noop(cb: CallbackQuery):
    await cb.answer()


@router.callback_query(F.data == "pm:soon")
async def cb_pm_soon(cb: CallbackQuery):
    await cb.answer("Скоро появится!", show_alert=True)


def duel_menu_text() -> str:
    t = TOURNAMENT
    lines = [
        "🥊 <b>Дуэли 1 на 1</b>",
        "",
        "Брось вызов в любом чате — набери <code>@" + (BOT_USERNAME or "бот") + "</code> (можно добавить ставку: "
        "<code>@" + (BOT_USERNAME or "бот") + " 25</code>) и выбери «🥊 Дуэль». "
        "Первый, кто нажмёт «Принять», сразится с тобой. Карта маленькая, бой — до " + str(DUEL_SECONDS // 60) + " минут.",
        "",
        "🏆 <b>Турниры</b> стартуют в " + " и ".join(f"{h:02d}:{m:02d}" for h, m in TOURNAMENT_START_TIMES)
        + " по МСК, регистрация открывается за 30 минут до начала.",
    ]
    if t and t.state == "reg":
        left = max(0, int(t.deadline - time.time()))
        lines.append(f"\n🔥 Идёт регистрация на <b>{html.escape(t.title)}</b>: {len(t.players)} уч., до старта {left // 60}:{left % 60:02d}")
    elif t:
        lines.append(f"\n⚔️ Турнир <b>{html.escape(t.title)}</b> уже идёт ({len(t.players)} уч.).")
    return "\n".join(lines)


def duel_menu_kb(uid: int) -> InlineKeyboardMarkup:
    rows = [[InlineKeyboardButton(text="🥊 Бросить вызов", switch_inline_query="")]]
    t = TOURNAMENT
    if t and t.state == "reg":
        joined = uid in t.players
        rows.append([InlineKeyboardButton(text="🚪 Выйти из турнира" if joined else "🏆 Участвовать в турнире",
                                          callback_data="tr:leave" if joined else "tr:join")])
    rows.append([InlineKeyboardButton(text="🏠 <- Назад", callback_data="pm:menu"),
                 InlineKeyboardButton(text="🔄 Обновить", callback_data="pm:duel")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


@router.callback_query(F.data == "pm:duel")
async def cb_pm_duel(cb: CallbackQuery):
    await render(cb, duel_menu_text(), duel_menu_kb(cb.from_user.id))
    await cb.answer()


@router.callback_query(F.data == "pm:myclan")
async def cb_pm_myclan(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    clan = db.get_clan(user["clan_id"]) if user["clan_id"] else None
    if not clan:
        await cb.answer("Вы не в клане. Добавьте бота в группу и напишите /join", show_alert=True)
        return
    members = db.get_clan_members(clan["clan_id"])
    text = (
        f"🏯 <b>Крепость {html.escape(clan['title'])}:</b>\n\n"
        f"🀄️{clan['level']} 🎗{clan['castle_score']} 📜{clan['scroll']} 🪙{clan['money']} 👤{len(members)} ℹ️{db.count_vassals(clan['clan_id'])}\n\n"
        f"{clan['castle']}"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="↩️ Назад", callback_data="pm:profile")]])
    await render(cb, text, kb, clan.get("photo"))
    await cb.answer()


@router.callback_query(F.data == "pm:skins")
async def cb_pm_skins(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    rows = []
    for i in range(0, len(DEFAULT_MASKS), 5):
        row = []
        for mask in DEFAULT_MASKS[i : i + 5]:
            label = f"👉{mask}" if mask == user["mask"] else mask
            row.append(InlineKeyboardButton(text=label, callback_data=f"pm:setskin:{mask}"))
        rows.append(row)
    rows.append([InlineKeyboardButton(text="↩️ Назад", callback_data="pm:profile")])
    await render(cb, "Выберите базовый скин:", InlineKeyboardMarkup(inline_keyboard=rows))
    await cb.answer()


@router.callback_query(F.data.startswith("pm:setskin:"))
async def cb_set_skin(cb: CallbackQuery):
    mask = cb.data.split(":", 2)[2]
    if mask not in DEFAULT_MASKS:
        await cb.answer("Такого скина нет")
        return
    db.update_user(cb.from_user.id, mask=mask)
    await cb.answer(f"Скин {mask} выбран!")
    await cb_pm_skins(cb)


# ==============================================================================
# КЛАНЫ, ДОБЫЧА И СТРОИТЕЛЬСТВО (ГРУППЫ)
# ==============================================================================


@router.message(Command("join"))
async def cmd_join(message: Message):
    if message.chat.type == "private":
        return await message.answer("Команда /join работает только в группах.")
    user = db.ensure_user(message.from_user.id, message.from_user.full_name, message.from_user.username)
    clan = db.ensure_clan(message.chat.id, message.chat.title or "Клан")
    if user["clan_id"] == clan["clan_id"]:
        return await message.answer("✔️ Вы уже состоите в этом клане.")
    db.update_user(user["user_id"], clan_id=clan["clan_id"])
    await message.answer(f"🔰 <b>{html.escape(user['name'])}</b> вступает в клан <b>{html.escape(clan['title'])}</b>!")


@router.message(Command("leave"))
async def cmd_leave(message: Message):
    if message.chat.type == "private":
        return await message.answer("Команда /leave работает только в группах.")
    user = db.ensure_user(message.from_user.id, message.from_user.full_name, message.from_user.username)
    if user["clan_id"] != message.chat.id:
        return await message.answer("✖️ Вы не состоите в этом клане.")
    db.update_user(user["user_id"], clan_id=None)
    await message.answer(f"🔜 <b>{html.escape(user['name'])}</b> покидает клан.")


def seconds_since_hour_start() -> float:
    """Секунд с начала текущего часа (лимит «раз в час» сбрасывается каждый новый час)."""
    now = time.time()
    return now % 3600


def seconds_since_msk_midnight() -> float:
    """Секунд с 00:00 по МСК (новый день начинается в полночь по Москве)."""
    return (time.time() + 3 * 3600) % 86400


async def do_mine(user_id: int, user_name: str, clan_id: int, clan_title: str) -> str:
    db.ensure_user(user_id, user_name)
    clan = db.ensure_clan(clan_id, clan_title)

    user_hour = db.count_stat_since(user_id, "mine", seconds_since_hour_start())
    user_day = db.count_stat_since(user_id, "mine", seconds_since_msk_midnight())
    clan_day = db.count_stat_since(clan_id, "clan_mine", seconds_since_msk_midnight())

    if user_day >= 3:
        return "✋🏻 Лимит: нельзя добывать серебро чаще 3 раз в сутки! Новый день — в 00:00 МСК."
    if user_hour >= 1:
        return "✋🏻 Вы уже добывали в этот час. Следующая добыча — с началом нового часа."
    if clan["level"] > 1 and clan_day >= 30:
        return "✋🏻 Лимит клана: максимум 30 добыч в сутки! Новый день — в 00:00 МСК."

    amount = min(clan["level"], 10)
    db.add_user_item(user_id, "money", amount)
    db.add_clan_item(clan_id, "money", amount)
    db.add_clan_item(clan_id, "scroll", amount)
    db.log_stat(user_id, "mine", amount)
    db.log_stat(clan_id, "clan_mine", amount)

    return (
        f"⛏ <b>+{amount}🪙</b> игроку {html.escape(user_name)} ({user_day + 1}/3)\n"
        f"⛏ <b>+{amount}🪙 +{amount}📜</b> клану ({clan_day + 1}/30)"
    )


@router.message(Command("mine"))
async def cmd_mine(message: Message):
    if message.chat.type == "private":
        return await message.answer("⛏ Добывать серебро можно только в группе клана!")
    res = await do_mine(
        message.from_user.id, message.from_user.full_name, message.chat.id, message.chat.title or "Клан"
    )
    await message.answer(res)


@router.callback_query(F.data == "clan:mine")
async def cb_clan_mine(cb: CallbackQuery):
    if cb.message.chat.type == "private":
        return await cb.answer("Только в группе!", show_alert=True)
    res = await do_mine(
        cb.from_user.id, cb.from_user.full_name, cb.message.chat.id, cb.message.chat.title or "Клан"
    )
    await cb.message.answer(res)
    await cb.answer()


@router.message(Command("castle"))
async def cmd_castle(message: Message):
    if message.chat.type == "private":
        return await message.answer("Управление крепостью доступно в группе клана.")
    clan = db.ensure_clan(message.chat.id, message.chat.title or "Клан")
    await send_castle_menu(message, clan)


def war_open(clan: dict) -> bool:
    spec = WAR_HOURS[(clan.get("war_hours") or 0) % len(WAR_HOURS)][1]
    if not spec:
        return True
    hour = time.gmtime(time.time() + 3 * 3600).tm_hour  # МСК
    start, end = spec
    return start <= hour < end if start < end else (hour >= start or hour < end)


def castle_text(clan: dict) -> str:
    lvl = clan["level"]
    members = db.get_clan_members(clan["clan_id"])
    res = get_level_res(lvl)
    next_price = LEVEL_PRICES.get(lvl + 1)
    nxt = f"{next_price}🪙или📜" if next_price else "максимум"
    loss, gain = loot_range(lvl)
    lines = [
        f"⚙️ <b>Крепость {html.escape(clan['title'])}:</b>",
        "",
        f"🀄️Уровень: {lvl}, следующий: {nxt}",
        f"🎗Трофеи: {clan['castle_score']}",
        f"📜Свитки: {clan['scroll']}",
        f"🪙Серебро: {clan['money']}",
        f"👤Жители: {len(members)}",
        "",
        "<i>Базовые показатели:</i>",
        f"🗃Лут: −{loss} / +{gain}",
        f"↔️Ширина: {res['x']}",
        f"↕️Длина: {res['y']}",
        f"🈹Максимум вассалов: {max_vassals(lvl)}",
    ]
    for k in ("tree", "house", "rock", "grass", "throne", "mob", "gates", "ladder", "transit"):
        if res.get(k):
            lines.append(f"{MATERIALS_BOOK[k]['emoji']}{MATERIALS_BOOK[k]['title']}: {res[k]}")
    lines += ["", clan["castle"]]
    return "\n".join(lines)


async def send_castle_menu(target: Message | CallbackQuery, clan: dict):
    lvl = clan["level"]
    desc = (clan.get("description") or "").strip()
    invite = (clan.get("invite") or "").strip()
    rows = []
    if LEVEL_PRICES.get(lvl + 1):
        rows.append([InlineKeyboardButton(text=f"🔼 Перейти на 🀄️ Уровень {lvl + 1}", callback_data="clan:upgrade")])
    else:
        rows.append([InlineKeyboardButton(text="🔝 Максимальный уровень", callback_data="clan:noop")])
    rows += [
        [InlineKeyboardButton(text="🧱 Перестроить Крепость", callback_data="clan:build")],
        [
            InlineKeyboardButton(text="🏞 Аватар 🌄", callback_data="clan:avatar"),
            InlineKeyboardButton(text=f"📝 Описание {'✅' if desc else '❓'}", callback_data="clan:desc"),
        ],
        [InlineKeyboardButton(text=f"🔗 Ссылка-инвайт {'✅ ' + invite[:28] if invite else '❓'}", callback_data="clan:invite")],
        [
            InlineKeyboardButton(text="📊 Статистика", callback_data="clan:stats"),
            InlineKeyboardButton(text="🕰 Часы Войны", callback_data="clan:hours"),
        ],
    ]
    members = db.get_clan_members(clan["clan_id"])
    if members:
        leader = members[0]
        label = f"✔️{leader['mask']} {leader['name'][:24]}"
        if leader.get("username"):
            rows.append([InlineKeyboardButton(text=label, url=f"https://t.me/{leader['username']}")])
        else:
            rows.append([InlineKeyboardButton(text=label, callback_data=f"card:{leader['user_id']}")])
    rows.append([InlineKeyboardButton(text="🧌 Подземелье", callback_data="clan:dungeon")])
    rows.append([
        InlineKeyboardButton(text="🏯 <- Меню", callback_data="clan:menu"),
        InlineKeyboardButton(text="🪓 Атаковать", callback_data="clan:attack_list"),
    ])
    await render(target, castle_text(clan), InlineKeyboardMarkup(inline_keyboard=rows), clan.get("photo"))


@router.callback_query(F.data == "clan:castle")
async def cb_clan_castle(cb: CallbackQuery):
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    await send_castle_menu(cb, clan)
    await cb.answer()


@router.callback_query(F.data == "clan:menu")
async def cb_clan_menu(cb: CallbackQuery):
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    await send_clan_menu(cb, clan)
    await cb.answer()


@router.callback_query(F.data == "clan:noop")
async def cb_clan_noop(cb: CallbackQuery):
    await cb.answer("Достигнут максимальный уровень!")


CLASH_CHALLENGES: Dict[Tuple[int, int], dict] = {}


@router.callback_query(F.data == "clan:clash")
async def cb_clan_clash(cb: CallbackQuery):
    if cb.message.chat.type == "private":
        return await cb.answer("Клеш бросают из группы клана.", show_alert=True)
    my_clan_id = cb.message.chat.id
    clans = [c for c in db.top_clans(limit=15) if c["clan_id"] != my_clan_id]
    if not clans:
        return await cb.answer("Пока нет других кланов для Клеша!", show_alert=True)
    rows = [[InlineKeyboardButton(text=f"⚔️ {c['title']} (🀄️{c['level']} | 🎗{c['castle_score']})",
                                  callback_data=f"clan:clashto:{c['clan_id']}")] for c in clans[:8]]
    await cb.message.answer(
        "⚔️ <b>Клеш</b> — бой команд на общей арене, цель — уничтожить всех врагов.\n"
        "Выберите клан, которому бросите вызов:", reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))
    await cb.answer()


@router.callback_query(F.data.startswith("clan:clashto:"))
async def cb_clash_to(cb: CallbackQuery, bot: Bot):
    atk_id = cb.message.chat.id
    def_id = int(cb.data.split(":")[2])
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    atk, dfn = db.get_clan(atk_id), db.get_clan(def_id)
    if not atk or not dfn or atk_id == def_id:
        return await cb.answer("Клан не найден.", show_alert=True)
    if user["clan_id"] != atk_id:
        return await cb.answer("Бросать вызов могут только участники клана (/join).", show_alert=True)
    for g in GAMES.values():
        if g.is_war and not g.finished and {atk_id, def_id} & {g.attacker_clan, g.defender_clan}:
            return await cb.answer("⚔️ Один из кланов уже в бою.", show_alert=True)
    old = CLASH_CHALLENGES.get((atk_id, def_id))
    if old and time.time() - old["ts"] < CLASH_CHALLENGE_TTL:
        return await cb.answer("⏳ Вызов уже отправлен — ждём ответа.", show_alert=True)
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Принять", callback_data=f"clash:acc:{atk_id}"),
        InlineKeyboardButton(text="✖️ Отказаться", callback_data=f"clash:dec:{atk_id}"),
    ]])
    try:
        msg = await bot.send_message(
            def_id,
            f"⚔️ Клан <b>{html.escape(atk['title'])}</b> (🀄️{atk['level']} 🎗{atk['castle_score']}) бросил вам вызов на <b>Клеш</b>!\n"
            f"Если примете — сбор бойцов {CLASH_LOBBY_SECONDS // 60} минут, затем бой команд. Награда победителю — {CLASH_RIBBONS}🎗.\n"
            "<i>Принять или отказаться может админ группы.</i>", reply_markup=kb)
    except Exception:
        return await cb.answer("Не удалось отправить вызов: бот не состоит в группе того клана.", show_alert=True)
    CLASH_CHALLENGES[(atk_id, def_id)] = {"ts": time.time(), "msg": msg.message_id}
    await cb.message.answer(f"⚔️ Вызов отправлен клану <b>{html.escape(dfn['title'])}</b>. Ждём ответа…")
    await cb.answer("Вызов отправлен!")


async def _clash_answer_ctx(cb: CallbackQuery, bot: Bot):
    atk_id = int(cb.data.split(":")[2])
    def_id = cb.message.chat.id
    if not await is_chat_admin(bot, def_id, cb.from_user.id):
        await cb.answer("Только админ группы может ответить на вызов.", show_alert=True)
        return None
    ch = CLASH_CHALLENGES.get((atk_id, def_id))
    if not ch or time.time() - ch["ts"] > CLASH_CHALLENGE_TTL:
        CLASH_CHALLENGES.pop((atk_id, def_id), None)
        try:
            await cb.message.edit_text("⌛ Вызов на Клеш устарел.", reply_markup=None)
        except Exception:
            pass
        await cb.answer("Вызов устарел.", show_alert=True)
        return None
    return atk_id, def_id


@router.callback_query(F.data.startswith("clash:acc:"))
async def cb_clash_accept(cb: CallbackQuery, bot: Bot):
    ctx = await _clash_answer_ctx(cb, bot)
    if not ctx:
        return
    atk_id, def_id = ctx
    atk, dfn = db.get_clan(atk_id), db.get_clan(def_id)
    for g in GAMES.values():
        if g.is_war and not g.finished and {atk_id, def_id} & {g.attacker_clan, g.defender_clan}:
            return await cb.answer("⚔️ Один из кланов уже в бою.", show_alert=True)
    CLASH_CHALLENGES.pop((atk_id, def_id), None)
    gid = f"c{next(SIEGE_IDS)}"
    game = BattleGame(game_id=gid, mode="clash", title="⚔️ Клеш", castle_text=CLASH_MAP, bot=bot,
                      attacker_clan=atk_id, defender_clan=def_id)
    GAMES[gid] = game
    game.enter_lobby()
    try:
        await cb.message.edit_text(f"✅ Вызов клана «{html.escape(atk['title'])}» принят! Собирайте бойцов — ниже сообщение сбора.",
                                   reply_markup=None)
    except Exception:
        pass
    await game.update_group_msgs()
    await cb.answer("Вызов принят!")


@router.callback_query(F.data.startswith("clash:dec:"))
async def cb_clash_decline(cb: CallbackQuery, bot: Bot):
    ctx = await _clash_answer_ctx(cb, bot)
    if not ctx:
        return
    atk_id, def_id = ctx
    CLASH_CHALLENGES.pop((atk_id, def_id), None)
    dfn = db.get_clan(def_id) or {}
    try:
        await cb.message.edit_text("✖️ Вы отказались от Клеша.", reply_markup=None)
    except Exception:
        pass
    try:
        await bot.send_message(atk_id, f"✖️ Клан «{html.escape(dfn.get('title', '—'))}» отказался от Клеша.")
    except Exception:
        pass
    await cb.answer("Отказ отправлен.")


async def clan_prompt(cb: CallbackQuery, kind: str, text: str):
    """Запрос ввода в группе. ForceReply, чтобы бот увидел ответ даже при включённом privacy mode."""
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    if cb.message.chat.type == "private" or user["clan_id"] != cb.message.chat.id:
        return await cb.answer("Только для участников клана (/join в группе).", show_alert=True)
    INPUT_STATE[user["user_id"]] = (kind, cb.message.chat.id)
    mention = f'<a href="tg://user?id={user["user_id"]}">{html.escape(cb.from_user.full_name)}</a>'
    await cb.message.answer(
        f"{mention}, {text}\n<i>Чтобы удалить — отправьте «-».</i>",
        reply_markup=ForceReply(selective=True),
    )
    await cb.answer()


@router.callback_query(F.data == "clan:avatar")
async def cb_clan_avatar(cb: CallbackQuery):
    await clan_prompt(cb, "clan_avatar", "ответьте на это сообщение <b>фотографией</b> — это аватар клана.")


@router.callback_query(F.data == "clan:desc")
async def cb_clan_desc(cb: CallbackQuery):
    await clan_prompt(cb, "clan_desc", f"ответьте на это сообщение описанием клана (до {DESC_MAX} символов).")


@router.callback_query(F.data == "clan:invite")
async def cb_clan_invite(cb: CallbackQuery):
    await clan_prompt(cb, "clan_invite", "ответьте на это сообщение ссылкой-инвайтом (https://t.me/+...).")


@router.callback_query(F.data == "clan:stats")
async def cb_clan_stats(cb: CallbackQuery):
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    cid = clan["clan_id"]
    ever = 10 ** 10
    rank = next((i for i, c in enumerate(db.top_clans(limit=100000), 1) if c["clan_id"] == cid), "—")
    text = (
        f"📊 <b>Статистика {html.escape(clan['title'])}</b>\n\n"
        f"🏆 Место в рейтинге: {rank}\n"
        f"⛏ Добыч за сутки: {db.count_stat_since(cid, 'clan_mine', seconds_since_msk_midnight())}\n"
        f"🪓 Атаки: ✅{db.count_stat_since(cid, 'atk_win', ever)} / ❌{db.count_stat_since(cid, 'atk_lose', ever)}\n"
        f"🛡 Защита: ✅{db.count_stat_since(cid, 'def_win', ever)} / ❌{db.count_stat_since(cid, 'def_lose', ever)}"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text="↩️ Назад", callback_data="clan:castle")]])
    await render(cb, text, kb)
    await cb.answer()


async def show_war_hours(cb: CallbackQuery, clan: dict):
    cur = (clan.get("war_hours") or 0) % len(WAR_HOURS)
    now = time.strftime("%H:%M", time.gmtime(time.time() + 3 * 3600))
    text = (
        "🕰 <b>Часы Войны</b>\n\n"
        "В эти часы (МСК) на вашу Крепость можно нападать.\n"
        f"Сейчас {now} МСК — {'открыта 🔓' if war_open(clan) else 'под защитой 🔒'}"
    )
    rows = [
        [InlineKeyboardButton(text=("👉 " if i == cur else "") + label, callback_data=f"clan:sethours:{i}")]
        for i, (label, _) in enumerate(WAR_HOURS)
    ]
    rows.append([InlineKeyboardButton(text="↩️ Назад", callback_data="clan:castle")])
    await render(cb, text, InlineKeyboardMarkup(inline_keyboard=rows))


@router.callback_query(F.data == "clan:hours")
async def cb_clan_hours(cb: CallbackQuery):
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    await show_war_hours(cb, clan)
    await cb.answer()


@router.callback_query(F.data.startswith("clan:sethours:"))
async def cb_clan_sethours(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    if user["clan_id"] != cb.message.chat.id:
        return await cb.answer("Только для участников клана.", show_alert=True)
    idx = int(cb.data.split(":")[2])
    if not 0 <= idx < len(WAR_HOURS):
        return await cb.answer()
    db.update_clan(cb.message.chat.id, war_hours=idx)
    clan = db.get_clan(cb.message.chat.id)
    await show_war_hours(cb, clan)
    await cb.answer("Сохранено")


@router.callback_query(F.data == "clan:upgrade")
async def cb_clan_upgrade(cb: CallbackQuery):
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    lvl = clan["level"]
    price = LEVEL_PRICES.get(lvl + 1)
    if not price:
        return await cb.answer("Достигнут максимальный уровень!", show_alert=True)
    total = clan["money"] + clan["scroll"]
    if total < price:
        return await cb.answer(f"❌ Недостаточно ресурсов: {total}/{price} (🪙+📜)", show_alert=True)

    take_money = min(clan["money"], price)
    take_scroll = max(0, price - take_money)
    db.update_clan(
        clan["clan_id"],
        money=clan["money"] - take_money,
        scroll=clan["scroll"] - take_scroll,
        level=lvl + 1,
    )
    await cb.answer(f"🎉 Новый уровень крепости: 🀄️{lvl + 1}!", show_alert=True)
    clan = db.get_clan(clan["clan_id"])
    await send_castle_menu(cb, clan)


@router.callback_query(F.data == "clan:build")
async def cb_clan_build(cb: CallbackQuery):
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    res = get_level_res(clan["level"])
    BUILD_STATE[cb.from_user.id] = clan["clan_id"]
    mats = " ".join(f"{MATERIALS_BOOK[k]['emoji']}{v}" for k, v in res.items() if k in MATERIALS_BOOK)
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✖️ Отмена", callback_data=f"clan:build_cancel:{cb.from_user.id}")
    ]])
    await cb.message.answer(
        f"🧱 <b>{html.escape(cb.from_user.full_name)}</b>, ответьте на это сообщение новым шаблоном крепости.\n"
        f"Размер: {res['x']}x{res['y']} | Доступно: {mats} (пустая клетка: 🕸, боец: 😼 или номер места 1️⃣…🔟)\n"
        f"🔄 Переходы ставятся парами, не дальше {TRANSIT_MAX_DIST} клеток друг от друга\n"
        f"\n\n"
        f"<code>{clan['castle']}</code>",
        reply_markup=kb,
    )
    await cb.answer()


@router.callback_query(F.data.startswith("clan:build_cancel:"))
async def cb_clan_build_cancel(cb: CallbackQuery):
    owner = int(cb.data.rsplit(":", 1)[1])
    if cb.from_user.id != owner:
        return await cb.answer("Это редактор другого игрока.", show_alert=True)
    BUILD_STATE.pop(owner, None)
    try:
        await cb.message.delete()
    except Exception:
        try:
            await cb.message.edit_text("✖️ Редактор крепости отменён.", reply_markup=None)
        except Exception:
            pass
    await cb.answer("Редактор отменён")


@router.callback_query(F.data == "clan:rating")
async def cb_clan_rating(cb: CallbackQuery):
    await show_clan_rating(cb)
    await cb.answer()


MEDALS = ["🥇", "🥈", "🥉"]


def members_screen(clan: dict, page: int) -> Tuple[str, InlineKeyboardMarkup, int]:
    members = db.get_clan_members(clan["clan_id"])
    pages = max(1, math.ceil(len(members) / MEMBERS_PAGE))
    page = max(0, min(page, pages - 1))
    lines = [f"Участники клана <b>{html.escape(clan['title'])}</b> 👤{len(members)}"]
    for i, m in enumerate(members[page * MEMBERS_PAGE:(page + 1) * MEMBERS_PAGE]):
        rank = page * MEMBERS_PAGE + i + 1
        prefix = MEDALS[rank - 1] if rank <= 3 else f"{rank}. "
        name = html.escape(m["name"])
        if m.get("username"):
            name = f'<a href="https://t.me/{m["username"]}">{name}</a>'
        lines.append(f"{prefix}{name} {m['castle_score']}🎗")
    kb = InlineKeyboardMarkup(inline_keyboard=[
        [
            InlineKeyboardButton(text="<", callback_data=f"clan:members:{max(0, page - 1)}"),
            InlineKeyboardButton(text=f"⬆️Стр. {page + 1}", callback_data=f"rti:{page + 1}:{pages}"),
            InlineKeyboardButton(text=">", callback_data=f"clan:members:{min(pages - 1, page + 1)}"),
        ],
        [
            InlineKeyboardButton(text="🔰 Вступить", callback_data="clan:join"),
            InlineKeyboardButton(text="🔜 Покинуть", callback_data="clan:leave"),
        ],
        [InlineKeyboardButton(text="🏯 <- Меню", callback_data="clan:menu")],
    ])
    return "\n".join(lines), kb, page


@router.callback_query(F.data.startswith("clan:members"))
async def cb_clan_members(cb: CallbackQuery):
    if cb.message.chat.type == "private":
        return await cb.answer("Только в группе клана.", show_alert=True)
    parts = cb.data.split(":")
    page = int(parts[2]) if len(parts) > 2 and parts[2].lstrip("-").isdigit() else 0
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    text, kb, _ = members_screen(clan, page)
    await render(cb, text, kb)
    await cb.answer()


@router.callback_query(F.data == "clan:join")
async def cb_clan_join(cb: CallbackQuery):
    if cb.message.chat.type == "private":
        return await cb.answer("Только в группе клана.", show_alert=True)
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    if user["clan_id"] == clan["clan_id"]:
        return await cb.answer("✔️ Вы уже состоите в этом клане.", show_alert=True)
    db.update_user(user["user_id"], clan_id=clan["clan_id"])
    text, kb, _ = members_screen(clan, 0)
    await render(cb, text, kb)
    await cb.answer("🔰 Вы вступили в клан!")


@router.callback_query(F.data == "clan:leave")
async def cb_clan_leave(cb: CallbackQuery):
    if cb.message.chat.type == "private":
        return await cb.answer("Только в группе клана.", show_alert=True)
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    if user["clan_id"] != clan["clan_id"]:
        return await cb.answer("✖️ Вы не состоите в этом клане.", show_alert=True)
    db.update_user(user["user_id"], clan_id=None)
    text, kb, _ = members_screen(clan, 0)
    await render(cb, text, kb)
    await cb.answer("🔜 Вы покинули клан.")


@router.callback_query(F.data == "clan:attack_list")
async def cb_attack_list(cb: CallbackQuery):
    my_clan_id = cb.message.chat.id
    clans = [c for c in db.top_clans(limit=15) if c["clan_id"] != my_clan_id]
    if not clans:
        return await cb.answer("Пока нет других кланов для нападения!", show_alert=True)
    rows = [
        [InlineKeyboardButton(
            text=f"🪓 {c['title']} (🀄️{c['level']} | {c['money']}🪙)",
            callback_data=f"clan:attack:{c['clan_id']}",
        )]
        for c in clans[:8]
    ]
    await cb.message.answer("Выберите крепость для нападения:", reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))
    await cb.answer()


async def siege_join(bot: Bot, user: dict, gid: str, side: str) -> Tuple[bool, str]:
    game = GAMES.get(gid)
    if not game or game.finished or not game.is_war or game.phase != "lobby":
        return False, "Сбор уже закончился или бой начался."
    cid = game.attacker_clan if side == "a" else game.defender_clan
    if user["clan_id"] != cid:
        return False, f"Вы не состоите в клане «{game.clans[cid]['title']}» (вступить: /join в его группе)."
    key = str(user["user_id"])
    if key in game.fighters:
        return False, "Вы уже в этой осаде."
    for g in GAMES.values():
        if g is not game and key in g.fighters and not g.fighters[key].dead:
            return False, "Вы уже в другом бою. Выйти: /stop"
    f = game.add_player(user, clan_id=cid)
    if not await game.ensure_player_msg(f):
        game.fighters.pop(key, None)
        return False, "Не удалось написать вам в ЛС — откройте бота и нажмите /start."
    await game.update_group_msgs()
    return True, ""


async def dungeon_join(bot: Bot, user: dict, gid: str) -> Tuple[bool, str]:
    game = GAMES.get(gid)
    if not isinstance(game, DungeonGame) or game.finished or game.phase != "lobby":
        return False, "Сбор в Подземелье уже закончился."
    if user["clan_id"] != game.dungeon_clan:
        return False, f"В Подземелье идут участники клана «{game.clan_title}» (вступить: /join в его группе)."
    key = str(user["user_id"])
    if key in game.fighters:
        return False, "Вы уже в этом Подземелье."
    for g in GAMES.values():
        if g is not game and key in g.fighters and not g.fighters[key].dead:
            return False, "Вы уже в другом бою. Выйти: /stop"
    f = game.add_player(user, clan_id=game.dungeon_clan)
    if not await game.ensure_player_msg(f):
        game.fighters.pop(key, None)
        return False, "Не удалось написать вам в ЛС — откройте бота и нажмите /start."
    await game.update_group_msgs()
    if game.can_start_early():
        await game.begin_dungeon()
    return True, ""


@router.callback_query(F.data == "clan:dungeon")
async def cb_clan_dungeon(cb: CallbackQuery, bot: Bot):
    if cb.message.chat.type == "private":
        return await cb.answer("Подземелье собирается в группе клана.", show_alert=True)
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    clan_id = clan["clan_id"]
    if user["clan_id"] != clan_id:
        return await cb.answer("Только для участников клана (/join).", show_alert=True)
    for g in GAMES.values():
        if isinstance(g, DungeonGame) and not g.finished and g.dungeon_clan == clan_id:
            return await cb.answer("🧌 Сбор в Подземелье уже идёт — нажмите «Войти» под сообщением.", show_alert=True)
    gid = f"d{next(DUNGEON_IDS)}"
    game = DungeonGame(gid, clan_id, clan["title"], bot)
    GAMES[gid] = game
    game.enter_lobby()
    ok, err = await dungeon_join(bot, user, gid)
    await game.update_group_msgs()
    note = "Вы в Подземелье — проверьте ЛС бота." if ok else err
    await cb.answer(note, show_alert=not ok)


@router.callback_query(F.data.startswith("clan:attack:"))
async def cb_start_attack(cb: CallbackQuery, bot: Bot):
    atk_id = cb.message.chat.id
    def_id = int(cb.data.split(":")[2])
    atk = db.get_clan(atk_id)
    dfn = db.get_clan(def_id)
    if not atk or not dfn or atk_id == def_id:
        return await cb.answer("Клан не найден.", show_alert=True)
    if not war_open(dfn):
        label = WAR_HOURS[(dfn.get("war_hours") or 0) % len(WAR_HOURS)][0]
        return await cb.answer(f"🔒 Крепость под защитой. Нападать можно: {label} (МСК)", show_alert=True)
    for g in GAMES.values():
        if g.is_war and not g.finished and {atk_id, def_id} & {g.attacker_clan, g.defender_clan}:
            return await cb.answer("⚔️ Одна из крепостей уже в осаде.", show_alert=True)

    gid = f"s{next(SIEGE_IDS)}"
    game = BattleGame(
        game_id=gid,
        mode="attack",
        title="🪝 Осада",
        castle_text=dfn["castle"],
        bot=bot,
        attacker_clan=atk_id,
        defender_clan=def_id,
    )
    GAMES[gid] = game
    game.enter_lobby()
    await game.update_group_msgs()

    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    note = "Осада объявлена! Нажмите «Драться» под сообщением."
    if user["clan_id"] == atk_id:
        ok, err = await siege_join(bot, user, gid, "a")
        note = "Вы в осаде — проверьте ЛС бота." if ok else err
    await cb.answer(note, show_alert=not note.startswith("Вы в осаде"))


@router.callback_query(F.data == "siege:me")
async def cb_siege_me(cb: CallbackQuery):
    for g in GAMES.values():
        f = g.fighters.get(str(cb.from_user.id))
        if f and g.mode in ("attack", "clash", "dungeon"):
            return await cb.answer(
                f"{f.emoji} {f.name}\n❤️ {f.hp}/{f.initial_hp}\n🏴 {f.kills}   💢 {f.damage_dealt}", show_alert=True)
    await cb.answer("Вы не в осаде.")


@router.callback_query(F.data == "siege:log")
async def cb_siege_log(cb: CallbackQuery):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    new = 0 if user.get("log_pos", 1) else 1
    db.update_user(user["user_id"], log_pos=new)
    await cb.answer("Лог боя: " + ("⬆️ сверху" if new else "⬇️ снизу"))


@router.callback_query(F.data == "siege:hint")
async def cb_siege_hint(cb: CallbackQuery):
    await cb.answer(
        "Нападающие побеждают, разрушив 👑 Трон или победив всех защитников. "
        "Защитники — уничтожив нападающих или продержавшись до конца таймера. "
        "Если на защиту никто не вышел — побеждают нападающие, если все покинули осаду — защитники. "
        "Админ группы может менять состав: кнопка «🛠 Состав». "
        "Любое сообщение боту в ЛС попадает в 💬 чат.", show_alert=True)


@router.callback_query(F.data == "siege:noinvite")
async def cb_siege_noinvite(cb: CallbackQuery):
    await cb.answer("У клана не задана ссылка-инвайт.")


@router.callback_query(F.data.startswith("siege:ready:"))
async def cb_siege_ready(cb: CallbackQuery):
    game = GAMES.get(cb.data.split(":", 2)[2])
    if not game or game.finished or game.phase != "lobby":
        return await cb.answer("Осада уже началась или закончилась.", show_alert=True)
    key = str(cb.from_user.id)
    if key not in game.fighters:
        return await cb.answer("Вы не в этой осаде.", show_alert=True)
    await game.toggle_ready(key)
    await cb.answer("✅ Готов!" if key in game.ready else "Готовность снята")


VASSAL_SORTS = {
    "l": ("level", "🀄", "Уровню"),
    "c": ("score", "🎗", "Рейтингу"),
    "m": ("money", "🪙", "Серебру"),
    "u": ("members", "👤", "Участникам"),
    "v": ("vassals", "ℹ️", "Вассалам"),
}


async def is_chat_admin(bot: Bot, chat_id: int, user_id: int) -> bool:
    try:
        member = await bot.get_chat_member(chat_id, user_id)
        return member.status in ("creator", "administrator")
    except Exception:
        return False


def vassals_screen(clan: dict) -> Tuple[str, InlineKeyboardMarkup]:
    lord = db.get_clan(clan["lord_id"]) if clan.get("lord_id") else None
    vassals = db.get_vassals(clan["clan_id"])
    parts = []
    if lord:
        parts.append(f"Ваш 🤴Лорд: {html.escape(lord['title'])}")
    if clan["level"] >= VASSAL_MIN_LEVEL:
        block = [f"<i>Вассалы клана <b>{html.escape(clan['title'])}</b> ℹ️{len(vassals)}</i>"]
        if vassals:
            block.append("")
        for i, v in enumerate(vassals[:15]):
            prefix = MEDALS[i] if i < 3 else f"{i + 1}. "
            block.append(f"{prefix}{html.escape(v['title'])} {v['castle_score']}🎗")
        parts.append("\n".join(block))
    else:
        parts.append(f"<i>Поднимитесь на {VASSAL_MIN_LEVEL}🀄 уровень крепости, чтобы брать ℹ️Вассалов!</i>")
    first = [InlineKeyboardButton(text="🔎🤴Найти Лорда", callback_data="vas:find:m:0")]
    if lord:
        first.append(InlineKeyboardButton(text="🤴Покинуть", callback_data="vas:leave"))
    last = [InlineKeyboardButton(text="🏯 <- Меню", callback_data="clan:menu")]
    if vassals:
        last.append(InlineKeyboardButton(text="🙇Прогнать", callback_data="vas:kickmenu"))
    return "\n\n".join(parts), InlineKeyboardMarkup(inline_keyboard=[first, last])


async def show_vassals(cb: CallbackQuery):
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    text, kb = vassals_screen(clan)
    await render(cb, text, kb)


@router.callback_query(F.data == "clan:vassals")
async def cb_clan_vassals(cb: CallbackQuery):
    if cb.message.chat.type == "private":
        return await cb.answer("Только в группе клана.", show_alert=True)
    await show_vassals(cb)
    await cb.answer()


@router.callback_query(F.data == "vas:hint")
async def cb_vas_hint(cb: CallbackQuery):
    await cb.answer(
        "Нажмите на крепость — её Лорду уйдёт заявка. Сортировка: 🀄 уровень, 🎗 рейтинг, 🪙 серебро, "
        "👤 участники, ℹ️ вассалы. Заявки, выход и изгнание — только для админов группы.", show_alert=True)


@router.callback_query(F.data.startswith("vas:find:"))
async def cb_vas_find(cb: CallbackQuery):
    if cb.message.chat.type == "private":
        return await cb.answer("Только в группе клана.", show_alert=True)
    _, _, sort, p = cb.data.split(":")
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    if clan.get("lord_id"):
        return await cb.answer("🤴 У вас уже есть Лорд. Сначала покиньте его.", show_alert=True)
    if sort not in VASSAL_SORTS:
        sort = "m"
    key, icon, name = VASSAL_SORTS[sort]
    total = db.count_lord_candidates(clan["clan_id"])
    pages = max(1, math.ceil(total / LORD_PAGE))
    page = max(0, min(int(p), pages - 1))
    found = db.lord_candidates(clan["clan_id"], key, LORD_PAGE, page * LORD_PAGE)
    text = f"<i>Поиск 🤴Лорда по {icon}{name}\n\nВыберите крепость, которой будете подчиняться:</i>"
    if not found:
        text += f"\n\nПока нет подходящих крепостей (нужен {VASSAL_MIN_LEVEL}🀄 уровень и свободные места)."
    rows = [[InlineKeyboardButton(text="💡", callback_data="vas:hint")] + [
        InlineKeyboardButton(text=("✅" if code == sort else "") + ic, callback_data=f"vas:find:{code}:0")
        for code, (_, ic, _) in VASSAL_SORTS.items()
    ]]
    for c in found:
        rows.append([InlineKeyboardButton(
            text=f"{icon}{c['metric']} 🤴 {c['title'][:28]}", callback_data=f"vas:ask:{c['clan_id']}")])
    rows.append([
        InlineKeyboardButton(text="<", callback_data=f"vas:find:{sort}:{max(0, page - 1)}"),
        InlineKeyboardButton(text=f"⬆️Стр. {page + 1}", callback_data=f"rti:{page + 1}:{pages}"),
        InlineKeyboardButton(text=">", callback_data=f"vas:find:{sort}:{min(pages - 1, page + 1)}"),
    ])
    rows.append([
        InlineKeyboardButton(text="🙇<-Вассалы", callback_data="clan:vassals"),
        InlineKeyboardButton(text="🏯 <- Меню", callback_data="clan:menu"),
    ])
    await render(cb, text, InlineKeyboardMarkup(inline_keyboard=rows))
    await cb.answer()


@router.callback_query(F.data.startswith("vas:ask:"))
async def cb_vas_ask(cb: CallbackQuery, bot: Bot):
    if cb.message.chat.type == "private":
        return await cb.answer("Только в группе клана.", show_alert=True)
    if not await is_chat_admin(bot, cb.message.chat.id, cb.from_user.id):
        return await cb.answer("Только админ группы клана может выбирать Лорда.", show_alert=True)
    lord_id = int(cb.data.split(":", 2)[2])
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    lord = db.get_clan(lord_id)
    if clan.get("lord_id"):
        return await cb.answer("У вас уже есть Лорд.", show_alert=True)
    if not lord or lord_id == clan["clan_id"] or lord.get("lord_id") == clan["clan_id"]:
        return await cb.answer("Эту крепость выбрать нельзя.", show_alert=True)
    if lord["level"] < VASSAL_MIN_LEVEL or db.count_vassals(lord_id) >= max_vassals(lord["level"]):
        return await cb.answer("У этой крепости нет свободных мест для вассалов.", show_alert=True)
    text = (
        f"О 🤴Лорды королевства <b>{html.escape(lord['title'])}</b>!\n\n"
        f"<b>{html.escape(clan['title'])}</b> желает стать вашим 🙇вассалом!\n"
        f"🀄{clan['level']} 🎗{clan['castle_score']} 📜{clan['scroll']} 🪙{clan['money']} "
        f"👤{len(db.get_clan_members(clan['clan_id']))} ℹ️{db.count_vassals(clan['clan_id'])}"
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="✅ Принять", callback_data=f"vas:acc:{clan['clan_id']}"),
        InlineKeyboardButton(text="❌ Отклонить", callback_data=f"vas:dec:{clan['clan_id']}"),
    ]])
    db.add_vassal_request(clan["clan_id"], lord_id)
    try:
        await bot.send_message(lord_id, text, reply_markup=kb)
    except Exception:
        db.del_vassal_requests(clan["clan_id"], lord_id)
        return await cb.answer("Не удалось отправить заявку: бот не состоит в группе этого клана.", show_alert=True)
    await cb.answer(f"📨 Заявка отправлена клану «{lord['title']}».", show_alert=True)


async def _finish_request_msg(cb: CallbackQuery, text: str):
    try:
        await cb.message.edit_text(text, reply_markup=None)
    except Exception:
        pass


@router.callback_query(F.data.startswith("vas:acc:"))
async def cb_vas_accept(cb: CallbackQuery, bot: Bot):
    lord_id = cb.message.chat.id
    if not await is_chat_admin(bot, lord_id, cb.from_user.id):
        return await cb.answer("Только админ группы клана может принимать вассалов.", show_alert=True)
    vassal_id = int(cb.data.split(":", 2)[2])
    if not db.has_vassal_request(vassal_id, lord_id):
        await _finish_request_msg(cb, "⌛ Заявка уже не актуальна.")
        return await cb.answer("Заявка уже не актуальна.", show_alert=True)
    lord = db.ensure_clan(lord_id, cb.message.chat.title or "Клан")
    vassal = db.get_clan(vassal_id)
    if not vassal or vassal.get("lord_id"):
        db.del_vassal_requests(vassal_id, lord_id)
        await _finish_request_msg(cb, "⌛ Заявка уже не актуальна.")
        return await cb.answer("У этого клана уже есть Лорд.", show_alert=True)
    if lord["level"] < VASSAL_MIN_LEVEL or db.count_vassals(lord_id) >= max_vassals(lord["level"]):
        return await cb.answer("Нет свободных мест для вассалов (повышайте уровень крепости).", show_alert=True)
    db.update_clan(vassal_id, lord_id=lord_id)
    db.del_vassal_requests(vassal_id)
    await _finish_request_msg(
        cb, f"🙇 <b>{html.escape(vassal['title'])}</b> теперь вассал клана <b>{html.escape(lord['title'])}</b>!")
    try:
        await bot.send_message(vassal_id, f"🤴 Клан <b>{html.escape(lord['title'])}</b> принял вас в вассалы!")
    except Exception:
        pass
    await cb.answer("Вассал принят")


@router.callback_query(F.data.startswith("vas:dec:"))
async def cb_vas_decline(cb: CallbackQuery, bot: Bot):
    lord_id = cb.message.chat.id
    if not await is_chat_admin(bot, lord_id, cb.from_user.id):
        return await cb.answer("Только админ группы клана может отклонять заявки.", show_alert=True)
    vassal_id = int(cb.data.split(":", 2)[2])
    db.del_vassal_requests(vassal_id, lord_id)
    lord = db.get_clan(lord_id) or {}
    await _finish_request_msg(cb, "❌ Заявка отклонена.")
    try:
        await bot.send_message(
            vassal_id, f"❌ Клан <b>{html.escape(lord.get('title', ''))}</b> отклонил вашу заявку в вассалы.")
    except Exception:
        pass
    await cb.answer("Отклонено")


@router.callback_query(F.data == "vas:leave")
async def cb_vas_leave(cb: CallbackQuery, bot: Bot):
    if not await is_chat_admin(bot, cb.message.chat.id, cb.from_user.id):
        return await cb.answer("Только админ группы клана может покинуть Лорда.", show_alert=True)
    clan = db.ensure_clan(cb.message.chat.id, cb.message.chat.title or "Клан")
    if not clan.get("lord_id"):
        return await cb.answer("У вас нет Лорда.", show_alert=True)
    db.update_clan(clan["clan_id"], lord_id=None)
    await show_vassals(cb)
    await cb.answer("🤴 Вы покинули Лорда.")


@router.callback_query(F.data == "vas:kickmenu")
async def cb_vas_kickmenu(cb: CallbackQuery, bot: Bot):
    if not await is_chat_admin(bot, cb.message.chat.id, cb.from_user.id):
        return await cb.answer("Только админ группы клана может прогонять вассалов.", show_alert=True)
    vassals = db.get_vassals(cb.message.chat.id)
    if not vassals:
        return await cb.answer("У вас нет вассалов.", show_alert=True)
    rows = [[InlineKeyboardButton(text=f"❌ {v['title'][:30]}", callback_data=f"vas:kick:{v['clan_id']}")]
            for v in vassals[:15]]
    rows.append([InlineKeyboardButton(text="🙇<-Вассалы", callback_data="clan:vassals")])
    await render(cb, "<i>🙇Прогнать — выберите вассала:</i>", InlineKeyboardMarkup(inline_keyboard=rows))
    await cb.answer()


@router.callback_query(F.data.startswith("vas:kick:"))
async def cb_vas_kick(cb: CallbackQuery, bot: Bot):
    if not await is_chat_admin(bot, cb.message.chat.id, cb.from_user.id):
        return await cb.answer("Только админ группы клана может прогонять вассалов.", show_alert=True)
    vassal_id = int(cb.data.split(":", 2)[2])
    vassal = db.get_clan(vassal_id)
    if not vassal or vassal.get("lord_id") != cb.message.chat.id:
        return await cb.answer("Это не ваш вассал.", show_alert=True)
    db.update_clan(vassal_id, lord_id=None)
    lord = db.get_clan(cb.message.chat.id) or {}
    try:
        await bot.send_message(vassal_id, f"🙇 Лорд <b>{html.escape(lord.get('title', ''))}</b> прогнал вас из вассалов.")
    except Exception:
        pass
    await show_vassals(cb)
    await cb.answer("Вассал прогнан")


# ==============================================================================
# УПРАВЛЕНИЕ СОСТАВОМ ОСАДЫ (только админ группы клана)
# 💡 — включить игрока в осаду, ❌ — исключить, ⬆️ — повысить приоритет
# ==============================================================================


def siege_panel(game: BattleGame, side: str, page: int) -> Tuple[str, InlineKeyboardMarkup, int]:
    cid = game.attacker_clan if side == "a" else game.defender_clan
    title = html.escape(game.clans[cid]["title"])
    members = db.get_clan_members(cid)
    inside = {f.user_id: f for f in game.humans(cid)}
    members.sort(key=lambda m: (m["user_id"] not in inside, -game.priority.get(str(m["user_id"]), 0)))
    ranked = sorted((k for k, v in game.priority.items() if v), key=lambda k: -game.priority[k])
    pages = max(1, math.ceil(len(members) / SG_PAGE))
    page = max(0, min(page, pages - 1))
    gid = game.game_id
    rows = []
    for m in members[page * SG_PAGE:(page + 1) * SG_PAGE]:
        uid = m["user_id"]
        label = f"{m['mask']}{m['name'][:14]}"
        tail = f"{gid}:{side}:{uid}:{page}"
        if uid in inside:
            key = str(uid)
            star = f"⬆️{ranked.index(key) + 1}" if key in ranked else "⬆️"
            rows.append([
                InlineKeyboardButton(text=f"❌ {label}", callback_data=f"sg:exc:{tail}"),
                InlineKeyboardButton(text=star, callback_data=f"sg:pri:{tail}"),
            ])
        else:
            rows.append([InlineKeyboardButton(text=f"💡 {label}", callback_data=f"sg:inc:{tail}")])
    rows.append([
        InlineKeyboardButton(text="<", callback_data=f"sg:pg:{gid}:{side}:{max(0, page - 1)}"),
        InlineKeyboardButton(text=f"Стр. {page + 1}/{pages}", callback_data=f"rti:{page + 1}:{pages}"),
        InlineKeyboardButton(text=">", callback_data=f"sg:pg:{gid}:{side}:{min(pages - 1, page + 1)}"),
    ])
    rows.append([InlineKeyboardButton(text="✖️ Закрыть", callback_data="sg:close")])
    text = (
        f"🛠 <b>Состав осады — {title}</b>\n\n"
        "💡 включить игрока в осаду\n❌ исключить\n"
        "⬆️ повысить приоритет (первыми занимают места в крепости)\n\n"
        f"В осаде: {len(inside)}"
    )
    return text, InlineKeyboardMarkup(inline_keyboard=rows), page


@router.callback_query(F.data.startswith("sg:"))
async def cb_siege_manage(cb: CallbackQuery, bot: Bot):
    parts = cb.data.split(":")
    act = parts[1]
    if act == "close":
        try:
            await cb.message.delete()
        except Exception:
            pass
        return await cb.answer()
    gid, side = parts[2], parts[3]
    game = GAMES.get(gid)
    if not game or game.finished or not game.is_war or game.phase != "lobby":
        return await cb.answer("Осада уже началась или закончилась.", show_alert=True)
    cid = game.attacker_clan if side == "a" else game.defender_clan
    if cb.message.chat.id != cid:
        return await cb.answer("Это не ваш клан.", show_alert=True)
    if not await is_chat_admin(bot, cid, cb.from_user.id):
        return await cb.answer("Только админ группы клана.", show_alert=True)

    if act == "panel":
        text, kb, _ = siege_panel(game, side, 0)
        await cb.message.answer(text, reply_markup=kb)
        return await cb.answer()

    page = int(parts[-1])
    note = ""
    if act in ("inc", "exc", "pri"):
        uid = int(parts[4])
        key = str(uid)
        if act == "inc":
            target = db.get_user(uid)
            if not target or target["clan_id"] != cid:
                return await cb.answer("Игрок не состоит в клане.", show_alert=True)
            ok, err = await siege_join(bot, target, gid, side)
            if not ok:
                return await cb.answer(err, show_alert=True)
            note = "💡 Игрок включён в осаду"
        elif act == "exc":
            f = game.fighters.pop(key, None)
            if not f:
                return await cb.answer("Игрока нет в осаде.", show_alert=True)
            game.ready.discard(key)
            game.priority.pop(key, None)
            game.add_log(f"❌ {f.icon}{f.short_name} исключён из осады")
            if f.msg_id:
                try:
                    await bot.edit_message_text(
                        chat_id=f.user_id, message_id=f.msg_id, text="❌ Вас исключили из осады.",
                        reply_markup=InlineKeyboardMarkup(inline_keyboard=[]))
                except Exception:
                    pass
            await game.on_player_left()
            note = "❌ Игрок исключён"
        else:
            if key not in game.fighters:
                return await cb.answer("Игрока нет в осаде.", show_alert=True)
            game.priority[key] = max(game.priority.values(), default=0) + 1
            await game.update_group_msgs()
            note = "⬆️ Приоритет повышен"
    if not game.finished and game.phase == "lobby":
        text, kb, _ = siege_panel(game, side, page)
        await safe_edit(cb.message, text, kb)
    await cb.answer(note)


@router.callback_query(F.data == "dg:hint")
async def cb_dg_hint(cb: CallbackQuery):
    await cb.answer(
        f"Соберите от {DUNGEON_MIN_PLAYERS} бойцов клана. Начать можно раньше срока — когда все нажмут «Готов». "
        f"Победите дракона 🐉 и шагните в открывшийся портал 🌀 — {DUNGEON_REWARD_COINS}🪙 каждому, "
        f"клану {DUNGEON_REWARD_CLAN_COINS}🪙 и {DUNGEON_REWARD_SCROLLS}📜. "
        "Монстры бьют всегда, а если вы ближе 3 клеток — идут на вас. 🛡 спасает от огня и клыков. "
        "Любое сообщение боту в ЛС попадает в 💬 чат.", show_alert=True)


@router.callback_query(F.data.startswith("dg:ready:"))
async def cb_dg_ready(cb: CallbackQuery):
    game = GAMES.get(cb.data.split(":", 2)[2])
    if not isinstance(game, DungeonGame) or game.finished or game.phase != "lobby":
        return await cb.answer("Сбор уже закончился.", show_alert=True)
    key = str(cb.from_user.id)
    if key not in game.fighters:
        return await cb.answer("Вы не в этом Подземелье.", show_alert=True)
    await game.toggle_ready(key)
    if game.phase == "lobby":
        await cb.answer("✅ Готов!" if key in game.ready else "Готовность снята")
    else:
        await cb.answer("🧌 Вперёд!")


# ==============================================================================
# АРЕНА, КВЕСТ И УПРАВЛЕНИЕ БОЕМ
# ==============================================================================


async def join_arena(bot: Bot, user: dict) -> str:
    arena = GAMES.get(ARENA_ID)
    if not arena or arena.finished:
        arena = BattleGame(
            game_id=ARENA_ID,
            mode="arena",
            title="🏟 Главная Арена",
            castle_text=generate_random_castle(7, 8, 0.3),
            bot=bot,
        )
        # состав арены из архива: 2 крысы, пёс, овца (+ 👹 Огр с респауном раз в 6 минут)
        for mt in ("rat", "rat", "dog", "sheep", "ogre_arena"):
            arena.add_mob(mt)
        GAMES[ARENA_ID] = arena
        arena.start()
    existing = arena.fighters.get(str(user["user_id"]))
    if existing and not existing.dead:
        return "Вы уже на Арене!"
    for g in GAMES.values():
        f = g.fighters.get(str(user["user_id"]))
        if g is not arena and f and not f.dead and g.mode != "arena":
            return "Вы уже в другом бою. Выйти: /stop"
    arena.add_player(user)
    await arena.broadcast()
    return "🏟 Вы вышли на Арену!"


@router.callback_query(F.data == "arena:join")
async def cb_arena_join(cb: CallbackQuery, bot: Bot):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    note = await join_arena(bot, user)
    await cb.answer(note, show_alert=note.startswith("Вы уже"))


@router.message(Command("arena"))
async def cmd_arena(message: Message, bot: Bot):
    if message.chat.type != "private":
        return await message.answer(f"🏟 Арена открывается в личных сообщениях: https://t.me/{BOT_USERNAME}?start=arena")
    user = db.ensure_user(message.from_user.id, message.from_user.full_name, message.from_user.username)
    note = await join_arena(bot, user)
    if note.startswith("Вы уже"):
        await message.answer(note)


async def start_quest(bot: Bot, user: dict):
    gid = f"quest_{user['user_id']}_{int(time.time())}"
    quest_map = (
        "🌳🏠🚪🌳🌳🌳\n"
        "🌳🏚👾👾🏚🌳\n"
        "🌳🏚🕸🕸👾🚪\n"
        "🚪🕸🕸🕸🏚🌳\n"
        "🌳🏠🕸🕸🏚🌳\n"
        "🌳🌳😼🕸🏠🌳\n"
        "🌳🌳🏠🏚🌳🌳"
    )
    game = BattleGame(game_id=gid, mode="quest", title="📜 Бой с бандитами", castle_text=quest_map, bot=bot)
    game.add_player(user, clan_id=1)
    for mt in ("beggar", "bandit", "bandit_boss"):   # Попрошайка 10 ❤️, Бандит 15 ❤️, Бандит 20 ❤️
        game.add_mob(mt, clan_id=-1)
    GAMES[gid] = game
    game.start()
    await game.broadcast()


@router.callback_query(F.data == "quest:start")
async def cb_quest_start(cb: CallbackQuery, bot: Bot):
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    await cb.answer("⚔️ Бой начался!")
    await start_quest(bot, user)


@router.callback_query(F.data.startswith("tap:"))
async def cb_tap(cb: CallbackQuery):
    _, gid, xs, ys = cb.data.split(":")
    game = GAMES.get(gid)
    if not game:
        return await cb.answer("Игра уже завершена.", show_alert=True)
    fighter = game.fighters.get(str(cb.from_user.id))
    if not fighter:
        return await cb.answer("Вы не участвуете в этой битве.", show_alert=True)

    res = await game.handle_tap(fighter, int(xs), int(ys))
    await cb.answer(res)


@router.callback_query(F.data.startswith("leave_game:"))
async def cb_leave_game(cb: CallbackQuery):
    gid = cb.data.split(":", 1)[1]
    game = GAMES.get(gid)
    if not game:
        return await cb.answer("Игра уже завершена.")
    fighter = game.fighters.pop(str(cb.from_user.id), None)
    if fighter:
        game.add_log(f"🏁 {fighter.icon}{fighter.short_name} покидает бой.")
    if game.mode == "quest":
        game.stop()
        GAMES.pop(gid, None)
    if game.mode in ("attack", "clash", "dungeon", "duel"):
        await game.on_player_left()
    await cb.message.answer("🔜 Вы покинули битву.")
    await cb.answer()


@router.message(Command("stop"))
async def cmd_stop(message: Message):
    uid = str(message.from_user.id)
    left = False
    for gid, game in list(GAMES.items()):
        if uid in game.fighters:
            f = game.fighters.pop(uid)
            game.add_log(f"🏁 {f.icon}{f.short_name} покидает бой.")
            if game.mode == "quest":
                game.stop()
                GAMES.pop(gid, None)
            if game.mode in ("attack", "clash", "dungeon", "duel"):
                await game.on_player_left()
            left = True
    if left:
        await message.answer("🔜 Вы вышли из битвы.")
    else:
        await message.answer("Вы сейчас не находитесь в бою.")


async def handle_input_text(message: Message, state: Tuple[str, Optional[int]]):
    kind, cid = state
    uid = message.from_user.id
    txt = message.text.strip()
    delete = txt == "-"
    user = db.ensure_user(uid, message.from_user.full_name, message.from_user.username)

    if kind == "bio":
        db.update_user(uid, bio="" if delete else txt[:BIO_MAX])
        return await show_profile(message)
    if kind == "avatar":
        if delete:
            db.update_user(uid, photo=None)
            return await show_profile(message)
        return await message.answer("🏞 Нужна именно фотография. Попробуйте ещё раз через профиль.")

    # клановые настройки: проверяем, что игрок всё ещё в этом клане и пишет в том же чате
    if cid is None or message.chat.id != cid or user["clan_id"] != cid:
        return
    clan = db.get_clan(cid)
    if not clan:
        return
    if kind == "clan_desc":
        db.update_clan(cid, description="" if delete else txt[:DESC_MAX])
    elif kind == "clan_invite":
        link = txt
        if not delete and not (link.startswith("https://t.me/") or link.startswith("t.me/")):
            return await message.answer("🔗 Нужна ссылка вида https://t.me/+xxxxxxxx")
        if link.startswith("t.me/"):
            link = "https://" + link
        db.update_clan(cid, invite="" if delete else link)
    elif kind == "clan_avatar":
        if not delete:
            return await message.answer("🏞 Нужна именно фотография. Нажмите «Аватар» ещё раз.")
        db.update_clan(cid, photo=None)
    await send_castle_menu(message, db.get_clan(cid))


@router.message(F.photo)
async def handle_photo(message: Message):
    uid = message.from_user.id
    state = INPUT_STATE.get(uid)
    if not state or state[0] not in ("avatar", "clan_avatar"):
        return
    INPUT_STATE.pop(uid, None)
    kind, cid = state
    file_id = message.photo[-1].file_id
    user = db.ensure_user(uid, message.from_user.full_name, message.from_user.username)
    if kind == "avatar":
        db.update_user(uid, photo=file_id)
        text, kb, photo = build_card(db.get_user(uid))
        await message.answer("✅ Аватар сохранён!")
        return await render(message, text, kb, photo)
    if message.chat.id != cid or user["clan_id"] != cid:
        return
    db.update_clan(cid, photo=file_id)
    await send_castle_menu(message, db.get_clan(cid))


@router.message(F.text)
async def handle_text_states(message: Message):
    uid = message.from_user.id
    state = INPUT_STATE.pop(uid, None)
    if state:
        await handle_input_text(message, state)
        return
    if uid in BUILD_STATE:
        clan_id = BUILD_STATE.pop(uid)
        clan = db.get_clan(clan_id)
        if not clan:
            return
        parsed = parse_castle_text(message.text, level=clan["level"])
        new_castle = grid_to_text(parsed)
        db.update_clan(clan_id, castle=new_castle)
        await message.answer(f"✔️ Крепость обновлена!\n\n{new_castle}")
        return
    if message.chat.type == "private":
        for game in list(GAMES.values()):
            f = game.fighters.get(str(uid))
            if f and game.mode in ("attack", "clash", "dungeon") and not game.finished:
                game.add_log(f"{f.icon}{f.short_name}💬: {html.escape(message.text[:80])}")
                break



# ==============================================================================
# ДУЭЛИ (inline-вызов), ТУРНИРЫ, ОБУЧЕНИЕ
# ==============================================================================

DUEL_IDS = itertools.count(1)
DUEL_CLAIMED: set = set()


def user_busy(uid: int) -> bool:
    return any((f := g.fighters.get(str(uid))) and not f.dead and g.mode != "arena" for g in GAMES.values())


class DuelGame(BattleGame):
    """🥊 Дуэль 1 на 1 (карта из архива). Победа — гибель соперника, сдача или больше ❤️ по таймеру."""

    def __init__(self, game_id: str, bot: Bot, users: List[dict], on_done: Optional[Callable] = None,
                 title: str = "🥊 Дуэль", bet: int = 0, inline_id: Optional[str] = None):
        super().__init__(game_id, "duel", title, DUEL_MAP, bot)
        self.phase = "battle"
        self.battle_deadline = time.time() + DUEL_SECONDS
        self.on_done = on_done
        self.bet = bet
        self.inline_id = inline_id
        self.final_text = ""
        self.logs = ["🥊 Дуэль началась!"]
        self.roster: Dict[int, Fighter] = {}
        for u in users:
            self.roster[u["user_id"]] = self.add_player(u, clan_id=u["user_id"])

    def render_text(self, viewer: Fighter) -> str:
        if self.phase == "finished" and self.final_text:
            return self.final_text
        left = max(0, int(self.battle_deadline - time.time()))
        bet = f" · 💰{self.bet}🪙" if self.bet else ""
        return super().render_text(viewer) + f"\n⏳ До конца дуэли: {left // 60}:{left % 60:02d}{bet}"

    async def _on_tick(self) -> bool:
        if time.time() > self.battle_deadline:
            await self.finish_game(winner_clan=None, reason="⌛ Время вышло — победа по ❤️")
            return True
        return False

    async def on_player_left(self):
        if self.finished:
            return
        alive = [f for f in self.fighters.values() if not f.dead]
        if len(alive) == 1:
            await self.finish_game(winner_clan=alive[0].clan_id, reason="🏳️ Соперник сдался")
        elif not alive:
            await self.finish_game(winner_clan=None, reason="🏳️ Оба покинули дуэль")

    async def finish_game(self, winner_clan: Optional[int] = None, escaped_user: Optional[int] = None,
                          reason: str = ""):
        if self.finished:
            return
        self.stop()
        self.phase = "finished"
        fs = list(self.roster.values())
        win = next((f for f in fs if winner_clan is not None and f.clan_id == winner_clan), None)
        if win is None:   # таймер: больше ❤️ (при равенстве — жребий)
            present = [f for f in fs if not f.dead and f.key in self.fighters] or fs
            best = max(f.hp for f in present)
            win = random.choice([f for f in present if f.hp == best])
        lose = next((f for f in fs if f is not win), None)
        extra = ""
        if lose is not None:
            if not lose.dead and win.user_id and lose.user_id:   # победа не убийством — Elo считаем здесь
                u1, u2 = db.get_user(win.user_id), db.get_user(lose.user_id)
                if u1 and u2:
                    da, _ = calculate_elo(u1["castle_score"], u2["castle_score"], k=4)
                    loss = min(da, u2["castle_score"])
                    db.add_user_item(win.user_id, "castle_score", da)
                    db.add_user_item(lose.user_id, "castle_score", -loss)
                    extra = f" +{da}🎗"
        if self.bet and lose is not None:
            db.add_user_item(win.user_id, "money", self.bet * 2)
            extra += f" 💰+{self.bet * 2}🪙"
        lines = [f"<b>{html.escape(self.title)}</b> окончена!", ""]
        lines.append(f"🏆 {win.icon} <b>{html.escape(win.name[:20])}</b>{extra}")
        if lose is not None:
            lines.append(f"💀 {lose.emoji} {html.escape(lose.name[:20])}")
        if reason:
            lines += ["", reason]
        self.final_text = "\n".join(lines)
        await self.broadcast(final=True)
        # уведомление игрока, который сдался (его уже нет в fighters)
        if lose is not None and lose.key not in self.fighters and lose.user_id:
            try:
                await self.bot.send_message(lose.user_id, self.final_text)
            except Exception:
                pass
        if self.inline_id:
            try:
                await self.bot.edit_message_text(self.final_text, inline_message_id=self.inline_id, reply_markup=None)
            except Exception:
                pass
        GAMES.pop(self.game_id, None)
        if self.on_done:
            try:
                self.on_done(win.user_id)
            except Exception:
                logger.exception("duel on_done")


async def start_duel(bot: Bot, users: List[dict], title: str = "🥊 Дуэль", on_done: Optional[Callable] = None,
                     bet: int = 0, inline_id: Optional[str] = None) -> Tuple[Optional[DuelGame], Optional[int]]:
    """Создаёт дуэль. Возвращает (игра, None) или (None, id игрока, которому нельзя написать в ЛС)."""
    gid = f"du{next(DUEL_IDS)}"
    game = DuelGame(gid, bot, users, on_done=on_done, title=title, bet=bet, inline_id=inline_id)
    for f in game.roster.values():
        if not await game.ensure_player_msg(f):
            return None, f.user_id
    GAMES[gid] = game
    game.start()
    await game.broadcast()
    return game, None


# ---- inline-вызов ----

@router.inline_query()
async def inline_duel(q: InlineQuery):
    me = db.ensure_user(q.from_user.id, q.from_user.full_name, q.from_user.username)
    digits = "".join(ch for ch in (q.query or "") if ch.isdigit())
    bet = int(digits) if digits else 0
    bet = min(bet, 10000)
    money = (db.get_user(me["user_id"]) or {}).get("money", 0)
    uid = q.from_user.id
    if bet and money < bet:
        res = InlineQueryResultArticle(
            id=f"nomoney{bet}", title="🪙 Недостаточно серебра",
            description=f"У вас {money}🪙, ставка {bet}🪙",
            input_message_content=InputTextMessageContent(message_text="🥊 Дуэль"),
        )
        return await q.answer([res], cache_time=0, is_personal=True)
    label = f"💰{bet} — принять ставку" if bet else "⚔️ Принять вызов"
    kb = InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text=label, callback_data=f"duel:acc:{uid}:{bet}")]])
    text = (f"Вызываю вас на <b>🥊 Дуэль</b> на 💰<b>{bet}</b>🪙!" if bet else "Вызываю вас на <b>🥊 Дуэль</b>!")
    text += f"\n{me['mask']} {html.escape(me['name'])}"
    res = InlineQueryResultArticle(
        id=f"duel{uid}_{bet}",
        title=(f"💰{bet} | 🥊 Дуэль" if bet else "🥊 Дуэль"),
        description=(f"Предложить дуэль на {bet}🪙" if bet else "Предложить дуэль 1 на 1"),
        input_message_content=InputTextMessageContent(message_text=text, parse_mode="HTML"),
        reply_markup=kb,
    )
    await q.answer([res], cache_time=0, is_personal=True)


@router.callback_query(F.data.startswith("duel:acc:"))
async def cb_duel_accept(cb: CallbackQuery, bot: Bot):
    _, _, cid, bet_s = cb.data.split(":")
    cid, bet = int(cid), int(bet_s)
    me = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    if me["user_id"] == cid:
        return await cb.answer("Нельзя принять свой вызов 🙂", show_alert=True)
    chal = db.get_user(cid)
    if not chal:
        return await cb.answer("Вызов недействителен.", show_alert=True)
    key = cb.inline_message_id or (f"{cb.message.chat.id}:{cb.message.message_id}" if cb.message else cb.id)
    if key in DUEL_CLAIMED:
        return await cb.answer("Этот вызов уже принят.", show_alert=True)
    if user_busy(cid) or user_busy(me["user_id"]):
        return await cb.answer("Один из бойцов уже в бою. Выйти: /stop", show_alert=True)
    if bet and ((chal.get("money", 0) < bet) or ((db.get_user(me["user_id"]) or {}).get("money", 0) < bet)):
        return await cb.answer("У кого-то не хватает серебра для ставки.", show_alert=True)
    DUEL_CLAIMED.add(key)
    game, failed = await start_duel(bot, [chal, db.get_user(me["user_id"])], bet=bet, inline_id=cb.inline_message_id)
    if not game:
        DUEL_CLAIMED.discard(key)
        who = "Вы" if failed == me["user_id"] else "Соперник"
        return await cb.answer(f"{who} не открыл(а) бота в ЛС — нажмите /start у бота и повторите.", show_alert=True)
    if bet:
        db.add_user_item(chal["user_id"], "money", -bet)
        db.add_user_item(me["user_id"], "money", -bet)
    text = (f"🥊 <b>Дуэль:</b> {chal['mask']} {html.escape(chal['name'])} vs {me['mask']} {html.escape(me['name'])}"
            f"{f' · 💰{bet}🪙' if bet else ''}\nБой идёт в личных сообщениях с ботом!")
    try:
        if cb.inline_message_id:
            await bot.edit_message_text(text, inline_message_id=cb.inline_message_id, reply_markup=None)
        elif cb.message:
            await cb.message.edit_text(text, reply_markup=None)
    except Exception:
        pass
    await cb.answer("⚔️ Дуэль началась — проверьте ЛС бота!")


# ---- турниры (из архива: tournament/regular.js, manual.js) ----

@dataclass
class Tournament:
    title: str
    deadline: float
    chat_id: Optional[int] = None
    players: Dict[int, dict] = field(default_factory=dict)
    msg_id: Optional[int] = None
    state: str = "reg"       # reg → run → done
    status: str = ""
    task: Optional[asyncio.Task] = None


TOURNAMENT: Optional[Tournament] = None


def tournament_text(t: Tournament) -> str:
    left = max(0, int(t.deadline - time.time()))
    lines = [f"🏆 <b>{html.escape(t.title)}</b>", "<i>Дуэли 1 на 1 по олимпийской системе. Победитель получает "
             f"{TOURNAMENT_PRIZES[1]}🪙, финалист — {TOURNAMENT_PRIZES[2]}🪙.</i>", ""]
    if t.state == "reg":
        lines.append(f"📝 Регистрация открыта! До старта {left // 60}:{left % 60:02d}")
    elif t.status:
        lines.append(t.status)
    lines.append("")
    lines += [f"{u['mask']} {html.escape(u['name'][:20])} {u['castle_score']}🎗" for u in list(t.players.values())[:30]] or ["— пока никого —"]
    return "\n".join(lines)


def tournament_kb(t: Tournament) -> Optional[InlineKeyboardMarkup]:
    if t.state != "reg":
        return None
    return InlineKeyboardMarkup(inline_keyboard=[[
        InlineKeyboardButton(text="🏆 Участвовать", callback_data="tr:join"),
        InlineKeyboardButton(text="🚪 Выйти", callback_data="tr:leave"),
    ]])


async def tournament_refresh(bot: Bot, t: Tournament):
    if t.chat_id and t.msg_id:
        try:
            await bot.edit_message_text(chat_id=t.chat_id, message_id=t.msg_id, text=tournament_text(t),
                                        reply_markup=tournament_kb(t))
        except Exception:
            pass


async def open_tournament(bot: Bot, deadline: float, chat_id: Optional[int] = None,
                          title: str = "🥊 Турнир дуэлей") -> Optional[Tournament]:
    global TOURNAMENT
    if TOURNAMENT is not None:
        return None
    t = Tournament(title=title, deadline=deadline, chat_id=chat_id or (TOURNAMENT_CHAT_ID or None))
    TOURNAMENT = t
    if t.chat_id:
        try:
            m = await bot.send_message(t.chat_id, tournament_text(t), reply_markup=tournament_kb(t))
            t.msg_id = m.message_id
        except Exception:
            logger.warning("tournament: не удалось отправить объявление в чат")
    t.task = asyncio.create_task(run_tournament(bot, t))
    return t


async def run_tournament(bot: Bot, t: Tournament):
    global TOURNAMENT
    try:
        while time.time() < t.deadline:
            await asyncio.sleep(min(30.0, max(1.0, t.deadline - time.time())))
            await tournament_refresh(bot, t)
        t.state = "run"
        players = [db.get_user(uid) or u for uid, u in t.players.items()]
        if len(players) < 2:
            t.state, t.status = "done", "❌ Турнир отменён: нужно минимум 2 участника."
            await tournament_refresh(bot, t)
            return
        rnd, runner_up = 1, None
        while len(players) > 1:
            random.shuffle(players)
            bye = players.pop() if len(players) % 2 else None
            pairs = list(zip(players[0::2], players[1::2]))
            t.status = f"⚔️ Раунд {rnd}: " + "; ".join(f"{a['mask']}{html.escape(a['name'][:10])} vs {b['mask']}{html.escape(b['name'][:10])}" for a, b in pairs)
            if bye:
                t.status += f"\n🎟 Без пары проходит: {bye['mask']}{html.escape(bye['name'][:12])}"
            await tournament_refresh(bot, t)
            loop = asyncio.get_running_loop()
            futs = []
            for a, b in pairs:
                fut = loop.create_future()
                futs.append(fut)
                game, failed = await start_duel(
                    bot, [a, b], title=f"{t.title}: раунд {rnd}",
                    on_done=lambda uid, fut=fut: (not fut.done()) and fut.set_result(uid))
                if not game:   # одному из бойцов нельзя написать в ЛС — он проигрывает
                    fut.set_result(b["user_id"] if failed == a["user_id"] else a["user_id"])
            winners = []
            for (a, b), fut in zip(pairs, futs):
                try:
                    uid = await asyncio.wait_for(fut, DUEL_SECONDS + 90)
                except asyncio.TimeoutError:
                    uid = random.choice([a["user_id"], b["user_id"]])
                win = a if a["user_id"] == uid else b
                runner_up = b if win is a else a
                winners.append(db.get_user(win["user_id"]) or win)
            players = winners + ([bye] if bye else [])
            rnd += 1
        champ = players[0]
        for place, u in ((1, champ), (2, runner_up)):
            if u and place in TOURNAMENT_PRIZES:
                db.add_user_item(u["user_id"], "money", TOURNAMENT_PRIZES[place])
        t.state = "done"
        t.status = (f"🏆 Победитель: {champ['mask']} <b>{html.escape(champ['name'])}</b> +{TOURNAMENT_PRIZES[1]}🪙"
                    + (f"\n🥈 Финалист: {runner_up['mask']} {html.escape(runner_up['name'])} +{TOURNAMENT_PRIZES[2]}🪙" if runner_up else ""))
        await tournament_refresh(bot, t)
        if t.chat_id:
            try:
                await bot.send_message(t.chat_id, t.status)
            except Exception:
                pass
        for u in t.players.values():
            try:
                await bot.send_message(u["user_id"], "🏁 Турнир завершён!\n" + t.status)
            except Exception:
                pass
    except asyncio.CancelledError:
        raise
    except Exception:
        logger.exception("tournament crashed")
    finally:
        TOURNAMENT = None


@router.callback_query(F.data == "tr:join")
async def cb_tr_join(cb: CallbackQuery, bot: Bot):
    t = TOURNAMENT
    if not t or t.state != "reg":
        return await cb.answer("Регистрация на турнир закрыта.", show_alert=True)
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    try:
        await bot.send_chat_action(user["user_id"], "typing")
    except Exception:
        return await cb.answer("Сначала откройте бота в ЛС и нажмите /start — бои проходят там.", show_alert=True)
    t.players[user["user_id"]] = user
    await tournament_refresh(bot, t)
    await cb.answer("✅ Вы в турнире! Старт в назначенное время — бой придёт в ЛС.", show_alert=True)


@router.callback_query(F.data == "tr:leave")
async def cb_tr_leave(cb: CallbackQuery, bot: Bot):
    t = TOURNAMENT
    if t and t.state == "reg":
        t.players.pop(cb.from_user.id, None)
        await tournament_refresh(bot, t)
    await cb.answer("Вы вышли из турнира.")


@router.message(Command("tournament"))
async def cmd_tournament(message: Message, command: CommandObject, bot: Bot):
    """Как в архиве (tournament/manual.js): админ группы организует турнир, регистрация — N минут (по умолчанию 30)."""
    if message.chat.type == "private":
        return await message.answer("🏆 Турнир объявляется в группе (команду даёт админ). Расписание — в меню «🥊 Дуэль».")
    if not await is_chat_admin(bot, message.chat.id, message.from_user.id):
        return await message.answer("✋🏻 Только администраторы могут организовать турнир!")
    if TOURNAMENT is not None:
        return await message.answer("🕘 Уже идёт турнир. Возможен запуск только одного турнира за раз!")
    minutes = TOURNAMENT_REG_SECONDS // 60
    if command and command.args and command.args.strip().isdigit():
        minutes = max(1, min(120, int(command.args.strip())))
    await open_tournament(bot, time.time() + minutes * 60, chat_id=message.chat.id)


async def tournament_scheduler(bot: Bot):
    """Турниры в 12:00 и 20:00 МСК; регистрация открывается за 30 минут до старта."""
    opened = set()
    while True:
        try:
            await asyncio.sleep(20)
            now = datetime.now(MSK)
            for h, m in TOURNAMENT_START_TIMES:
                start = now.replace(hour=h, minute=m, second=0, microsecond=0)
                open_at = start - timedelta(seconds=TOURNAMENT_REG_SECONDS)
                key = (now.date(), h, m)
                if open_at <= now < start and key not in opened and TOURNAMENT is None:
                    opened.add(key)
                    await open_tournament(bot, deadline=start.timestamp(),
                                          title=f"🥊 Турнир дуэлей {h:02d}:{m:02d} МСК")
        except asyncio.CancelledError:
            raise
        except Exception:
            logger.exception("tournament_scheduler")


# ---- обучение (из архива: tutorial/user.js, group.js) ----

def _tkb(rows) -> Optional[InlineKeyboardMarkup]:
    if not rows:
        return None
    return InlineKeyboardMarkup(inline_keyboard=[[InlineKeyboardButton(text=t, callback_data=c) for t, c in r] for r in rows])


_TUT_NO_MORE = [[("✖️ Нет", "tut:bandits")]]
TUTORIAL: Dict[str, List[dict]] = {
    "enter": [
        {"text": "<i><b>😿 И почему...</b></i>", "time": 1.5, "kb": [[("⚔️ Драться", "tut:quick")]]},
        {"text": "<i><b>😿 Почему этот мир меня не любит?!</b></i>", "time": 2},
        {"text": "<i><b>😿 А я же его так люблю</b></i>", "time": 2},
        {"text": "<i><b>🙀 О, а ты кто?</b></i>", "time": 2},
        {"text": "<i><b>😿 Дай грош, а?</b></i>", "kb": [[("✖️ Нет", "tut:no"), ("🪙 Возьми", "tut:more")]]},
    ],
    "no": [{"text": "<i><b>😿 А я сказал дай!</b></i>", "kb": [[("✖️ Нет", "tut:bandits"), ("🪙 Возьми", "tut:more1")]]}],
    "more": [{"text": "<i><b>😿 — Дай еще бедному коту!</b></i>", "kb": [[("✖️ Нет", "tut:bandits"), ("🪙 Возьми", "tut:more1")]]}],
    "more1": [{"text": "<i><b>😿 — Дай, дай, дай еще бедному коту!</b></i>", "kb": [[("✖️ Нет", "tut:bandits"), ("🪙 Возьми", "tut:more2")]]}],
    "more2": [{"text": "<i><b>😿 — Даааааай даааай да-а-а!</b></i>", "kb": [[("✖️ Нет", "tut:bandits"), ("🪙 Возьми", "tut:moneyover")]]}],
    "moneyover": [
        {"text": "Пусто... ", "time": 2},
        {"text": "Вы отдали все деньги, вам <b>больше нечего дать попрошайке!</b>", "kb": [[("✖️ Нет денег", "tut:bandits")]]},
    ],
    "bandits": [
        {"text": "<i><b>😿 Лучше бы дал.</b></i>", "time": 3},
        {"text": "<i><b>😿 Решил помогать - так помогай!</b></i>", "time": 3},
        {"text": "Вы слышите шаги из-за угла...", "time": 3},
        {"text": "<i><b>😾 Ну что ж ты пожалел монетку, а, кот?</b></i>", "time": 3},
        {"text": "<i><b>😾 Нехорошо, не хорошо</b></i>", "time": 2},
        {"text": "<i><b>😾 Но мы тебе поможем</b></i>", "kb": [[("⚔️ Драться", "tut:fight"), ("💨 Бежать", "tut:fight")]]},
    ],
    "fight": [
        {"text": "<b>❕Внимание!❕</b>\n⏹ Нажимайте <b>прямо на клетки</b> игрового поля, чтобы перемещаться по нему", "time": 4},
        {"text": "🚶‍♂️Передвижение происходит <b>🕘 пошагово, раз в 5 секунд</b>", "time": 4},
        {"text": "Когда враг будет рядом, нажмите <b>на него</b>, чтобы нанести <b>⚔️удар</b>", "time": 4},
        {"text": "Нажимайте <b>на себя 😼</b>, чтобы поставить <b>🛡блок</b> (у 🏹 Лучника щита нет)", "time": 4},
        {"text": "Постарайтесь добежать до <b>🚪Двери</b>, если хотите убежать!", "time": 4, "launch": True},
    ],
    "group_enter": [
        {"text": "Добро пожаловать в крепость 🏯<b>%title%</b>!\n\n🕸🕸🕸🕸🕸\n🕸😼🕸😼🕸\n🌳🌳🕸🌳🌳\n🕸🕸🕸🕸🕸\n🕸🕸🕸🕸🕸\n\n"
                 "Несколько деревьев в качестве забора - не лучшая защита...", "time": 3},
        {"text": "Перед тем, как сражаться в ⚔️клановых войнах, вам стоит перейти на <b>🀄️Новый уровень Крепости!</b>\n\n"
                 "Для этого - добудьте 🪙Серебро командой <b>/mine</b>", "time": 3},
        {"text": "⛏Добыв немного серебра - переходите в главное меню <b>/start</b> для постройки крепости или <b>🪓Нападения</b> на соседей!",
         "kb": [[("🏯 Перейти в Крепость", "clan:menu")]]},
    ],
}
TUT_TOKENS: Dict[int, int] = {}


async def play_tutorial(bot: Bot, chat_id: int, name: str, msg: Optional[Message] = None,
                        key: int = 0, title: str = ""):
    """Проигрывает сценарий: сообщение правится по таймеру; шаг с кнопками ждёт нажатия."""
    steps = TUTORIAL[name]
    token = TUT_TOKENS[key] = TUT_TOKENS.get(key, 0) + 1
    for i, st in enumerate(steps):
        if TUT_TOKENS.get(key) != token:
            return
        text, kb = st["text"].replace("%title%", title), _tkb(st.get("kb"))
        if msg is None:
            msg = await bot.send_message(chat_id, text, reply_markup=kb)
        else:
            try:
                await msg.edit_text(text, reply_markup=kb)
            except TelegramBadRequest:
                pass
        if i < len(steps) - 1:
            await asyncio.sleep(st.get("time", 2.0))
        elif st.get("launch"):
            await asyncio.sleep(st.get("time", 3.0))
            if TUT_TOKENS.get(key) == token:
                user = db.get_user(key)
                if user and not user_busy(key):
                    await start_quest(bot, user)


@router.callback_query(F.data.startswith("tut:"))
async def cb_tutorial(cb: CallbackQuery, bot: Bot):
    name = cb.data[4:]
    user = db.ensure_user(cb.from_user.id, cb.from_user.full_name, cb.from_user.username)
    await cb.answer()
    if name == "quick":
        TUT_TOKENS[user["user_id"]] = TUT_TOKENS.get(user["user_id"], 0) + 1
        if not user_busy(user["user_id"]):
            await start_quest(bot, user)
        return
    if name in ("more", "more1", "more2"):
        if (db.get_user(user["user_id"]) or {}).get("money", 0) >= 1:
            db.add_user_item(user["user_id"], "money", -1)
        else:
            name = "moneyover"
    if name in TUTORIAL:
        await play_tutorial(bot, cb.message.chat.id, name, msg=cb.message, key=user["user_id"])


@router.message(Command("tutorial"))
async def cmd_tutorial(message: Message, bot: Bot):
    if message.chat.type != "private":
        return await message.answer("Обучение показывается в личных сообщениях с ботом.")
    user = db.ensure_user(message.from_user.id, message.from_user.full_name, message.from_user.username)
    await play_tutorial(bot, message.chat.id, "enter", key=user["user_id"])


# ==============================================================================
# ТОЧКА ВХОДА
# ==============================================================================


def _validate_webapp_init_data(init_data: str) -> Optional[dict]:
    """Проверяет подпись Telegram Mini App initData перед доступом к игровому профилю."""
    if not init_data or not BOT_TOKEN:
        return None
    try:
        pairs = dict(parse_qsl(init_data, keep_blank_values=True))
        received_hash = pairs.pop("hash", "")
        if not received_hash:
            return None
        check_string = "\n".join(f"{key}={value}" for key, value in sorted(pairs.items()))
        secret_key = hmac.new(b"WebAppData", BOT_TOKEN.encode(), hashlib.sha256).digest()
        calculated = hmac.new(secret_key, check_string.encode(), hashlib.sha256).hexdigest()
        if not hmac.compare_digest(calculated, received_hash):
            return None
        auth_date = int(pairs.get("auth_date", "0"))
        if auth_date <= 0 or time.time() - auth_date > 86400:
            return None
        user_data = json.loads(pairs.get("user", "{}"))
        return user_data if isinstance(user_data, dict) and user_data.get("id") else None
    except (ValueError, TypeError, json.JSONDecodeError):
        return None


async def mini_app_index(request: web.Request) -> web.Response:
    return web.FileResponse(os.path.join(os.path.dirname(__file__), "webapp", "index.html"))


async def mini_app_me(request: web.Request) -> web.Response:
    init_data = request.headers.get("Authorization", "")
    if init_data.startswith("tma "):
        init_data = init_data[4:]
    telegram_user = _validate_webapp_init_data(init_data)
    if not telegram_user:
        return web.json_response({"ok": False, "error": "Откройте игру через Telegram"}, status=401)
    user = db.ensure_user(
        int(telegram_user["id"]),
        str(telegram_user.get("first_name", "Игрок")) + ((" " + str(telegram_user.get("last_name", ""))).strip() if telegram_user.get("last_name") else ""),
        telegram_user.get("username"),
    )
    clan = db.get_clan(user["clan_id"]) if user.get("clan_id") else None
    return web.json_response({
        "ok": True,
        "player": {
            "id": user["user_id"],
            "name": user["name"],
            "username": user.get("username"),
            "mask": user.get("mask", "😼"),
            "coins": user.get("coins", user.get("money", 0)),
            "castle_score": user.get("castle_score", 0),
            "hero_class": user.get("hero_class", "warrior"),
            "clan": clan.get("title") if clan else None,
            "clan_level": clan.get("level") if clan else None,
        },
        "bot_username": BOT_USERNAME,
    })


def _mini_player_payload(user: dict) -> dict:
    clan = db.get_clan(user["clan_id"]) if user.get("clan_id") else None
    return {"id": user["user_id"], "name": user["name"], "username": user.get("username"),
            "mask": user.get("mask", "😼"), "money": int(user.get("money", 0) or 0),
            "castle_score": int(user.get("castle_score", 0) or 0),
            "hero_class": user.get("hero_class", "warrior"),
            "clan": clan.get("title") if clan else None,
            "clan_level": clan.get("level") if clan else None,
            "clan_money": clan.get("money", 0) if clan else 0,
            "clan_scroll": clan.get("scroll", 0) if clan else 0,
            "castle": clan.get("castle", DEFAULT_CASTLE) if clan else None}


def _mini_recipes() -> list:
    return [{"name": c["name"], "title": ITEMS_BOOK[c["name"]]["title"],
             "emoji": ITEMS_BOOK[c["name"]]["emoji"], "amount": c["amount"],
             "ingredients": [{"name": k, "title": ITEMS_BOOK[k]["title"],
                              "emoji": ITEMS_BOOK[k]["emoji"], "qty": n}
                             for k, n in c["ingredients"]]} for c in CRAFT_BOOK]


async def mini_app_state(request: web.Request) -> web.Response:
    telegram_user = request["telegram_user"]
    uid = int(telegram_user["id"])
    user = db.get_user(uid) or db.ensure_user(
        uid, str(telegram_user.get("first_name", "Игрок")), telegram_user.get("username"))
    player = _mini_player_payload(user)
    inventory = db.get_inventory(uid)
    inv = [{"name": k, "title": ITEMS_BOOK.get(k, {}).get("title", k),
            "emoji": ITEMS_BOOK.get(k, {}).get("emoji", "📦"), "qty": n,
            "about": ITEM_ABOUT.get(k, "Предмет из инвентаря CatWars.")}
           for k, n in inventory.items()]
    store = [{"name": k, "title": ITEMS_BOOK[k]["title"], "emoji": ITEMS_BOOK[k]["emoji"],
              "price": price, "qty": inventory.get(k, 0)} for k, price in STORE_SHOWCASE]
    members = db.get_clan_members(user["clan_id"]) if user.get("clan_id") else []
    top = db.top_users("castle_score", 10, 0)
    return web.json_response({
        "ok": True, "player": player, "inventory": inv, "store": store,
        "recipes": _mini_recipes(),
        "leaderboard": [{"name": p["name"], "mask": p.get("mask", "😼"),
                         "score": p.get("castle_score", 0)} for p in top],
        "clan_members": [{"name": p["name"], "mask": p.get("mask", "😼"),
                          "score": p.get("castle_score", 0)} for p in members[:20]],
        "hero_classes": [{"id": k, **v} for k, v in HERO_CLASSES.items()],
        "features": {"profile": True, "inventory": True, "store": True,
                     "craft": True, "leaderboard": True, "castle": bool(player["clan"]),
                     "arena": True, "quest": True, "siege": True}
    })


async def mini_app_action(request: web.Request) -> web.Response:
    uid = int(request["telegram_user"]["id"])
    try:
        body = await request.json()
    except Exception:
        return web.json_response({"ok": False, "error": "Некорректный запрос"}, status=400)
    user = db.get_user(uid)
    if not user:
        return web.json_response({"ok": False, "error": "Профиль не найден"}, status=404)
    action = str(body.get("action", ""))
    if action == "buy":
        key = str(body.get("item", ""))
        price = dict(STORE_SHOWCASE).get(key)
        if price is None:
            return web.json_response({"ok": False, "error": "Такого товара нет"}, status=400)
        db.conn.execute("BEGIN IMMEDIATE")
        try:
            row = db.conn.execute("SELECT money FROM users WHERE user_id=?", (uid,)).fetchone()
            if not row or int(row["money"] or 0) < price:
                db.conn.rollback()
                return web.json_response({"ok": False, "error": "Недостаточно серебра"}, status=400)
            db.conn.execute("UPDATE users SET money=money-? WHERE user_id=?", (price, uid))
            db.conn.execute("INSERT INTO inventory(user_id,item,qty) VALUES(?,?,1) "
                            "ON CONFLICT(user_id,item) DO UPDATE SET qty=qty+1", (uid, key))
            db.conn.commit()
        except Exception:
            db.conn.rollback()
            raise
        return web.json_response({"ok": True, "message": f"Куплено: {ITEMS_BOOK[key]['emoji']} {ITEMS_BOOK[key]['title']}"})
    if action == "craft":
        key = str(body.get("item", ""))
        recipe = next((c for c in CRAFT_BOOK if c["name"] == key), None)
        if not recipe:
            return web.json_response({"ok": False, "error": "Рецепт не найден"}, status=400)
        db.conn.execute("BEGIN IMMEDIATE")
        try:
            inv = {x["item"]: x["qty"] for x in db.conn.execute(
                "SELECT item,qty FROM inventory WHERE user_id=?", (uid,)).fetchall()}
            if not all(inv.get(k, 0) >= n for k, n in recipe["ingredients"]):
                db.conn.rollback()
                return web.json_response({"ok": False, "error": "Не хватает материалов"}, status=400)
            for k, n in recipe["ingredients"]:
                db.conn.execute("UPDATE inventory SET qty=qty-? WHERE user_id=? AND item=?", (n, uid, k))
            db.conn.execute("INSERT INTO inventory(user_id,item,qty) VALUES(?,?,?) "
                            "ON CONFLICT(user_id,item) DO UPDATE SET qty=qty+excluded.qty",
                            (uid, key, recipe["amount"]))
            db.conn.commit()
        except Exception:
            db.conn.rollback()
            raise
        return web.json_response({"ok": True, "message": f"Создано: {ITEMS_BOOK[key]['emoji']} {ITEMS_BOOK[key]['title']}"})
    if action == "class":
        key = str(body.get("hero_class", ""))
        if key not in HERO_CLASSES:
            return web.json_response({"ok": False, "error": "Неизвестный класс"}, status=400)
        db.update_user(uid, hero_class=key)
        return web.json_response({"ok": True, "message": f"Выбран класс: {HERO_CLASSES[key]['title']}"})
    return web.json_response({"ok": False, "error": "Неизвестное действие"}, status=400)


# --- Игровой API Mini App: использует тот же BattleGame, что и Telegram-бот ---
MINI_BOT: Optional[Bot] = None


def _mini_find_game(uid: int):
    key = str(uid)
    for game in GAMES.values():
        fighter = game.fighters.get(key)
        if fighter and not game.finished:
            return game, fighter
    return None, None


def _mini_game_payload(uid: int) -> dict:
    game, fighter = _mini_find_game(uid)
    if not game or not fighter:
        arena = GAMES.get(ARENA_ID)
        if arena and not arena.finished:
            return {
                "active": False, "arena_players": len(arena.humans()),
                "arena_mobs": sum(1 for f in arena.fighters.values() if f.is_mob and not f.dead),
                "available": ["arena", "quest"]
            }
        return {"active": False, "arena_players": 0, "arena_mobs": 0,
                "available": ["arena", "quest"]}
    rows = []
    for y in range(game.height):
        row = []
        for x in range(game.width):
            fighter_at = game.get_fighter_at(x, y)
            material = game.materials[y][x]
            if fighter_at:
                row.append({"kind": "fighter", "icon": fighter_at.icon,
                            "name": fighter_at.name, "mob": fighter_at.is_mob,
                            "mob_type": fighter_at.mob_type})
            elif material:
                row.append({"kind": "terrain", "icon": material.icon})
            else:
                row.append({"kind": "terrain", "icon": game._empty_glyph(x, y)})
        rows.append(row)
    mobs = [{"name": f.name, "x": f.x, "y": f.y, "hp": f.hp,
             "max_hp": f.initial_hp, "type": f.mob_type}
            for f in game.fighters.values() if f.is_mob and not f.dead]
    return {
        "active": True, "game_id": game.game_id, "mode": game.mode,
        "title": game.title, "phase": game.phase, "grid": rows,
        "width": game.width, "height": game.height,
        "player": {"x": fighter.x, "y": fighter.y, "hp": fighter.hp,
                   "max_hp": fighter.initial_hp, "dead": fighter.dead,
                   "name": fighter.name, "class": fighter.hero_class,
                   "can_block": fighter.can_block, "kills": fighter.kills},
        "mobs": mobs, "logs": game.logs[-6:],
        "arena_players": len(game.humans()) if game.mode == "arena" else 0
    }



async def mini_app_sieges(request: web.Request) -> web.Response:
    uid = int(request["telegram_user"]["id"])
    user = db.get_user(uid) or {}
    clan_id = user.get("clan_id")
    targets = []
    if clan_id:
        for clan in db.top_clans(limit=20):
            if clan["clan_id"] == clan_id:
                continue
            targets.append({
                "id": clan["clan_id"], "title": clan["title"],
                "level": clan["level"], "score": clan["castle_score"],
                "money": clan["money"], "war_open": war_open(clan)
            })
    active = []
    dungeon = None
    if clan_id:
        for game in GAMES.values():
            if game.is_war and not game.finished and clan_id in (game.attacker_clan, game.defender_clan):
                active.append({
                    "id": game.game_id, "title": game.title, "phase": game.phase,
                    "side": "attacker" if game.attacker_clan == clan_id else "defender",
                    "fighters": len(game.humans(clan_id))
                })
            if isinstance(game, DungeonGame) and not game.finished and game.dungeon_clan == clan_id:
                dungeon = {"id": game.game_id, "title": game.title, "phase": game.phase,
                           "fighters": len(game.humans()), "minimum": DUNGEON_MIN_PLAYERS}
    return web.json_response({"ok": True, "clan": db.get_clan(clan_id) if clan_id else None,
                              "targets": targets, "active": active, "dungeon": dungeon})




async def mini_app_game(request: web.Request) -> web.Response:
    uid = int(request["telegram_user"]["id"])
    return web.json_response({"ok": True, "game": _mini_game_payload(uid)})


async def mini_app_game_action(request: web.Request) -> web.Response:
    uid = int(request["telegram_user"]["id"])
    if MINI_BOT is None:
        return web.json_response({"ok": False, "error": "Игровой сервер ещё запускается"}, status=503)
    try:
        body = await request.json()
    except Exception:
        return web.json_response({"ok": False, "error": "Некорректный запрос"}, status=400)
    action = str(body.get("action", ""))
    user = db.get_user(uid)
    if not user:
        return web.json_response({"ok": False, "error": "Профиль не найден"}, status=404)
    if action in ("arena_join", "quest_start"):
        game, fighter = _mini_find_game(uid)
        if fighter:
            return web.json_response({"ok": False, "error": "Сначала заверши текущий бой или выйди из него."}, status=409)
        if action == "arena_join":
            message = await join_arena(MINI_BOT, user)
        else:
            await start_quest(MINI_BOT, user)
            message = "📜 Квест начался!"
        return web.json_response({"ok": True, "message": message,
                                  "game": _mini_game_payload(uid)})
    if action in ("dungeon_start", "dungeon_join"):
        clan_id = user.get("clan_id")
        clan = db.get_clan(clan_id) if clan_id else None
        if not clan:
            return web.json_response({"ok": False, "error": "Для подземелья нужен клан."}, status=403)
        dungeon = next((g for g in GAMES.values()
                        if isinstance(g, DungeonGame) and not g.finished and g.dungeon_clan == clan_id), None)
        if action == "dungeon_start" and dungeon is None:
            gid = f"d{next(DUNGEON_IDS)}"
            dungeon = DungeonGame(gid, clan_id, clan["title"], MINI_BOT)
            GAMES[gid] = dungeon
            dungeon.enter_lobby()
        if dungeon is None:
            return web.json_response({"ok": False, "error": "Сбор в подземелье не найден."}, status=404)
        ok, err = await dungeon_join(MINI_BOT, user, dungeon.game_id)
        if not ok:
            return web.json_response({"ok": False, "error": err}, status=409)
        await dungeon.update_group_msgs()
        return web.json_response({"ok": True, "message": "Ты вступил в сбор подземелья!",
                                  "game": _mini_game_payload(uid)})
    if action == "siege_start":
        game, fighter = _mini_find_game(uid)
        if fighter:
            return web.json_response({"ok": False, "error": "Сначала заверши текущий бой или выйди из него."}, status=409)
        atk_id = user.get("clan_id")
        try:
            def_id = int(body.get("clan_id"))
        except (TypeError, ValueError):
            return web.json_response({"ok": False, "error": "Выбери крепость для осады."}, status=400)
        atk, dfn = db.get_clan(atk_id) if atk_id else None, db.get_clan(def_id)
        if not atk or not dfn or atk_id == def_id:
            return web.json_response({"ok": False, "error": "Для осады нужны два разных существующих клана."}, status=400)
        if not war_open(dfn):
            label = WAR_HOURS[(dfn.get("war_hours") or 0) % len(WAR_HOURS)][0]
            return web.json_response({"ok": False, "error": f"Крепость под защитой. Окно осады: {label} (МСК)."}, status=409)
        for active_game in GAMES.values():
            if active_game.is_war and not active_game.finished and {atk_id, def_id} & {active_game.attacker_clan, active_game.defender_clan}:
                return web.json_response({"ok": False, "error": "Один из кланов уже участвует в осаде."}, status=409)
        gid = f"s{next(SIEGE_IDS)}"
        game = BattleGame(game_id=gid, mode="attack", title="🪝 Осада",
                          castle_text=dfn["castle"], bot=MINI_BOT,
                          attacker_clan=atk_id, defender_clan=def_id)
        GAMES[gid] = game
        game.enter_lobby()
        await game.update_group_msgs()
        ok, err = await siege_join(MINI_BOT, user, gid, "a")
        if not ok:
            game.stop()
            GAMES.pop(gid, None)
            return web.json_response({"ok": False, "error": err}, status=409)
        return web.json_response({"ok": True, "message": "Осада объявлена! Ты вступил в бой.",
                                  "game": _mini_game_payload(uid)})
    if action == "siege_join":
        gid = str(body.get("game_id", ""))
        game = GAMES.get(gid)
        if not game or not game.is_war or game.finished:
            return web.json_response({"ok": False, "error": "Осада уже закончилась."}, status=404)
        clan_id = user.get("clan_id")
        side = "a" if clan_id == game.attacker_clan else "d" if clan_id == game.defender_clan else ""
        if not side:
            return web.json_response({"ok": False, "error": "Ты не состоишь в одном из этих кланов."}, status=403)
        ok, err = await siege_join(MINI_BOT, user, gid, side)
        if not ok:
            return web.json_response({"ok": False, "error": err}, status=409)
        return web.json_response({"ok": True, "message": "Ты вступил в осаду!",
                                  "game": _mini_game_payload(uid)})
    game, fighter = _mini_find_game(uid)
    if not game or not fighter:
        return web.json_response({"ok": False, "error": "Ты сейчас не участвуешь в бою."}, status=409)
    if action == "tap":
        try:
            x, y = int(body.get("x")), int(body.get("y"))
        except (TypeError, ValueError):
            return web.json_response({"ok": False, "error": "Некорректная клетка"}, status=400)
        if x < 0 or y < 0 or x >= game.width or y >= game.height:
            return web.json_response({"ok": False, "error": "Клетка вне карты"}, status=400)
        message = await game.handle_tap(fighter, x, y)
        return web.json_response({"ok": True, "message": message,
                                  "game": _mini_game_payload(uid)})
    if action == "leave":
        game.fighters.pop(str(uid), None)
        game.add_log(f"🏁 {fighter.short_name} покидает бой.")
        if game.mode == "quest":
            game.stop()
            GAMES.pop(game.game_id, None)
        elif game.mode in ("attack", "clash", "dungeon", "duel"):
            await game.on_player_left()
        return web.json_response({"ok": True, "message": "Ты покинул бой.",
                                  "game": _mini_game_payload(uid)})
    return web.json_response({"ok": False, "error": "Неизвестное действие"}, status=400)


@web.middleware
async def mini_app_auth_middleware(request: web.Request, handler):
    if request.path.startswith("/api/"):
        auth = request.headers.get("Authorization", "")
        init_data = auth[4:] if auth.startswith("tma ") else ""
        telegram_user = _validate_webapp_init_data(init_data)
        if not telegram_user:
            return web.json_response({"ok": False, "error": "Откройте игру через Telegram"}, status=401)
        request["telegram_user"] = telegram_user
    return await handler(request)


async def main():
    if not BOT_TOKEN:
        raise RuntimeError("Установите BOT_TOKEN в переменных окружения Render.")
    port = int(os.getenv("PORT", "10000"))
    app = web.Application(middlewares=[mini_app_auth_middleware])
    app.router.add_get("/", mini_app_index)
    app.router.add_get("/health", lambda request: web.Response(text="CatWars bot is running"))
    app.router.add_get("/api/me", mini_app_me)
    app.router.add_get("/api/state", mini_app_state)
    app.router.add_post("/api/action", mini_app_action)
    app.router.add_get("/api/game", mini_app_game)
    app.router.add_get("/api/sieges", mini_app_sieges)
    app.router.add_post("/api/game/action", mini_app_game_action)
    runner = web.AppRunner(app)
    await runner.setup()
    site = web.TCPSite(runner, "0.0.0.0", port)
    await site.start()
    logger.info("Mini App web server listening on port %s", port)
    bot = Bot(token=BOT_TOKEN, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
    global MINI_BOT
    MINI_BOT = bot
    dp = Dispatcher()
    global BOT_USERNAME
    BOT_USERNAME = (await bot.get_me()).username or ""
    dp.include_router(router)
    asyncio.create_task(tournament_scheduler(bot))
    logger.info("CatWars Bot + Mini App запущены!")
    await dp.start_polling(bot)


if __name__ == "__main__":
    asyncio.run(main())