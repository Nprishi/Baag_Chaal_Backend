const crypto = require("node:crypto");
const fs = require("node:fs");
const path = require("node:path");
const express = require("express");
const Database = require("better-sqlite3");
require("dotenv").config({ path: path.join(__dirname, ".env") });
const { createServer } = require("node:http");
const { Server } = require("socket.io");

const ROOT = path.resolve(__dirname, "..");
const FRONTEND_DIR = path.join(ROOT, "frontend");
const DATA_DIR = path.resolve(__dirname, process.env.DATA_DIR || "data");
const DATABASE_PATH =
  process.env.DATABASE_PATH
    ? path.resolve(__dirname, process.env.DATABASE_PATH)
    : path.join(DATA_DIR, "baagh-chal.sqlite");
const PORT = Number(process.env.PORT) || 3000;
const allowedFrontendOrigins = (
  process.env.FRONTEND_ORIGINS || process.env.PUBLIC_ORIGIN || ""
)
  .split(",")
  .map(origin => origin.trim())
  .filter(Boolean);
const localHosts = new Set(["localhost", "127.0.0.1", "::1", "[::1]"]);

function isAllowedOrigin(origin, requestHost) {
  if (allowedFrontendOrigins.length) {
    return allowedFrontendOrigins.includes(origin);
  }
  try {
    const originUrl = new URL(origin);
    if (originUrl.host === requestHost) return true;
    const requestUrl = new URL(`http://${requestHost}`);
    return (
      localHosts.has(originUrl.hostname) &&
      localHosts.has(requestUrl.hostname)
    );
  } catch {
    return false;
  }
}

const BOARD_SIZE = 5;
const TOTAL_GOATS = 20;
const GOATS_TO_WIN = 5;
const MIN_MATCH_COINS = 20;
const LIFELINE_COST = 100;
const GOAT_TURN = "GOAT_TURN";
const TIGER_TURN = "TIGER_TURN";
const EMPTY = 0;
const GOAT = 1;
const TIGER = 2;
const DIRECTIONS = [
  [-1, -1], [-1, 0], [-1, 1],
  [0, -1], [0, 1],
  [1, -1], [1, 0], [1, 1]
];

fs.mkdirSync(DATA_DIR, { recursive: true });
const database = new Database(DATABASE_PATH);
database.pragma("journal_mode = WAL");
database.exec(`
  CREATE TABLE IF NOT EXISTS players (
    id TEXT PRIMARY KEY,
    token_hash TEXT NOT NULL UNIQUE,
    nickname TEXT NOT NULL,
    coins INTEGER NOT NULL DEFAULT 100,
    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
  );
  CREATE TABLE IF NOT EXISTS completed_matches (
    id TEXT PRIMARY KEY,
    mode TEXT NOT NULL,
    result TEXT NOT NULL,
    history_json TEXT NOT NULL,
    created_at TEXT NOT NULL DEFAULT CURRENT_TIMESTAMP
  );
`);

const app = express();
app.disable("x-powered-by");
app.use((request, response, next) => {
  const origin = request.get("origin");
  const allowed = !origin || isAllowedOrigin(origin, request.get("host"));

  if (origin && allowed) {
    response.setHeader("Access-Control-Allow-Origin", origin);
    response.setHeader("Vary", "Origin");
  }
  if (request.method === "OPTIONS") {
    if (origin && !allowed) {
      response.sendStatus(403);
      return;
    }
    response.setHeader("Access-Control-Allow-Methods", "GET, POST, OPTIONS");
    response.setHeader("Access-Control-Allow-Headers", "Authorization, Content-Type");
    response.sendStatus(204);
    return;
  }
  next();
});
app.use(express.json({ limit: "10kb" }));
app.get("/", (_request, response) => {
  response.sendFile(path.join(FRONTEND_DIR, "index.html"));
});
app.get("/styles.css", (_request, response) => {
  response.sendFile(path.join(FRONTEND_DIR, "styles.css"));
});
app.use("/scripts", express.static(path.join(FRONTEND_DIR, "scripts")));
app.get("/config.js", (_request, response) => {
  response.sendFile(path.join(FRONTEND_DIR, "config.js"));
});

const httpServer = createServer(app);
const io = new Server(httpServer, {
  cors: {
    origin(origin, callback) {
      if (!origin) {
        callback(null, true);
        return;
      }
      let allowed = allowedFrontendOrigins.includes(origin);
      if (!allowedFrontendOrigins.length) {
        try {
          allowed = localHosts.has(new URL(origin).hostname);
        } catch {
          allowed = false;
        }
      }
      callback(null, allowed);
    }
  },
  allowRequest(request, callback) {
    const origin = request.headers.origin;
    if (!origin) {
      callback(null, true);
      return;
    }
    callback(null, isAllowedOrigin(origin, request.headers.host));
  }
});
const rooms = new Map();
const friendRooms = new Map();
const globalQueue = [];
const playerRooms = new Map();
const playerSockets = new Map();

const insertPlayer = database.prepare(
  "INSERT INTO players (id, token_hash, nickname, coins) VALUES (?, ?, ?, 100)"
);
const getPlayerByTokenHash = database.prepare(
  "SELECT id, nickname, coins FROM players WHERE token_hash = ?"
);
const getPlayerById = database.prepare(
  "SELECT id, nickname, coins FROM players WHERE id = ?"
);
const updateCoins = database.prepare(
  "UPDATE players SET coins = ? WHERE id = ?"
);
const insertCompletedMatch = database.prepare(
  "INSERT INTO completed_matches (id, mode, result, history_json) VALUES (?, ?, ?, ?)"
);

function hashToken(token) {
  return crypto.createHash("sha256").update(token).digest("hex");
}

function safePlayer(player) {
  return {
    id: player.id,
    nickname: player.nickname,
    coins: player.coins
  };
}

function normalizeRole(role) {
  return role === GOAT_TURN || role === TIGER_TURN ? role : null;
}

function createInitialGame() {
  const board = Array.from({ length: BOARD_SIZE }, () =>
    Array(BOARD_SIZE).fill(EMPTY)
  );
  const tigerIds = Array.from({ length: BOARD_SIZE }, () =>
    Array(BOARD_SIZE).fill("")
  );
  const goatIds = Array.from({ length: BOARD_SIZE }, () =>
    Array(BOARD_SIZE).fill("")
  );
  const initialTigers = [[0, 0, "A"], [0, 4, "B"], [4, 0, "C"], [4, 4, "D"]];
  for (const [row, col, id] of initialTigers) {
    board[row][col] = TIGER;
    tigerIds[row][col] = id;
  }
  return {
    board,
    tigerIds,
    goatIds,
    goatsPlaced: 0,
    goatsRemaining: TOTAL_GOATS,
    goatsCaptured: 0,
    selectedRow: -1,
    selectedCol: -1,
    turn: GOAT_TURN,
    isGameOver: false,
    winnerTitle: "",
    statusMessage: "Goat turn: Place a Goat!",
    undoSnapshot: null,
    undoUsed: false
  };
}

function cloneGame(game) {
  return {
    board: game.board.map(row => [...row]),
    tigerIds: game.tigerIds.map(row => [...row]),
    goatIds: game.goatIds.map(row => [...row]),
    goatsPlaced: game.goatsPlaced,
    goatsRemaining: game.goatsRemaining,
    goatsCaptured: game.goatsCaptured,
    selectedRow: -1,
    selectedCol: -1,
    turn: game.turn,
    isGameOver: game.isGameOver,
    winnerTitle: game.winnerTitle,
    statusMessage: game.statusMessage,
    undoSnapshot: null,
    undoUsed: false
  };
}

function isValidPosition(row, col) {
  return row >= 0 && row < BOARD_SIZE && col >= 0 && col < BOARD_SIZE;
}

function isConnected(row1, col1, row2, col2) {
  const rowDistance = Math.abs(row2 - row1);
  const colDistance = Math.abs(col2 - col1);
  if (rowDistance + colDistance === 1) return true;
  if (rowDistance !== 1 || colDistance !== 1) return false;
  return (
    (row1 === col1 && row2 === col2) ||
    (row1 + col1 === 4 && row2 + col2 === 4) ||
    (row1 + col1 === 2 && row2 + col2 === 2) ||
    (col1 - row1 === 2 && col2 - row2 === 2) ||
    (col1 - row1 === -2 && col2 - row2 === -2) ||
    (row1 + col1 === 6 && row2 + col2 === 6)
  );
}

function isEmpty(game, row, col) {
  return isValidPosition(row, col) && game.board[row][col] === EMPTY;
}

function isValidGoatMove(game, fromRow, fromCol, toRow, toCol) {
  return (
    isValidPosition(fromRow, fromCol) &&
    isValidPosition(toRow, toCol) &&
    game.board[fromRow][fromCol] === GOAT &&
    isEmpty(game, toRow, toCol) &&
    isConnected(fromRow, fromCol, toRow, toCol)
  );
}

function isValidTigerMove(game, fromRow, fromCol, toRow, toCol) {
  if (
    !isValidPosition(fromRow, fromCol) ||
    !isValidPosition(toRow, toCol) ||
    game.board[fromRow][fromCol] !== TIGER ||
    !isEmpty(game, toRow, toCol)
  ) {
    return false;
  }

  const rowDistance = toRow - fromRow;
  const colDistance = toCol - fromCol;
  const absRowDistance = Math.abs(rowDistance);
  const absColDistance = Math.abs(colDistance);
  if (
    absRowDistance <= 1 &&
    absColDistance <= 1 &&
    isConnected(fromRow, fromCol, toRow, toCol)
  ) {
    return true;
  }
  if (
    absRowDistance > 2 ||
    absColDistance > 2 ||
    (rowDistance !== 0 &&
      colDistance !== 0 &&
      absRowDistance !== absColDistance)
  ) {
    return false;
  }

  const middleRow = fromRow + Math.trunc(rowDistance / 2);
  const middleCol = fromCol + Math.trunc(colDistance / 2);
  return (
    game.board[middleRow][middleCol] === GOAT &&
    isConnected(fromRow, fromCol, middleRow, middleCol) &&
    isConnected(middleRow, middleCol, toRow, toCol)
  );
}

function generateMoves(game, side) {
  const moves = [];
  if (side === GOAT_TURN && game.goatsRemaining > 0) {
    for (let row = 0; row < BOARD_SIZE; row++) {
      for (let col = 0; col < BOARD_SIZE; col++) {
        if (isEmpty(game, row, col)) {
          moves.push({ fromRow: -1, fromCol: -1, toRow: row, toCol: col });
        }
      }
    }
    return moves;
  }

  const piece = side === GOAT_TURN ? GOAT : TIGER;
  const maxStep = side === GOAT_TURN ? 1 : 2;
  for (let row = 0; row < BOARD_SIZE; row++) {
    for (let col = 0; col < BOARD_SIZE; col++) {
      if (game.board[row][col] !== piece) continue;
      for (const [rowDirection, colDirection] of DIRECTIONS) {
        for (let step = 1; step <= maxStep; step++) {
          const toRow = row + rowDirection * step;
          const toCol = col + colDirection * step;
          const valid =
            side === GOAT_TURN
              ? isValidGoatMove(game, row, col, toRow, toCol)
              : isValidTigerMove(game, row, col, toRow, toCol);
          if (valid) {
            moves.push({
              fromRow: row,
              fromCol: col,
              toRow,
              toCol
            });
          }
        }
      }
    }
  }
  return moves;
}

function moveMatches(first, second) {
  return (
    first &&
    Number.isInteger(first.fromRow) &&
    Number.isInteger(first.fromCol) &&
    Number.isInteger(first.toRow) &&
    Number.isInteger(first.toCol) &&
    first.fromRow === second.fromRow &&
    first.fromCol === second.fromCol &&
    first.toRow === second.toRow &&
    first.toCol === second.toCol
  );
}

function applyMove(game, move) {
  if (move.fromRow === -1) {
    game.board[move.toRow][move.toCol] = GOAT;
    game.goatIds[move.toRow][move.toCol] = String(game.goatsPlaced + 1);
    game.goatsPlaced++;
    game.goatsRemaining--;
    game.turn = TIGER_TURN;
    return;
  }

  const piece = game.board[move.fromRow][move.fromCol];
  if (piece === TIGER) {
    const tigerId = game.tigerIds[move.fromRow][move.fromCol];
    const rowDistance = move.toRow - move.fromRow;
    const colDistance = move.toCol - move.fromCol;
    if (Math.abs(rowDistance) === 2 || Math.abs(colDistance) === 2) {
      const middleRow = move.fromRow + Math.trunc(rowDistance / 2);
      const middleCol = move.fromCol + Math.trunc(colDistance / 2);
      game.board[middleRow][middleCol] = EMPTY;
      game.goatIds[middleRow][middleCol] = "";
      game.goatsCaptured++;
    }
    game.board[move.toRow][move.toCol] = TIGER;
    game.board[move.fromRow][move.fromCol] = EMPTY;
    game.tigerIds[move.toRow][move.toCol] = tigerId;
    game.tigerIds[move.fromRow][move.fromCol] = "";
    game.turn = GOAT_TURN;
    return;
  }

  const goatId = game.goatIds[move.fromRow][move.fromCol];
  game.board[move.toRow][move.toCol] = GOAT;
  game.board[move.fromRow][move.fromCol] = EMPTY;
  game.goatIds[move.toRow][move.toCol] = goatId;
  game.goatIds[move.fromRow][move.fromCol] = "";
  game.turn = TIGER_TURN;
}

function getPositionKey(game) {
  return [
    game.board.map(row => row.join("")).join(""),
    game.turn,
    game.goatsRemaining,
    game.goatsCaptured
  ].join("|");
}

function evaluateWinner(game) {
  if (game.goatsCaptured >= GOATS_TO_WIN) {
    return { winnerRole: TIGER_TURN, reason: "5 Goats have been captured!" };
  }
  if (generateMoves(game, TIGER_TURN).length === 0) {
    return { winnerRole: GOAT_TURN, reason: "All Tigers are completely trapped!" };
  }
  if (generateMoves(game, game.turn).length === 0) {
    return game.turn === TIGER_TURN
      ? { winnerRole: GOAT_TURN, reason: "All Tigers are completely trapped!" }
      : { winnerRole: TIGER_TURN, reason: "Goats have no legal moves left!" };
  }
  return null;
}

function formatRole(role) {
  return role === GOAT_TURN ? "Goats" : "Tigers";
}

function emitToMatch(match, eventName, payload) {
  for (const player of match.players) {
    if (player.socketId) io.to(player.socketId).emit(eventName, payload);
  }
}

function walletFor(playerId) {
  const player = getPlayerById.get(playerId);
  return player ? safePlayer(player) : null;
}

function matchView(match, playerId) {
  const self = match.players.find(player => player.id === playerId);
  const lastMove = match.history[match.history.length - 1];
  return {
    matchId: match.id,
    code: match.code || null,
    mode: match.mode,
    playerRole: self.role,
    opponent: safePlayer(
      getPlayerById.get(match.players.find(player => player.id !== playerId).id)
    ),
    canUndo:
      !match.finished &&
      !match.usedUndo.has(playerId) &&
      lastMove !== undefined &&
      lastMove.actorId !== playerId &&
      match.game.turn === self.role,
    lifelines: {
      goatReviveUsed: match.usedGoatRevive.has(playerId),
      tigerTeleportUsed: match.usedTigerTeleport.has(playerId)
    },
    game: cloneGame(match.game),
    history: match.history.map(entry => entry.text),
    connected: match.players.every(player => Boolean(player.socketId))
  };
}

function emitMatchState(match, statusMessage = "") {
  for (const player of match.players) {
    if (!player.socketId) continue;
    io.to(player.socketId).emit("match:state", {
      ...matchView(match, player.id),
      statusMessage,
      wallet: walletFor(player.id),
      opponentWallet: walletFor(
        match.players.find(other => other.id !== player.id).id
      )
    });
  }
}

function rebuildPositionCounts(match) {
  match.positionCounts = Object.create(null);
  match.positionCounts[match.initialPosition] = 1;
  for (const entry of match.history) {
    match.positionCounts[entry.positionKey] =
      (match.positionCounts[entry.positionKey] || 0) + 1;
  }
}

function settleMatch(match, winnerRole, reason, draw = false) {
  if (match.finished) return;
  match.finished = true;
  match.game.isGameOver = true;
  match.game.winnerTitle = draw ? "DRAW!" : `${formatRole(winnerRole).toUpperCase()} WIN!`;
  match.game.statusMessage = reason;

  const winner = match.players.find(player => player.role === winnerRole);
  const loser = match.players.find(player => player.role !== winnerRole);
  if (!draw && winner && loser) {
    const settle = database.transaction(() => {
      const winnerWallet = walletFor(winner.id);
      const loserWallet = walletFor(loser.id);
      updateCoins.run(winnerWallet.coins + 49, winner.id);
      updateCoins.run(loserWallet.coins - 20, loser.id);
    });
    settle();
  }

  const result = draw
    ? "draw"
    : `${winnerRole === GOAT_TURN ? "goats" : "tigers"}-win`;
  insertCompletedMatch.run(
    match.id,
    match.mode,
    result,
    JSON.stringify(match.history.map(entry => entry.text))
  );

  for (const player of match.players) {
    if (!player.socketId) continue;
    io.to(player.socketId).emit("match:finished", {
      ...matchView(match, player.id),
      result,
      winnerRole: draw ? null : winnerRole,
      reason,
      rematchAllowed: !match.forfeited,
      wallet: walletFor(player.id),
      opponentWallet: walletFor(
        match.players.find(other => other.id !== player.id).id
      )
    });
  }
}

function applyAction(match, player, action, description) {
  const before = cloneGame(match.game);
  action(match.game);
  const positionKey = getPositionKey(match.game);
  match.history.push({
    actorId: player.id,
    role: player.role,
    before,
    positionKey,
    text: `${match.history.length + 1}. ${player.nickname} (${formatRole(player.role)}) ${description}.`
  });
  match.positionCounts[positionKey] =
    (match.positionCounts[positionKey] || 0) + 1;

  const result = evaluateWinner(match.game);
  if (result) {
    settleMatch(match, result.winnerRole, result.reason);
    return;
  }
  if (match.positionCounts[positionKey] >= 10) {
    settleMatch(match, null, "The same position occurred 10 times. The match is a draw.", true);
    return;
  }
  emitMatchState(match);
}

function makeMatch(players, mode, code = null) {
  if (players.some(player => getPlayerById.get(player.id).coins < MIN_MATCH_COINS)) {
    return null;
  }
  const id = crypto.randomUUID();
  const match = {
    id,
    code,
    mode,
    players: players.map(player => ({
      id: player.id,
      nickname: player.nickname,
      role: player.role,
      socketId: player.socketId
    })),
    game: createInitialGame(),
    history: [],
    positionCounts: Object.create(null),
    initialPosition: "",
    usedUndo: new Set(),
    usedGoatRevive: new Set(),
    usedTigerTeleport: new Set(),
    finished: false,
    rematchVotes: new Set()
  };
  match.initialPosition = getPositionKey(match.game);
  match.positionCounts[match.initialPosition] = 1;
  rooms.set(id, match);
  for (const player of players) playerRooms.set(player.id, id);

  for (const player of match.players) {
    io.to(player.socketId).emit("match:started", {
      ...matchView(match, player.id),
      wallet: walletFor(player.id),
      opponentWallet: walletFor(
        match.players.find(other => other.id !== player.id).id
      )
    });
  }
  return match;
}

function leaveQueue(playerId) {
  const index = globalQueue.findIndex(player => player.id === playerId);
  if (index >= 0) globalQueue.splice(index, 1);
}

function sendError(socket, message) {
  socket.emit("online:error", { message });
}

function getSocketPlayer(socket) {
  return socket.data.player;
}

function findRoomForPlayer(playerId) {
  const roomId = playerRooms.get(playerId);
  return roomId ? rooms.get(roomId) : null;
}

function completeFriendRoom(code, joiningPlayer) {
  const lobby = friendRooms.get(code);
  if (!lobby) return null;
  const host = { ...lobby.host, socketId: lobby.host.socketId };
  const joiner = { ...joiningPlayer };
  const hostRole = normalizeRole(lobby.hostRole);
  const joinerRole = normalizeRole(joiningPlayer.role);
  if (!hostRole || !joinerRole) return null;

  if (hostRole === joinerRole) {
    const hostGetsGoats = crypto.randomInt(0, 2) === 0;
    host.role = hostGetsGoats ? GOAT_TURN : TIGER_TURN;
    joiner.role = hostGetsGoats ? TIGER_TURN : GOAT_TURN;
  } else {
    host.role = hostRole;
    joiner.role = joinerRole;
  }

  const match = makeMatch([host, joiner], "friend", code);
  if (match) friendRooms.delete(code);
  return match;
}

app.get("/api/health", (_request, response) => {
  response.json({ status: "ok" });
});

app.post("/api/players", (request, response) => {
  const nickname =
    typeof request.body.nickname === "string"
      ? request.body.nickname.trim().replace(/\s+/g, " ")
      : "";
  if (nickname.length < 2 || nickname.length > 20) {
    response.status(400).json({ error: "Nickname must be 2–20 characters." });
    return;
  }

  const id = crypto.randomUUID();
  const token = crypto.randomBytes(32).toString("hex");
  insertPlayer.run(id, hashToken(token), nickname);
  response.status(201).json({
    player: { id, nickname, coins: 100 },
    token
  });
});

app.get("/api/me", (request, response) => {
  const authorization = request.get("authorization") || "";
  const token = authorization.startsWith("Bearer ")
    ? authorization.slice(7)
    : "";
  const player = token ? getPlayerByTokenHash.get(hashToken(token)) : null;
  if (!player) {
    response.status(401).json({ error: "Guest profile not found." });
    return;
  }
  response.json({ player: safePlayer(player) });
});

io.use((socket, next) => {
  const token = socket.handshake.auth && socket.handshake.auth.token;
  const player = typeof token === "string"
    ? getPlayerByTokenHash.get(hashToken(token))
    : null;
  if (!player) {
    next(new Error("Please create or reconnect to your guest profile."));
    return;
  }
  socket.data.player = safePlayer(player);
  next();
});

io.on("connection", socket => {
  const player = getSocketPlayer(socket);
  playerSockets.set(player.id, socket.id);

  const activeMatch = findRoomForPlayer(player.id);
  const friendLobby = Array.from(friendRooms.values()).find(
    lobby => lobby.host.id === player.id
  );
  if (activeMatch) {
    const member = activeMatch.players.find(item => item.id === player.id);
    member.socketId = socket.id;
    if (activeMatch.finished) {
      socket.emit("match:finished", {
        ...matchView(activeMatch, player.id),
        result: activeMatch.game.winnerTitle === "DRAW!"
          ? "draw"
          : activeMatch.game.winnerTitle.startsWith("GOATS")
            ? "goats-win"
            : "tigers-win",
        winnerRole: activeMatch.game.winnerTitle.startsWith("GOATS")
          ? GOAT_TURN
          : activeMatch.game.winnerTitle.startsWith("TIGERS")
            ? TIGER_TURN
            : null,
        reason: activeMatch.game.statusMessage,
        wallets: Object.fromEntries(
          activeMatch.players.map(item => [item.id, walletFor(item.id)])
        )
      });
    } else {
      socket.emit("match:started", {
        ...matchView(activeMatch, player.id),
        wallet: walletFor(player.id),
        opponentWallet: walletFor(
          activeMatch.players.find(item => item.id !== player.id).id
        )
      });
      emitMatchState(activeMatch, `${player.nickname} reconnected.`);
    }
  } else if (friendLobby) {
    friendLobby.host.socketId = socket.id;
    playerRooms.set(player.id, `friend:${friendLobby.code}`);
    socket.emit("friend:waiting", { code: friendLobby.code, host: true });
  }

  socket.on("global:search", () => {
    if (playerRooms.has(player.id)) {
      sendError(socket, "Leave your current room before searching again.");
      return;
    }
    const currentPlayer = getPlayerById.get(player.id);
    if (currentPlayer.coins < MIN_MATCH_COINS) {
      sendError(socket, "You need at least 20 coins to join a match.");
      return;
    }
    if (globalQueue.some(item => item.id === player.id)) return;
    leaveQueue(player.id);
    globalQueue.push({
      ...safePlayer(currentPlayer),
      socketId: socket.id
    });
    socket.emit("global:queued", { message: "Searching for a global opponent..." });

    while (globalQueue.length >= 2) {
      const first = globalQueue.shift();
      const second = globalQueue.shift();
      if (
        !playerSockets.has(first.id) ||
        !playerSockets.has(second.id) ||
        first.id === second.id
      ) {
        continue;
      }
      const firstGetsGoats = crypto.randomInt(0, 2) === 0;
      first.role = firstGetsGoats ? GOAT_TURN : TIGER_TURN;
      second.role = firstGetsGoats ? TIGER_TURN : GOAT_TURN;
      first.socketId = playerSockets.get(first.id);
      second.socketId = playerSockets.get(second.id);
      if (!makeMatch([first, second], "global")) {
        const firstSocket = io.sockets.sockets.get(first.socketId);
        const secondSocket = io.sockets.sockets.get(second.socketId);
        if (firstSocket) sendError(firstSocket, "Both players need 20 coins to start.");
        if (secondSocket) sendError(secondSocket, "Both players need 20 coins to start.");
      }
    }
  });

  socket.on("global:cancel", () => {
    leaveQueue(player.id);
    socket.emit("global:cancelled");
  });

  socket.on("friend:host", payload => {
    if (playerRooms.has(player.id)) {
      sendError(socket, "Leave your current room before hosting.");
      return;
    }
    const role = normalizeRole(payload && payload.role);
    if (!role) {
      sendError(socket, "Choose Goats or Tigers before hosting.");
      return;
    }
    if (getPlayerById.get(player.id).coins < MIN_MATCH_COINS) {
      sendError(socket, "You need at least 20 coins to host a match.");
      return;
    }

    let code;
    do {
      code = String(crypto.randomInt(100000, 1000000));
    } while (friendRooms.has(code));
    const lobby = {
      code,
      hostRole: role,
      host: { ...safePlayer(getPlayerById.get(player.id)), socketId: socket.id },
      createdAt: Date.now()
    };
    friendRooms.set(code, lobby);
    playerRooms.set(player.id, `friend:${code}`);
    socket.emit("friend:waiting", { code, host: true });
  });

  socket.on("friend:join", payload => {
    const code = typeof (payload && payload.code) === "string"
      ? payload.code.trim()
      : "";
    const role = normalizeRole(payload && payload.role);
    if (!/^\d{6}$/.test(code) || !role) {
      sendError(socket, "Enter a six-digit room code and choose a role.");
      return;
    }
    if (playerRooms.has(player.id)) {
      sendError(socket, "Leave your current room before joining.");
      return;
    }
    const lobby = friendRooms.get(code);
    if (!lobby || Date.now() - lobby.createdAt > 10 * 60 * 1000) {
      friendRooms.delete(code);
      sendError(socket, "That room code is invalid or expired.");
      return;
    }
    if (lobby.host.id === player.id) {
      sendError(socket, "You cannot join your own room.");
      return;
    }
    if (getPlayerById.get(player.id).coins < MIN_MATCH_COINS) {
      sendError(socket, "You need at least 20 coins to join a match.");
      return;
    }
    const joiner = {
      ...safePlayer(getPlayerById.get(player.id)),
      socketId: socket.id,
      role
    };
    const match = completeFriendRoom(code, joiner);
    if (!match) {
      sendError(socket, "The host or opponent needs at least 20 coins.");
      return;
    }
  });

  socket.on("match:move", move => {
    const match = findRoomForPlayer(player.id);
    if (!match || match.finished) {
      sendError(socket, "There is no active match.");
      return;
    }
    const member = match.players.find(item => item.id === player.id);
    if (match.game.turn !== member.role) {
      sendError(socket, "It is not your turn.");
      return;
    }
    if (
      !move ||
      !isValidPosition(move.toRow, move.toCol) ||
      !Number.isInteger(move.fromRow) ||
      !Number.isInteger(move.fromCol)
    ) {
      sendError(socket, "That move is not valid.");
      return;
    }
    const legalMove = generateMoves(match.game, member.role).find(candidate =>
      moveMatches(move, candidate)
    );
    if (!legalMove) {
      sendError(socket, "That move is not legal.");
      return;
    }

    const capturesBefore = match.game.goatsCaptured;
    const description = legalMove.fromRow === -1
      ? `placed a Goat at #${legalMove.toRow * BOARD_SIZE + legalMove.toCol + 1}`
      : `moved from #${legalMove.fromRow * BOARD_SIZE + legalMove.fromCol + 1} to #${legalMove.toRow * BOARD_SIZE + legalMove.toCol + 1}`;
    applyAction(
      match,
      member,
      game => {
        applyMove(game, legalMove);
        game.statusMessage =
          game.goatsCaptured > capturesBefore
            ? `${member.nickname} captured a Goat.`
            : `${formatRole(member.role)} turn.`;
      },
      description
    );
  });

  socket.on("match:undo", () => {
    const match = findRoomForPlayer(player.id);
    if (!match || match.finished || match.history.length === 0) {
      sendError(socket, "There is no move to rewind.");
      return;
    }
    const member = match.players.find(item => item.id === player.id);
    const lastMove = match.history[match.history.length - 1];
    if (match.game.turn !== member.role || lastMove.actorId === player.id) {
      sendError(socket, "Undo is available just after the opponent's move.");
      return;
    }
    if (match.usedUndo.has(player.id)) {
      sendError(socket, "Your one undo for this match has already been used.");
      return;
    }
    match.game = cloneGame(lastMove.before);
    match.history.pop();
    match.usedUndo.add(player.id);
    rebuildPositionCounts(match);
    emitMatchState(match, `${member.nickname} rewound the last move.`);
  });

  socket.on("match:lifeline", payload => {
    const match = findRoomForPlayer(player.id);
    if (!match || match.finished) {
      sendError(socket, "There is no active match.");
      return;
    }
    const member = match.players.find(item => item.id === player.id);
    const wallet = getPlayerById.get(player.id);
    if (match.game.turn !== member.role) {
      sendError(socket, "Use a lifeline only during your turn.");
      return;
    }
    if (wallet.coins < LIFELINE_COST + MIN_MATCH_COINS) {
      sendError(socket, "Keep at least 20 coins for match settlement before using a lifeline.");
      return;
    }
    const kind = payload && payload.kind;
    const row = payload && payload.row;
    const col = payload && payload.col;
    if (!isValidPosition(row, col) || !isEmpty(match.game, row, col)) {
      sendError(socket, "Choose an empty board position for the lifeline.");
      return;
    }
    if (kind === "goat-revive") {
      if (
        member.role !== GOAT_TURN ||
        match.usedGoatRevive.has(player.id) ||
        match.game.goatsCaptured === 0
      ) {
        sendError(socket, "Goat revive is available once, after a Goat has been captured.");
        return;
      }
      updateCoins.run(wallet.coins - LIFELINE_COST, player.id);
      match.usedGoatRevive.add(player.id);
      applyAction(
        match,
        member,
        game => {
          game.board[row][col] = GOAT;
          game.goatIds[row][col] = "R";
          game.goatsCaptured--;
          game.turn = TIGER_TURN;
          game.statusMessage = `${member.nickname} revived a Goat at #${row * BOARD_SIZE + col + 1}.`;
        },
        `used the Goat-revive lifeline at #${row * BOARD_SIZE + col + 1}`
      );
      return;
    }
    if (kind === "tiger-teleport") {
      const fromRow = payload && payload.fromRow;
      const fromCol = payload && payload.fromCol;
      if (
        member.role !== TIGER_TURN ||
        match.usedTigerTeleport.has(player.id) ||
        !isValidPosition(fromRow, fromCol) ||
        match.game.board[fromRow][fromCol] !== TIGER
      ) {
        sendError(socket, "Tiger teleport is available once per match; choose one of your Tigers.");
        return;
      }
      updateCoins.run(wallet.coins - LIFELINE_COST, player.id);
      match.usedTigerTeleport.add(player.id);
      const tigerId = match.game.tigerIds[fromRow][fromCol];
      applyAction(
        match,
        member,
        game => {
          game.board[fromRow][fromCol] = EMPTY;
          game.tigerIds[fromRow][fromCol] = "";
          game.board[row][col] = TIGER;
          game.tigerIds[row][col] = tigerId;
          game.turn = GOAT_TURN;
          game.statusMessage = `${member.nickname} teleported a Tiger to #${row * BOARD_SIZE + col + 1}.`;
        },
        `used the Tiger-teleport lifeline from #${fromRow * BOARD_SIZE + fromCol + 1} to #${row * BOARD_SIZE + col + 1}`
      );
      return;
    }
    sendError(socket, "Unknown lifeline.");
  });

  socket.on("match:rematch", () => {
    const match = findRoomForPlayer(player.id);
    if (!match || !match.finished) {
      sendError(socket, "Play again is available after the match ends.");
      return;
    }
    match.rematchVotes.add(player.id);
    emitToMatch(match, "match:rematch-vote", {
      votes: match.rematchVotes.size,
      required: match.players.length
    });
    if (match.rematchVotes.size !== match.players.length) return;
    if (match.players.some(member => getPlayerById.get(member.id).coins < MIN_MATCH_COINS)) {
      emitToMatch(match, "match:rematch-denied", {
        message: "Both players need at least 20 coins for another match."
      });
      return;
    }

    const nextPlayers = match.players.map(member => ({
      ...member,
      role: member.role === GOAT_TURN ? TIGER_TURN : GOAT_TURN
    }));
    rooms.delete(match.id);
    for (const member of match.players) playerRooms.delete(member.id);
    makeMatch(nextPlayers, match.mode, match.code);
  });

  socket.on("match:leave", acknowledge => {
    const reply = typeof acknowledge === "function" ? acknowledge : () => {};
    leaveQueue(player.id);
    const roomId = playerRooms.get(player.id);
    if (roomId && roomId.startsWith("friend:")) {
      const code = roomId.slice("friend:".length);
      friendRooms.delete(code);
      playerRooms.delete(player.id);
      socket.emit("room:left");
      reply();
      return;
    }
    const match = findRoomForPlayer(player.id);
    const wasFinished = Boolean(match && match.finished);
    if (match && !match.finished) {
      const leavingPlayer = match.players.find(item => item.id === player.id);
      const winnerRole =
        leavingPlayer.role === GOAT_TURN ? TIGER_TURN : GOAT_TURN;
      match.forfeited = true;
      settleMatch(match, winnerRole, `${leavingPlayer.nickname} left the match.`);
    }
    if (match) {
      for (const other of match.players) {
        if (other.id !== player.id && other.socketId) {
          io.to(other.socketId).emit("match:opponent-left", {
            forfeited: !wasFinished
          });
        }
      }
      rooms.delete(match.id);
      for (const member of match.players) playerRooms.delete(member.id);
    }
    socket.emit("room:left");
    reply();
  });

  socket.on("disconnect", () => {
    if (playerSockets.get(player.id) === socket.id) {
      playerSockets.delete(player.id);
    }
    leaveQueue(player.id);
    const match = findRoomForPlayer(player.id);
    if (match && !match.finished) {
      const member = match.players.find(item => item.id === player.id);
      member.socketId = null;
      emitMatchState(match, `${member.nickname} disconnected. Waiting for reconnect.`);
    } else if (match && match.finished) {
      const member = match.players.find(item => item.id === player.id);
      if (member) member.socketId = null;
    }
  });
});

setInterval(() => {
  const now = Date.now();
  for (const [code, lobby] of friendRooms) {
    if (now - lobby.createdAt > 10 * 60 * 1000) {
      friendRooms.delete(code);
      playerRooms.delete(lobby.host.id);
      const socket = lobby.host.socketId &&
        io.sockets.sockets.get(lobby.host.socketId);
      if (socket) socket.emit("online:error", { message: "Your friend room expired." });
    }
  }
}, 60 * 1000).unref();

httpServer.listen(PORT, () => {
  console.log(`Baagh Chal online server listening on port ${PORT}`);
});
