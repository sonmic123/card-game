const express = require('express')
const http = require('http')
const { Server } = require('socket.io')
const crypto = require('crypto')

const app = express()
const server = http.createServer(app)
const io = new Server(server, {
  cors: { origin: '*', methods: ['GET', 'POST'] },
  transports: ['polling', 'websocket']
})

app.use(express.static('public'))

const rooms = new Map()

// 点数大小：4最小，大王最大；A < 2 < 3
const RANK_ORDER = {
  '4': 4, '5': 5, '6': 6, '7': 7, '8': 8, '9': 9, '10': 10,
  'J': 11, 'Q': 12, 'K': 13, 'A': 14,
  '2': 15, '3': 16,
  '小王': 17, '大王': 18
}

function uid() {
  return crypto.randomBytes(12).toString('hex')
}

function newStats() {
  return {
    gamesPlayed: 0,
    gamesWon: 0,
    firstOut: 0,
    scoreEarned: 0,
    hongCount: 0,
    bombCount: 0,
    jiefengCount: 0,
    capturedCount: 0
  }
}

function makePlayer(token, name, socketId) {
  return {
    id: token,
    name,
    socketId,
    online: true,
    stats: newStats()
  }
}

function shuffle(arr) {
  const a = [...arr]
  for (let i = a.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1))
    ;[a[i], a[j]] = [a[j], a[i]]
  }
  return a
}

// N 副牌，每副 54 张含大小王
function buildDeck(playerCount) {
  const suits = ['♠', '♥', '♣', '♦']
  const ranks = ['3', '4', '5', '6', '7', '8', '9', '10', 'J', 'Q', 'K', 'A', '2']
  const deck = []
  for (let d = 0; d < playerCount; d++) {
    for (const suit of suits) {
      for (const rank of ranks) {
        deck.push({ id: `${rank}${suit}#${d}`, rank, suit, deck: d })
      }
    }
    deck.push({ id: `小王#${d}`, rank: '小王', suit: '', deck: d })
    deck.push({ id: `大王#${d}`, rank: '大王', suit: '', deck: d })
  }
  return deck
}

function sanitizeRoom(room) {
  const { hands, chatLog, players, ...rest } = room
  return {
    ...rest,
    players: players.map(({ socketId, ...p }) => p)
  }
}

function seatOf(room, playerId) {
  if (!room.seats) return -1
  return room.seats.findIndex(s => s.id === playerId)
}

function nextActiveSeat(room, fromSeat) {
  const n = room.seats.length
  let s = fromSeat
  for (let i = 0; i < n; i++) {
    s = (s + 1) % n
    if (!room.finished.includes(room.seats[s].id)) return s
  }
  return fromSeat
}

function nextTeammateSeat(room, fromSeat, team) {
  const n = room.seats.length
  let s = fromSeat
  for (let i = 0; i < n; i++) {
    s = (s + 1) % n
    const seat = room.seats[s]
    if (!room.finished.includes(seat.id) && seat.team === team) return s
  }
  return -1
}

function teamAllFinished(room, teamIds) {
  return teamIds.every(id => room.finished.includes(id))
}

// 牌型识别
// 炸弹：同花色同点数 >= 3
// 轰：同点数 >= 6
// 王轰：同种王 >= 3
// 顺子：>= 6，仅 4~A 连续，且每个点数张数一致
function analyzePlay(cards) {
  if (!cards || cards.length === 0) return null
  const len = cards.length

  const rankMap = {}
  const suitRankMap = {}

  for (const c of cards) {
    rankMap[c.rank] = (rankMap[c.rank] || 0) + 1
    const key = `${c.rank}|${c.suit}`
    suitRankMap[key] = (suitRankMap[key] || 0) + 1
  }

  const uniqueRanks = Object.keys(rankMap)

  // 1. 王轰
  for (const jr of ['小王', '大王']) {
    if (rankMap[jr] && rankMap[jr] === len && len >= 3) {
      return {
        type: 'JOKER_BOMB',
        rankKey: jr,
        rankVal: RANK_ORDER[jr],
        length: len
      }
    }
  }

  // 2. 炸弹（同花色同点数 >= 3）
  for (const key of Object.keys(suitRankMap)) {
    if (suitRankMap[key] === len && len >= 3) {
      const [rank, suit] = key.split('|')
      return {
        type: 'BOMB',
        rankKey: rank,
        suit,
        rankVal: RANK_ORDER[rank],
        length: len
      }
    }
  }

  // 3. 同点数普通牌 / 轰
  if (uniqueRanks.length === 1) {
    const rank = uniqueRanks[0]
    const rankVal = RANK_ORDER[rank]

    if (len === 1) return { type: 'SINGLE', rankKey: rank, rankVal, length: len }
    if (len === 2) return { type: 'PAIR', rankKey: rank, rankVal, length: len }
    if (len === 3) return { type: 'TRIPLE', rankKey: rank, rankVal, length: len }
    if (len === 4) return { type: 'QUAD', rankKey: rank, rankVal, length: len }
    if (len === 5) return { type: 'FIVE', rankKey: rank, rankVal, length: len }
    if (len >= 6) return { type: 'HONG', rankKey: rank, rankVal, length: len }
  }

  // 4. 顺子：>= 6，仅 4~A，每点数张数一致
  if (len >= 6 && uniqueRanks.length >= 2) {
    const forbidden = ['2', '3', '小王', '大王']
    if (uniqueRanks.some(r => forbidden.includes(r))) return null

    const counts = uniqueRanks.map(r => rankMap[r])
    const sameCount = counts.every(c => c === counts[0])
    if (!sameCount) return null

    const vals = uniqueRanks.map(r => RANK_ORDER[r]).sort((a, b) => a - b)
    let ok = true
    for (let i = 1; i < vals.length; i++) {
      if (vals[i] !== vals[i - 1] + 1) {
        ok = false
        break
      }
    }

    if (ok) {
      const maxRank = uniqueRanks.reduce((a, b) =>
        RANK_ORDER[a] > RANK_ORDER[b] ? a : b
      )
      return {
        type: 'STRAIGHT',
        rankKey: maxRank,
        rankVal: RANK_ORDER[maxRank],
        length: len
      }
    }
  }

  return null
}

// 压制关系：王轰 > 炸弹 > 轰 > 普通牌型
function canBeat(play, lastPlay) {
  if (!lastPlay) return true

  // 王轰
  if (play.type === 'JOKER_BOMB') {
    if (lastPlay.type !== 'JOKER_BOMB') {
      if (lastPlay.type === 'BOMB') {
        return play.length > lastPlay.length ||
          (play.length === lastPlay.length && play.rankVal > lastPlay.rankVal)
      }
      return true
    }
    if (play.length !== lastPlay.length) return play.length > lastPlay.length
    return play.rankVal > lastPlay.rankVal
  }

  // 炸弹（同花色同点数 >= 3）：压任意轰和普通牌
  if (play.type === 'BOMB') {
    if (lastPlay.type === 'JOKER_BOMB') return false
    if (lastPlay.type !== 'BOMB') return true
    if (play.length !== lastPlay.length) return play.length > lastPlay.length
    return play.rankVal > lastPlay.rankVal
  }

  // 轰（同点数 >= 6）：压普通牌
  if (play.type === 'HONG') {
    if (lastPlay.type === 'BOMB' || lastPlay.type === 'JOKER_BOMB') return false
    if (lastPlay.type !== 'HONG') return true
    if (play.length !== lastPlay.length) return play.length > lastPlay.length
    return play.rankVal > lastPlay.rankVal
  }

  // 普通牌不能压特殊牌
  if (['HONG', 'BOMB', 'JOKER_BOMB'].includes(lastPlay.type)) return false

  if (play.type !== lastPlay.type) return false

  // 顺子：先比总张数，再比最大点数
  if (play.type === 'STRAIGHT') {
    if (play.length !== lastPlay.length) return play.length > lastPlay.length
    return play.rankVal > lastPlay.rankVal
  }

  return play.rankVal > lastPlay.rankVal
}

function sendHandTo(room, player) {
  if (!player || !player.socketId) return
  const sock = io.sockets.sockets.get(player.socketId)
  if (sock) sock.emit('yourHand', { hand: room.hands[player.id] || [] })
}

function dealRoom(roomId, room) {
  const n = room.players.length
  const deck = shuffle(buildDeck(n))
  const perPlayer = deck.length / n
  const isFirstRound = room.round === 1 || !room.lastFirstOutId

  if (isFirstRound) {
    const markerIndex = Math.floor(Math.random() * deck.length)
    room.markerCard = deck[markerIndex]
    io.to(roomId).emit('markerPreview', {
      markerCard: room.markerCard,
      totalCards: deck.length,
      perPlayer
    })
  } else {
    room.markerCard = null
  }

  const hands = {}
  room.players.forEach((p, i) => {
    hands[p.id] = deck.slice(i * perPlayer, (i + 1) * perPlayer)
  })

  // 统计亮王
  const jokerReveal = {}
  for (const p of room.players) {
    const h = hands[p.id] || []
    const big = h.filter(c => c.rank === '大王').length
    const small = h.filter(c => c.rank === '小王').length
    jokerReveal[p.id] = { big, small }
  }
  room.jokerReveal = jokerReveal

  let markerHolderId = null
  if (room.markerCard) {
    for (const p of room.players) {
      if (hands[p.id].some(c => c.id === room.markerCard.id)) {
        markerHolderId = p.id
        break
      }
    }
  }

  room.hands = hands
  room.firstPlayerId = isFirstRound ? markerHolderId : room.lastFirstOutId
  room.finished = []
  room.firstOutId = null
  room.lastPlay = null
  room.passCount = 0
  room.freePassCount = 0
  room.freePlayPlayerId = room.firstPlayerId
  room.mustPlay = false
  room.phase = 'playing'
  room.currentTurnSeat = seatOf(room, room.firstPlayerId)

  io.to(roomId).emit('deal', {
    round: room.round,
    markerCard: room.markerCard,
    firstPlayerId: room.firstPlayerId,
    currentTurnSeat: room.currentTurnSeat,
    seats: room.seats,
    totalCards: deck.length,
    perPlayer,
    mustPlay: false,
    jokerReveal: room.jokerReveal
  })

  for (const p of room.players) sendHandTo(room, p)
}

function transferHostIfNeeded(room) {
  if (room.hostId) {
    const host = room.players.find(p => p.id === room.hostId)
    if (host && host.online) return
  }
  const next = room.players.find(p => p.online)
  if (next) room.hostId = next.id
}

io.on('connection', socket => {
  socket.on('createRoom', ({ name, capacity }, cb) => {
    if (![4, 6, 8].includes(capacity)) {
      return cb({ ok: false, msg: '容量只能是4/6/8' })
    }

    const roomId = Math.random().toString(36).slice(2, 7).toUpperCase()
    const token = uid()

    socket.data.playerId = token
    socket.join(roomId)
    socket.join(token)

    rooms.set(roomId, {
      id: roomId,
      capacity,
      players: [makePlayer(token, name || '玩家', socket.id)],
      hostId: token,
      status: 'waiting',
      phase: 'lobby',
      seats: null,
      teamA: [],
      teamB: [],
      round: 1,
      lastFirstOutId: null,
      firstPlayerId: null,
      markerCard: null,
      hands: {},
      finished: [],
      firstOutId: null,
      lastPlay: null,
      passCount: 0,
      freePassCount: 0,
      freePlayPlayerId: null,
      mustPlay: false,
      currentTurnSeat: 0,
      scores: { A: 0, B: 0 },
      jokerReveal: {},
      chatLog: [],
      emptySince: null
    })

    cb({
      ok: true,
      roomId,
      token,
      room: sanitizeRoom(rooms.get(roomId))
    })
  })

  socket.on('joinRoom', ({ roomId, name }, cb) => {
    const room = rooms.get(roomId)
    if (!room) return cb({ ok: false, msg: '房间不存在' })
    if (room.phase !== 'lobby') return cb({ ok: false, msg: '游戏已开始' })
    if (room.players.length >= room.capacity) {
      return cb({ ok: false, msg: '房间已满' })
    }

    const token = uid()
    socket.data.playerId = token
    room.players.push(makePlayer(token, name || '玩家', socket.id))
    socket.join(roomId)
    socket.join(token)

    io.to(roomId).emit('roomUpdate', sanitizeRoom(room))

    cb({
      ok: true,
      roomId,
      token,
      room: sanitizeRoom(room),
      chatLog: room.chatLog || []
    })
  })

  socket.on('reconnect', ({ roomId, token }, cb) => {
    const room = rooms.get(roomId)
    if (!room) return cb({ ok: false, msg: '房间不存在' })

    const player = room.players.find(p => p.id === token)
    if (!player) return cb({ ok: false, msg: '玩家不在房间' })

    if (player.socketId && player.socketId !== socket.id) {
      const old = io.sockets.sockets.get(player.socketId)
      if (old) {
        old.data.playerId = null
        old.leave(roomId)
        old.leave(token)
      }
    }

    player.socketId = socket.id
    player.online = true
    socket.data.playerId = token
    socket.join(roomId)
    socket.join(token)

    room.emptySince = null
    transferHostIfNeeded(room)

    cb({
      ok: true,
      roomId,
      token,
      room: sanitizeRoom(room),
      myHand: room.hands[token] || null,
      mySeat: seatOf(room, token),
      chatLog: room.chatLog || []
    })

    io.to(roomId).emit('roomUpdate', sanitizeRoom(room))
    if (room.phase === 'playing') sendHandTo(room, player)
  })

  // 返回大厅 / 离开房间
  socket.on('leaveRoom', ({ roomId }, cb) => {
    const room = rooms.get(roomId)
    const playerId = socket.data.playerId

    socket.leave(roomId)
    if (playerId) socket.leave(playerId)
    socket.data.playerId = null

    if (room && playerId) {
      const p = room.players.find(pl => pl.id === playerId)
      if (p) {
        if (room.phase === 'lobby' || room.phase === 'teamAssigned') {
          room.players = room.players.filter(pl => pl.id !== playerId)
          if (room.phase === 'teamAssigned') {
            room.phase = 'lobby'
            room.seats = null
            room.teamA = []
            room.teamB = []
          }
          if (room.players.length === 0) {
            rooms.delete(roomId)
          } else {
            transferHostIfNeeded(room)
            io.to(roomId).emit('roomUpdate', sanitizeRoom(room))
            io.to(roomId).emit('hostChanged', { hostId: room.hostId })
          }
        } else {
          p.socketId = null
          p.online = false
          transferHostIfNeeded(room)
          io.to(roomId).emit('roomUpdate', sanitizeRoom(room))
          io.to(roomId).emit('hostChanged', { hostId: room.hostId })
        }
      }
    }

    cb && cb({ ok: true })
  })

  socket.on('assignTeams', ({ roomId }, cb) => {
    const room = rooms.get(roomId)
    const playerId = socket.data.playerId

    if (!room) return cb({ ok: false, msg: '房间不存在' })
    if (room.hostId !== playerId) return cb({ ok: false, msg: '只有房主能分伙' })
    if (room.phase !== 'lobby') return cb({ ok: false, msg: '已经分过伙了' })

    const n = room.players.length
    if (n < 4 || n > 8 || n % 2 !== 0) {
      return cb({ ok: false, msg: '人数必须是4/6/8才能分伙' })
    }

    const half = n / 2
    const drawn = shuffle(room.players)
    const bigWang = drawn[0]
    const smallWang = drawn[1]
    const rest = drawn.slice(2)

    const teamA = [bigWang]
    const teamB = [smallWang]

    for (const p of shuffle(rest)) {
      if (teamA.length < half) teamA.push(p)
      else teamB.push(p)
    }

    const teamAShuffled = shuffle(teamA)
    const teamBShuffled = shuffle(teamB)

    const seats = []
    let ai = 0
    let bi = 0

    for (let s = 0; s < n; s++) {
      const p = s % 2 === 0 ? teamAShuffled[ai++] : teamBShuffled[bi++]
      seats.push({
        seat: s,
        id: p.id,
        name: p.name,
        team: s % 2 === 0 ? 'A' : 'B',
        isBigWang: p.id === bigWang.id,
        isSmallWang: p.id === smallWang.id
      })
    }

    room.seats = seats
    room.teamA = teamA.map(p => p.id)
    room.teamB = teamB.map(p => p.id)
    room.phase = 'teamAssigned'

    io.to(roomId).emit('teamsAssigned', {
      room: sanitizeRoom(room),
      seats
    })

    cb({ ok: true })
  })

  socket.on('startDeal', ({ roomId }, cb) => {
    const room = rooms.get(roomId)
    const playerId = socket.data.playerId

    if (!room) return cb({ ok: false, msg: '房间不存在' })
    if (room.hostId !== playerId) return cb({ ok: false, msg: '只有房主能发牌' })
    if (!room.seats) return cb({ ok: false, msg: '请先抽王分伙' })
    if (room.phase === 'finished') return cb({ ok: false, msg: '游戏已结束' })

    if (room.phase === 'roundEnd') room.round += 1

    if (room.phase !== 'teamAssigned' && room.phase !== 'roundEnd') {
      return cb({ ok: false, msg: '当前阶段不能发牌' })
    }

    try {
      dealRoom(roomId, room)
      io.to(roomId).emit('roomUpdate', sanitizeRoom(room))
      cb({ ok: true })
    } catch (e) {
      cb({ ok: false, msg: e.message })
    }
  })

  socket.on('playCards', ({ roomId, cardIds }, cb) => {
    const room = rooms.get(roomId)
    const playerId = socket.data.playerId

    if (!room || room.phase !== 'playing') {
      return cb({ ok: false, msg: '当前不能出牌' })
    }
    if (!playerId) return cb({ ok: false, msg: '未加入房间' })

    const seatIdx = seatOf(room, playerId)
    if (seatIdx === -1) return cb({ ok: false, msg: '不在房间' })
    if (room.currentTurnSeat !== seatIdx) {
      return cb({ ok: false, msg: '还没轮到你' })
    }

    const hand = room.hands[playerId] || []
    const cards = cardIds.map(id => hand.find(c => c.id === id)).filter(Boolean)

    if (cards.length !== cardIds.length) {
      return cb({ ok: false, msg: '手牌中没有这些牌' })
    }

    const play = analyzePlay(cards)
    if (!play) return cb({ ok: false, msg: '牌型不合法' })

    if (room.lastPlay && room.lastPlay.playerId !== playerId) {
      if (!canBeat(play, room.lastPlay)) {
        return cb({ ok: false, msg: '压不过上家' })
      }
    }

    room.hands[playerId] = hand.filter(c => !cardIds.includes(c.id))

    const playerObj = room.players.find(p => p.id === playerId)
    sendHandTo(room, playerObj)

    if (playerObj && playerObj.stats) {
      if (play.type === 'HONG') playerObj.stats.hongCount++
      if (play.type === 'BOMB') playerObj.stats.bombCount++
    }

    room.lastPlay = {
      playerId,
      cards,
      type: play.type,
      rankKey: play.rankKey,
      suit: play.suit || '',
      rankVal: play.rankVal,
      length: play.length
    }

    room.passCount = 0
    room.freePassCount = 0
    room.freePlayPlayerId = playerId
    room.mustPlay = false

    let roundEnded = false
    let roundEndPayload = null
    let isFirstOutNow = false

    if (room.hands[playerId].length === 0) {
      room.finished.push(playerId)

      if (!room.firstOutId) {
        room.firstOutId = playerId
        room.lastFirstOutId = playerId
        isFirstOutNow = true
        if (playerObj && playerObj.stats) playerObj.stats.firstOut++
      }

      const aOut = teamAllFinished(room, room.teamA)
      const bOut = teamAllFinished(room, room.teamB)

      if (aOut || bOut) {
        let winnerTeam
        if (aOut && bOut) {
          winnerTeam = room.teamA.includes(room.firstOutId) ? 'A' : 'B'
        } else if (aOut) {
          winnerTeam = 'A'
        } else {
          winnerTeam = 'B'
        }

        const firstOutTeam = room.teamA.includes(room.firstOutId) ? 'A' : 'B'

        let captured = 0
        let scored = false

        if (winnerTeam === firstOutTeam) {
          const loserIds = winnerTeam === 'A' ? room.teamB : room.teamA
          captured = loserIds.filter(id => !room.finished.includes(id)).length
          room.scores[winnerTeam] += captured
          scored = true
        }

        for (const p of room.players) {
          if (p.stats) p.stats.gamesPlayed++
        }

        const winnerIds = winnerTeam === 'A' ? room.teamA : room.teamB
        const loserIds = winnerTeam === 'A' ? room.teamB : room.teamA

        if (scored) {
          for (const pid of winnerIds) {
            const p = room.players.find(pl => pl.id === pid)
            if (p && p.stats) {
              p.stats.gamesWon++
              p.stats.scoreEarned += captured
            }
          }
          for (const pid of loserIds) {
            if (!room.finished.includes(pid)) {
              const p = room.players.find(pl => pl.id === pid)
              if (p && p.stats) p.stats.capturedCount++
            }
          }
        }

        room.phase = 'roundEnd'
        roundEnded = true
        roundEndPayload = {
          firstOutId: room.firstOutId,
          firstOutTeam,
          winnerTeam,
          captured,
          scored,
          scores: room.scores
        }
      }
    }

    if (!roundEnded) {
      room.currentTurnSeat = nextActiveSeat(room, seatIdx)
    }

    io.to(roomId).emit('played', {
      playerId,
      cards,
      play,
      currentTurnSeat: room.currentTurnSeat,
      finished: room.finished,
      lastPlay: room.lastPlay,
      mustPlay: false,
      remainCount: room.hands[playerId].length,
      firstOutId: room.firstOutId,
      isFirstOut: isFirstOutNow
    })

    if (roundEnded) {
      io.to(roomId).emit('roundEnd', roundEndPayload)
    }

    io.to(roomId).emit('roomUpdate', sanitizeRoom(room))
    cb({ ok: true })
  })

  socket.on('pass', ({ roomId }, cb) => {
    const room = rooms.get(roomId)
    const playerId = socket.data.playerId

    if (!room || room.phase !== 'playing') {
      return cb({ ok: false, msg: '当前不能过' })
    }
    if (!playerId) return cb({ ok: false, msg: '未加入房间' })

    const seatIdx = seatOf(room, playerId)
    if (seatIdx === -1) return cb({ ok: false, msg: '不在房间' })
    if (room.currentTurnSeat !== seatIdx) {
      return cb({ ok: false, msg: '还没轮到你' })
    }
    if (room.mustPlay) {
      return cb({ ok: false, msg: '必须出牌，不能跳过' })
    }

    let jiefeng = false

    if (!room.lastPlay) {
      room.freePassCount++
      const activeCount = room.seats.filter(s => !room.finished.includes(s.id)).length

      if (room.freePassCount >= activeCount - 1) {
        room.freePassCount = 0
        let targetSeat = seatOf(room, room.freePlayPlayerId)
        const targetPlayer = room.players.find(p => p.id === room.freePlayPlayerId)

        if (
          targetSeat === -1 ||
          room.finished.includes(room.freePlayPlayerId) ||
          (targetPlayer && !targetPlayer.online)
        ) {
          const fromSeat = targetSeat === -1 ? 0 : targetSeat
          targetSeat = nextActiveSeat(room, fromSeat)
          room.freePlayPlayerId = room.seats[targetSeat].id
        }

        room.currentTurnSeat = targetSeat
        room.mustPlay = true
      } else {
        room.currentTurnSeat = nextActiveSeat(room, seatIdx)
      }
    } else {
      room.passCount++

      const activeIds = room.seats
        .filter(s => !room.finished.includes(s.id))
        .map(s => s.id)

      const otherActive = activeIds.filter(id => id !== room.lastPlay.playerId)

      if (room.passCount >= otherActive.length) {
        const lpId = room.lastPlay.playerId
        const lpSeat = seatOf(room, lpId)
        const lpTeam = room.seats[lpSeat].team

        room.lastPlay = null
        room.passCount = 0
        room.freePassCount = 0
        room.mustPlay = false

        if (!room.finished.includes(lpId)) {
          room.currentTurnSeat = lpSeat
          room.freePlayPlayerId = lpId
        } else {
          const teammateSeat = nextTeammateSeat(room, lpSeat, lpTeam)

          if (teammateSeat !== -1) {
            room.currentTurnSeat = teammateSeat
            room.freePlayPlayerId = room.seats[teammateSeat].id
            jiefeng = true

            const teammateId = room.seats[teammateSeat].id
            const tp = room.players.find(p => p.id === teammateId)
            if (tp && tp.stats) tp.stats.jiefengCount++
          } else {
            room.currentTurnSeat = nextActiveSeat(room, lpSeat)
            room.freePlayPlayerId = room.seats[room.currentTurnSeat].id
          }
        }
      } else {
        room.currentTurnSeat = nextActiveSeat(room, seatIdx)
      }
    }

    io.to(roomId).emit('passed', {
      playerId,
      currentTurnSeat: room.currentTurnSeat,
      lastPlay: room.lastPlay,
      jiefeng,
      mustPlay: room.mustPlay
    })

    io.to(roomId).emit('roomUpdate', sanitizeRoom(room))
    cb({ ok: true })
  })

  socket.on('endGame', ({ roomId }, cb) => {
    const room = rooms.get(roomId)
    const playerId = socket.data.playerId

    if (!room) return cb({ ok: false, msg: '房间不存在' })
    if (room.hostId !== playerId) return cb({ ok: false, msg: '只有房主能结束游戏' })
    if (room.phase === 'finished') return cb({ ok: false, msg: '游戏已结束' })

    room.phase = 'finished'

    io.to(roomId).emit('gameEnded', {
      scores: room.scores || { A: 0, B: 0 },
      seats: room.seats,
      teamA: room.teamA,
      teamB: room.teamB
    })

    io.to(roomId).emit('roomUpdate', sanitizeRoom(room))
    cb({ ok: true })
  })

  socket.on('chat', ({ roomId, text, emoji }, cb) => {
    const room = rooms.get(roomId)
    const playerId = socket.data.playerId

    if (!room) return cb && cb({ ok: false, msg: '房间不存在' })
    if (!playerId) return cb && cb({ ok: false, msg: '未加入房间' })

    const player = room.players.find(p => p.id === playerId)
    if (!player) return cb && cb({ ok: false, msg: '玩家不在房间' })

    let content = ''
    let type = 'text'

    if (text && typeof text === 'string') {
      content = text.trim().slice(0, 200)
      if (!content) return cb && cb({ ok: false, msg: '消息不能为空' })
    } else if (emoji && typeof emoji === 'string') {
      content = emoji.slice(0, 8)
      type = 'emoji'
      if (!content) return cb && cb({ ok: false, msg: '表情不能为空' })
    } else {
      return cb && cb({ ok: false, msg: '消息内容不能为空' })
    }

    const seat = room.seats ? room.seats.find(s => s.id === playerId) : null
    const message = {
      id: crypto.randomBytes(6).toString('hex'),
      playerId,
      name: player.name,
      team: seat ? seat.team : null,
      type,
      content,
      ts: Date.now()
    }

    room.chatLog.push(message)
    if (room.chatLog.length > 200) {
      room.chatLog = room.chatLog.slice(-200)
    }

    io.to(roomId).emit('chatMessage', message)
    cb && cb({ ok: true })
  })

  socket.on('disconnect', () => {
    const playerId = socket.data.playerId
    if (!playerId) return

    for (const [roomId, room] of rooms) {
      const p = room.players.find(p => p.id === playerId)
      if (!p) continue

      p.socketId = null
      p.online = false

      transferHostIfNeeded(room)

      io.to(roomId).emit('roomUpdate', sanitizeRoom(room))
      io.to(roomId).emit('hostChanged', { hostId: room.hostId })
    }
  })
})

setInterval(() => {
  const now = Date.now()
  for (const [roomId, room] of rooms) {
    if (room.players.every(p => !p.online)) {
      if (!room.emptySince) room.emptySince = now
      else if (now - room.emptySince > 10 * 60 * 1000) {
        rooms.delete(roomId)
      }
    } else {
      room.emptySince = null
    }
  }
}, 60 * 1000)

server.listen(process.env.PORT || 3000, () => {
  console.log('http://localhost:3000')
})