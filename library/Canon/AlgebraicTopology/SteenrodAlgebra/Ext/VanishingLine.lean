import Mathlib.Order.WithBot

namespace SteenrodAlgebra

/-- Adams' vanishing-line function `P`: `P(4k) = 8k`, `P(4k+1) = 8k+1`, `P(4k+2) = 8k+2`,
`P(4k+3) = 8k+4` for every integer `k`. `Ext_A^{s,t}(L, 𝔽₂)` vanishes for `t - s < P(s)` when
`L` is `A(0)`-free and connective.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 168, unnumbered (prose, before the
general Adams vanishing theorem).
Catalogue: ht-not-vanishing-line-function-p-s. -/
def adamsBoundP (s : ℤ) : ℤ :=
  8 * (s / 4) + if s % 4 = 0 then 0 else if s % 4 = 1 then 1 else if s % 4 = 2 then 2 else 4

/-- The bound `F`: `+∞` for `s ≤ -5`, the values `-8, -7, -6, -4, 1, 8, 6, 18, 18, 21` at
`s = -4, …, 5`, and `5s + 3` for `s ≥ 6`. `w₁` on `Ext_{A(2)}^{s,t}(M₁, 𝔽₂)` is an isomorphism for
`t - s < F(s)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, immediately
before Proposition 4.4).
Catalogue: ht-not-bounding-functions-f-s-and-g-s. -/
def adamsBoundF (s : ℤ) : WithTop ℤ :=
  if s ≤ -5 then ⊤
  else if s ≤ 5 then (([-8, -7, -6, -4, 1, 8, 6, 18, 18, 21] : List ℤ).getD (s + 4).toNat 0 : ℤ)
  else ((5 * s + 3 : ℤ) : WithTop ℤ)

/-- The bound `G`: `+∞` for `s ≤ -5`, the values `-8, -7, -6, -4, 1, 8, 10, 18, 23, 25` at
`s = -4, …, 5`, and `5s + 3` for `s ≥ 6`. `w₁` on `Ext_{A(2)}^{s,t}(M₁, 𝔽₂)` is surjective for
`t - s < G(s)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, immediately
before Proposition 4.4).
Catalogue: ht-not-bounding-functions-f-s-and-g-s. -/
def adamsBoundG (s : ℤ) : WithTop ℤ :=
  if s ≤ -5 then ⊤
  else if s ≤ 5 then (([-8, -7, -6, -4, 1, 8, 10, 18, 23, 25] : List ℤ).getD (s + 4).toNat 0 : ℤ)
  else ((5 * s + 3 : ℤ) : WithTop ℤ)

/-- The bound `H`: `-s - 12` for `s ≤ -4`, the values `-8, -7, -6, -4, 1, 6, 10, 18, 21, 25` at
`s = -3, …, 6`, and `5s - 2` for `s ≥ 7`. `w₁` on `Ext_{A(2)}^{s,t}(L, 𝔽₂)` is an isomorphism for
`t - s < H(s)` when `L` is `A(0)`-free and connective.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, after
Figure 4.1).
Catalogue: ht-not-bounding-functions-h-s-and-i-s. -/
def adamsBoundH (s : ℤ) : ℤ :=
  if s ≤ -4 then -s - 12
  else if s ≤ 6 then ([-8, -7, -6, -4, 1, 6, 10, 18, 21, 25] : List ℤ).getD (s + 3).toNat 0
  else 5 * s - 2

/-- The bound `I`: `-s - 12` for `s ≤ -4`, the values `-7, -6, -4, 1, 7, 10, 18, 22, 25, 33` at
`s = -3, …, 6`, and `5s + 3` for `s ≥ 7`. `w₁` on `Ext_{A(2)}^{s,t}(L, 𝔽₂)` is surjective for
`t - s < I(s)` when `L` is `A(0)`-free and connective.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, after
Figure 4.1).
Catalogue: ht-not-bounding-functions-h-s-and-i-s. -/
def adamsBoundI (s : ℤ) : ℤ :=
  if s ≤ -4 then -s - 12
  else if s ≤ 6 then ([-7, -6, -4, 1, 7, 10, 18, 22, 25, 33] : List ℤ).getD (s + 3).toNat 0
  else 5 * s + 3

/-- The bound `J`: for `i < 0`, `J(4i) = 8i-4`, `J(4i+1) = 8i`, `J(4i+2) = 8i+1`,
`J(4i+3) = 8i+2`; the values `-4, 1, 6, 10, 18, 21, 25` at `s = 0, …, 6`; and `5s - 2` for
`s ≥ 7`. Every power `w₁^m` on `Ext_{A(2)}(L, 𝔽₂)` is an isomorphism for `t - s < J(s)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, after
Proposition 4.5).
Catalogue: ht-not-bounding-functions-j-s-and-k-s. -/
def adamsBoundJ (s : ℤ) : ℤ :=
  if s < 0 then
    8 * (s / 4) + if s % 4 = 0 then -4 else if s % 4 = 1 then 0 else if s % 4 = 2 then 1 else 2
  else if s ≤ 6 then ([-4, 1, 6, 10, 18, 21, 25] : List ℤ).getD s.toNat 0
  else 5 * s - 2

/-- The bound `K`: for `i < 0`, `K(4i) = 8i`, `K(4i+1) = 8i+1`, `K(4i+2) = 8i+2`,
`K(4i+3) = 8i+4`; the values `1, 7, 10, 18, 22, 25, 33` at `s = 0, …, 6`; and `5s + 3` for
`s ≥ 7`. Every power `w₁^m` on `Ext_{A(2)}(L, 𝔽₂)` is surjective for `t - s < K(s)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, after
Proposition 4.5).
Catalogue: ht-not-bounding-functions-j-s-and-k-s. -/
def adamsBoundK (s : ℤ) : ℤ :=
  if s < 0 then
    8 * (s / 4) + if s % 4 = 0 then 0 else if s % 4 = 1 then 1 else if s % 4 = 2 then 2 else 4
  else if s ≤ 6 then ([1, 7, 10, 18, 22, 25, 33] : List ℤ).getD s.toNat 0
  else 5 * s + 3

/-- The bound `L`: for `i < 0`, `L(4i) = 8i-5`, `L(4i+1) = 8i-1`, `L(4i+2) = 8i`,
`L(4i+3) = 8i+1`; the values `-5, 0, 6, 9, 16, 21, 24, 31` at `s = 0, …, 7`; and `5s - 3` for
`s ≥ 8`. It bounds the isomorphism range of `θ_n` on `Ext_{A(n)}(L, 𝔽₂)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, before
Proposition 4.7).
Catalogue: ht-not-bounding-functions-l-s-m-s-and-n-s. -/
def adamsBoundL (s : ℤ) : ℤ :=
  if s < 0 then
    8 * (s / 4) + if s % 4 = 0 then -5 else if s % 4 = 1 then -1 else if s % 4 = 2 then 0 else 1
  else if s ≤ 7 then ([-5, 0, 6, 9, 16, 21, 24, 31] : List ℤ).getD s.toNat 0
  else 5 * s - 3

/-- The bound `M`: equal to `L` except `M(0) = 0` and `M(1) = 3`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, before
Proposition 4.7).
Catalogue: ht-not-bounding-functions-l-s-m-s-and-n-s. -/
def adamsBoundM (s : ℤ) : ℤ :=
  if s = 0 then 0 else if s = 1 then 3 else adamsBoundL s

/-- The bound `N`: for `i < 0`, `N(4i) = 8i`, `N(4i+1) = 8i+1`, `N(4i+2) = 8i+2`,
`N(4i+3) = 8i+4`; the values `1, 7, 10, 17, 22, 25, 32, 38` at `s = 0, …, 7`; and `5s + 3` for
`s ≥ 8`. It bounds the surjectivity range of `θ_n` on `Ext_{A(n)}(L, 𝔽₂)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §4.2, unnumbered (prose, before
Proposition 4.7).
Catalogue: ht-not-bounding-functions-l-s-m-s-and-n-s. -/
def adamsBoundN (s : ℤ) : ℤ :=
  if s < 0 then
    8 * (s / 4) + if s % 4 = 0 then 0 else if s % 4 = 1 then 1 else if s % 4 = 2 then 2 else 4
  else if s ≤ 7 then ([1, 7, 10, 17, 22, 25, 32, 38] : List ℤ).getD s.toNat 0
  else 5 * s + 3

/-- The bound `Q(s) = M(s - 1) + 1`. It bounds the isomorphism range of `π_n` on
`Ext_A(𝔽₂, 𝔽₂)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 168, unnumbered (prose, after
Theorem 4.8).
Catalogue: ht-not-bounding-functions-q-s-and-r-s. -/
def adamsBoundQ (s : ℤ) : ℤ :=
  adamsBoundM (s - 1) + 1

/-- The bound `R(s) = N(s - 1) + 1`. It bounds the surjectivity range of `π_n` on
`Ext_A(𝔽₂, 𝔽₂)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 168, unnumbered (prose, after
Theorem 4.8).
Catalogue: ht-not-bounding-functions-q-s-and-r-s. -/
def adamsBoundR (s : ℤ) : ℤ :=
  adamsBoundN (s - 1) + 1

end SteenrodAlgebra
