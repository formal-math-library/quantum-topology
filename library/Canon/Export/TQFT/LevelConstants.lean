/-
The Kirby colour and the normalising constants of the skein theory at a root of unity of order 2p.
-/
import Canon.WRT.Pair

/-!
# The constants of the theory of level `p`

For `p ≥ 3` and a primitive `2p`-th root of unity `A` the invariants of closed 3-manifolds of
Blanchet, Habegger, Masbaum and Vogel are made from a colour of the solid torus and two numbers.

## Main definitions

* `Export.levelKirbyColour p A`: the Kirby colour `ω_p`.
* `Export.levelEta p A`: the constant `η`.
* `Export.levelKappa p A`: the constant `κ = η ⟨ω_p⟩_{U₊}`.
-/

open Polynomial

noncomputable section

namespace Export

/-- The **Kirby colour** `ω_p` of level `p` at the unit `A`: the polynomial `∑ ⟨e_i⟩ e_i` in the
core `z` of the solid torus, where `e_i` is the `i`-th Chebyshev polynomial and `⟨e_i⟩` its value
at `-A² - A⁻²`, the sum being over the colours `0, …, p/2 - 2` for even `p` and over the even
colours `0, 2, …, p - 3` for odd `p`.  It is the colour with which `WRT.IsPairValue` computes the
invariants of level `p`.

See more: detcherry-kalfagianni-yang-tv-volume p.6
Convention: `p` is the index of BHMV, so the source's `ω_r` is `p = 2r` and its `ω'_r` is `p = r` odd; no factor `η` is included; any unit `A`, meant to be a primitive `2p`-th root of unity; the sum is empty for `p ≤ 2`. -/
def levelKirbyColour (p : ℕ) (A : ℂˣ) : ℂ[X] :=
  WRT.twistedColor A (WRT.levelColours p) 0

/-- The **constant `η`** of level `p` at the unit `A`: the number `(A² - A⁻²) / √(-p)`, with
`√(-p) = i √p`.  Its square is the inverse of the bracket of the `0`-framed unknot coloured by
`ω_p`.

See more: detcherry-kalfagianni-yang-tv-volume p.6
See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: `p` is the index of BHMV, so `η_r` is `p = 2r` and `η'_r` is `p = r` odd; the root `√(-p)` is `i √p`; `0` for `p = 0`. -/
def levelEta (p : ℕ) (A : ℂˣ) : ℂ :=
  WRT.eta p A

/-- The **constant `κ`** of level `p` at the unit `A`: `η` times the bracket of the unknot with
framing `1` coloured by `ω_p`.  A change of the weight of a 3-manifold by one multiplies its
invariant by `κ`.

See more: detcherry-kalfagianni-yang-tv-volume p.6
See more: detcherry-kalfagianni-yang-tv-volume p.7
Convention: `p` is the index of BHMV, so `κ_r` is `p = 2r` and `κ'_r` is `p = r` odd; the unknot `U₊` has framing `+1`, with curl factor `-A³`. -/
def levelKappa (p : ℕ) (A : ℂˣ) : ℂ :=
  WRT.kappa p A

end Export

end
