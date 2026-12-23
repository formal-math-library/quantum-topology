/-
Sign assignments for the empty rectangles of a toroidal grid, following Manolescu, Ozsváth, Szabó
and Thurston, *On combinatorial link Floer homology*, Section 4.
-/
import Canon.Grid.Rect
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.List.Nodup

/-!
# Sign assignments

A sign assignment attaches a sign `±1` to every empty rectangle joining two grid states of the
toroidal grid of size `n`, subject to three rules on pairs of rectangles that can be juxtaposed.
It is the datum needed to define the grid complex with integer coefficients.

## Main definitions

* `Grid.juxt`: the 2-chain of the juxtaposition of two empty rectangles.
* `Grid.vAnnulus`, `Grid.hAnnulus`: the 2-chains of vertical and horizontal annuli.
* `Grid.SignAssignment`: a sign assignment in the sense of Definition 4.1 of the source.
-/

namespace Grid

variable {n : ℕ}

/-- The 2-chain of the juxtaposition `r₁ ∗ r₂` of two empty rectangles: the sum of their
2-chains. It is the domain from `r₁.src` to `r₂.tgt` when `r₁.tgt = r₂.src`. -/
def juxt (r₁ r₂ : EmptyRectB n) : Fin n × Fin n → ℤ :=
  r₁.rect.chain + r₂.rect.chain

/-- The 2-chain of the vertical annulus swept when going rightwards from the vertical circle `a`
to the vertical circle `b`: it is `1` on the cells of the columns met on the way. -/
def vAnnulus (a b : Fin n) : Fin n × Fin n → ℤ := fun p =>
  if InArc a b p.fst then 1 else 0

/-- The 2-chain of the horizontal annulus swept when going upwards from the horizontal circle `c`
to the horizontal circle `d`: it is `1` on the cells of the rows met on the way. -/
def hAnnulus (c d : Fin n) : Fin n × Fin n → ℤ := fun p =>
  if InArc c d p.snd then 1 else 0

/-- A sign assignment on the toroidal grid of size `n`: a function `sign` from the empty
rectangles joining grid states to the signs `±1` (the units of `ℤ`) with three properties.

* `sq`: let `r₁, r₂, r₁', r₂'` be four pairwise different empty rectangles such that `r₂` starts
  where `r₁` ends, `r₂'` starts where `r₁'` ends, and the two juxtapositions are the same domain:
  they have the same initial state, the same final state and the same 2-chain. Then the products
  of signs along the two juxtapositions are opposite.
* `vert`: if `r₂` starts where `r₁` ends and their juxtaposition is a vertical annulus, the
  region between two different vertical circles, then the product of the two signs is `-1`.
* `horiz`: if `r₂` starts where `r₁` ends and their juxtaposition is a horizontal annulus, the
  region between two different horizontal circles, then the product of the two signs is `1`.

See more: most-combinatorial-link-floer p.25
Convention: `r₁ ∗ r₂` is read for `r₂` starting where `r₁` ends, and two such juxtapositions are equal when they have the same initial state, the same final state and the same 2-chain; an annulus is the region between two different vertical, or two different horizontal, circles. -/
structure SignAssignment (n : ℕ) where
  /-- The sign of an empty rectangle. -/
  sign :
    EmptyRectB n → ℤˣ
  sq : ∀ r₁ r₂ r₁' r₂' : EmptyRectB n,
    r₁.tgt = r₂.src → r₁'.tgt = r₂'.src → r₁.src = r₁'.src → r₂.tgt = r₂'.tgt →
    juxt r₁ r₂ = juxt r₁' r₂' → [r₁, r₂, r₁', r₂'].Nodup →
    sign r₁ * sign r₂ = -(sign r₁' * sign r₂')
  vert : ∀ r₁ r₂ : EmptyRectB n, r₁.tgt = r₂.src →
    (∃ a b : Fin n, a ≠ b ∧ juxt r₁ r₂ = vAnnulus a b) → sign r₁ * sign r₂ = -1
  horiz : ∀ r₁ r₂ : EmptyRectB n, r₁.tgt = r₂.src →
    (∃ c d : Fin n, c ≠ d ∧ juxt r₁ r₂ = hAnnulus c d) → sign r₁ * sign r₂ = 1

end Grid
