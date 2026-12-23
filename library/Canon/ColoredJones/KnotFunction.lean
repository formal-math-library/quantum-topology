import Canon.Braid.Closure
import Canon.ColoredJones.Braid
import Canon.Knot.Sphere

/-!
# The coloured Jones function of a knot

The coloured Jones function of a knot `K` of the 3-sphere sends an integer `n ≥ 1` to the
coloured Jones polynomial of `K` for the `n`-dimensional irreducible representation of `sl₂`, a
Laurent polynomial in `t` that is `[n] = (t ^ (2 * n) - t ^ (-2 * n)) / (t ^ 2 - t ^ (-2))` on
the unknot; the colour `0` has the value `0` and the colour `-n` the value `-J n`. It is computed
from a braid word whose closed braid is the knot.

## Main definitions

* `ColoredJones.wordFunction R m w`: the function `ℤ → R[t, t⁻¹]` computed from a braid word
  `w` on `m` strands.
* `ColoredJones.IsJonesFunction K J`: `J` is the coloured Jones function of the knot `K` of the
  3-sphere, with coefficients in a commutative ring `R`.
-/

open scoped Manifold

open LaurentPolynomial

namespace ColoredJones

/-- The function `ℤ → R[t, t⁻¹]` computed from a braid word `w` on `m` strands: a colour
`n ≥ 1` is sent to the unframed coloured Jones polynomial `ColoredJones.unnormalized n m w` of
the word, read in the variable `t = T⁻¹` with coefficients in `R`; the colour `0` is sent to `0`
and a colour `-n` to minus the value at `n`. -/
noncomputable def wordFunction (R : Type*) [CommRing R] (m : ℕ) (w : List (Fin (m - 1) × Bool))
    (n : ℤ) : R[T;T⁻¹] :=
  n.sign • eval₂ (Int.castRingHom R[T;T⁻¹]) (isUnit_T (-1)).unit (unnormalized n.natAbs m w)

/-- The function `J : ℤ → R[t, t⁻¹]` is the coloured Jones function of the knot `K` of the
3-sphere: `K` is isotopic to the image in the 3-sphere of a knot of `ℝ³` that is the closed
braid of a braid word `w`, and for every `n ≥ 1` the value `J n` is the coloured Jones polynomial
of that closed braid for the `n`-dimensional irreducible representation of `sl₂`, with framing
zero and with the value `(t ^ (2 * n) - t ^ (-2 * n)) / (t ^ 2 - t ^ (-2))` on the unknot, while
`J 0 = 0` and `J (-n) = -J n` (see `ColoredJones.wordFunction`). Braid words related by Markov
moves give the same function, so that by Markov's theorem `J` is determined by `K`.

See more: le-tran-aj-conjecture p.1
Convention: the variable of `J` is the source's `t`, the inverse of that of `ColoredJones.unnormalized`; `t ^ (-4)` is Jones's variable, so the right-handed trefoil has `J 2 = t ^ (-2) + t ^ (-6) + t ^ (-10) - t ^ (-18)`; coefficients lie in any commutative ring, the source's being the integers. -/
def IsJonesFunction {R : Type*} [CommRing R]
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (J : ℤ → R[T;T⁻¹]) : Prop :=
  ∃ (K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (m : ℕ) (w : List (Fin (m - 1) × Bool)),
    K.IsotopicB K₀.toSphere ∧ Braid.IsClosedBraid w K₀ ∧ J = wordFunction R m w

end ColoredJones
