/-
The self-linking number of a framed knot in Euclidean 3-space.
-/
import Canon.Knot.Framed
import Canon.Knot.LinkingNumber

/-!
# The self-linking number of a framed knot

A framed knot in `ℝ³ = EuclideanSpace ℝ (Fin 3)` is a knot `K` with a field `v` that is nowhere
tangent to it.  Pushing the knot a little along the field gives a second knot `K'`, the curve
`t ↦ K t + ε • v t` for a small `ε > 0`, which does not meet `K`.  The self-linking number of the
framed knot is the linking number of `K` and `K'`.

## Main definition

* `Knot.FramedLink.IsSelfLinkingNumber K z`: the integer `z` is the self-linking number of the
  framed knot `K`.

The tests in `Canon.Knot.SelfLinking.Sanity` show that every framed knot has exactly one
self-linking number.
-/

open scoped Manifold

namespace Knot

namespace FramedLink

/-- The integer `z` is the self-linking number of the framed knot `K` in `ℝ³`, with field `v`:
for every small `ε > 0`, the knot and its copy pushed off by `ε` along the field, the curve
`t ↦ K t + ε • v t`, are the two components of a link, and the linking number of these two
components is `z`.

See more: cdm-vassiliev-book p.44
See more: cdm-vassiliev-book p.32
See more: cdm-vassiliev-book p.44
Convention: a framed knot is a framed link with one component; a small shift is a shift by any `ε` with `0 < ε ≤ ε₀`, for some `ε₀ > 0`; the self-linking number is given as a relation between framed knots and integers, and every framed knot has exactly one. -/
def IsSelfLinkingNumber (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (z : ℤ) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
    ∃ P : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      P 0 = K.toFun 0 ∧ (P 1 = fun t => K.toFun 0 t + ε • K.framing 0 t) ∧
        P.linkingNumber 0 1 = z

end FramedLink

end Knot
