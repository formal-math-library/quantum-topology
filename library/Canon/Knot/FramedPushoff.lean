/-
The push-off of a framed knot in Euclidean 3-space: the parallel copy of the knot at a small
distance in the direction of the framing.
-/
import Canon.Knot.Framed

/-!
# The push-off of a framed knot

A framed knot `K` in `ℝ³` has, for every small `ε > 0`, a parallel copy `K_ε`: every point of `K`
is moved by the distance `ε` in the direction of the vector of the framing at this point.  The
copy is a knot that does not meet `K`; the linking number of `K` with it is the self-linking
number of the framed knot, and the Kontsevich integral of a framed knot is built from the pair
`(K, K_ε)`.

## Main definitions

* `Knot.FramedLink.shiftPoint K a t`: the point of parameter `t` of `K`, moved by the distance
  `a` along the framing.
* `Knot.FramedLink.IsPushoff K ε K'`: the knot `K'` is the push-off `K_ε` of the framed knot `K`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

/-- The point of parameter `t` of the framed knot `K` in `ℝ³`, moved by the distance `a` in the
direction of the vector `v = K.framing 0 t` of the framing at this point: the point
`K t + (a / ‖v‖) • v`.  For negative `a` the point moves in the opposite direction. -/
noncomputable def shiftPoint (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (a t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  K.toFun 0 t + (a / ‖K.framing 0 t‖) • K.framing 0 t

/-- The knot `K'` is the `ε`-push-off `K_ε` of the framed knot `K` in `ℝ³`.  Three things are
asked.  The number `ε` is positive.  The knot `K'` is the copy of `K` in which the point of every
parameter `t` has been moved by the distance `ε` in the direction of the vector of the framing at
this point, to the point `K.shiftPoint ε t`.  And `ε` is small, in this sense: the points
`K.shiftPoint a t` with `0 ≤ a ≤ ε` are different for different distances `a` and for parameters
`t` that are different modulo `2π`; that is, the segments that join the points of `K` to the
corresponding points of `K'` are pairwise disjoint, and they sweep out a band without
self-intersections between `K` and `K'`.  In particular `K'` does not meet `K`.  For a given `ε`
there is at most one such knot, and there is one for every small `ε`.

See more: cdm-vassiliev-book p.260
See more: cdm-vassiliev-book p.260
Convention: a point is moved by the distance `ε` along the vector of the framing whatever its length, any vector not tangent to the knot as for `Knot.FramedLink`; `ε` is small when the segments from the points of the knot to their copies are pairwise disjoint, the source not making smallness precise. -/
def IsPushoff (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ)
    (K' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  0 < ε ∧ (∀ t, K' 0 t = K.shiftPoint ε t) ∧
    ∀ a ∈ Set.Icc 0 ε, ∀ b ∈ Set.Icc 0 ε, ∀ s t : ℝ,
      K.shiftPoint a s = K.shiftPoint b t → a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

end FramedLink

end Knot
