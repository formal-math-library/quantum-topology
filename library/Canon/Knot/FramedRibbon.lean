/-
The ribbon of a framed knot in Euclidean 3-space: the knot drawn as a thin band.
-/
import Canon.Knot.Framed

/-!
# The ribbon of a framed knot

A framed knot `K` in `ℝ³` can be drawn as a ribbon: a narrow strip in space that runs along the
knot, with the knot as its middle line, and that turns about the knot as the framing does.  The
strip consists of the short segments through the points of the knot along the vectors of the
framing; its two edges are parallel copies of the knot, pushed off along the framing and against
it.

## Main definitions

* `Knot.FramedLink.bandPoint K a t`: the point at the signed distance `a` from the point of
  parameter `t` of `K`, along the vector of the framing.
* `Knot.FramedLink.IsRibbon K ε B`: the set `B` is the ribbon of half-width `ε` of the framed knot
  `K`.
-/

open scoped Manifold ContDiff

namespace Knot

namespace FramedLink

/-- The point at the signed distance `a` from the point of parameter `t` of the framed knot `K`
in `ℝ³`, on the line through this point along the vector `v = K.framing 0 t` of the framing: the
point `K t + (a / ‖v‖) • v`.  It lies on the side to which `v` points when `a > 0`, and on the
other side when `a < 0`. -/
noncomputable def bandPoint (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (a t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  K.toFun 0 t + (a / ‖K.framing 0 t‖) • K.framing 0 t

/-- The set `B` of points of `ℝ³` is the ribbon of half-width `ε` of the framed knot `K`, the
picture of `K` as a thin band.  Three things are asked.  The half-width `ε` is positive.  The
points `K.bandPoint a t` with `-ε ≤ a ≤ ε` are different for different `a` and for parameters `t`
that are different modulo `2π`: the band has no self-intersections, and it is an annulus, the
parameter `t` running around it and `a` across it.  And `B` is the set of these points: the union
of the segments of length `2 ε` that have their midpoints on the knot and run along the vectors
of the framing.  The middle line `a = 0` of the band is the knot, and its two edges `a = ε` and
`a = -ε` are the copies of the knot shifted by `ε` along the framing and against it.

See more: cdm-vassiliev-book p.33
See more: cdm-vassiliev-book p.33
Convention: the knot is the middle line of the strip, which extends by the width `ε` to both sides, along the vectors of the framing and against them, at distances that do not depend on their lengths; the width, left open by the source, is a parameter, and the strip is narrow when it does not meet itself. -/
def IsRibbon (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  0 < ε ∧
    (∀ a ∈ Set.Icc (-ε) ε, ∀ b ∈ Set.Icc (-ε) ε, ∀ s t : ℝ,
      K.bandPoint a s = K.bandPoint b t → a = b ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
    B = {x | ∃ a ∈ Set.Icc (-ε) ε, ∃ t : ℝ, x = K.bandPoint a t}

end FramedLink

end Knot
