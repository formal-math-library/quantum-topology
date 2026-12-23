/-
The knots `5_2` and `6_1` of the knot table, as twist knots.
-/
import Canon.Knot.DoubleTwist

/-!
# The knots `5_2` and `6_1`

The knot table lists the prime knots by crossing number, a knot and its mirror image under one
name.  The knots `5_2` and `6_1` are twist knots: each has an alternating diagram made of a clasp
of two crossings and a band of three, respectively four, further crossings.

## Main definitions

* `Knot.IsFiveTwo K`: the knot `K` in the 3-sphere is the knot `5_2`.
* `Knot.IsSixOne K`: the knot `K` in the 3-sphere is the knot `6_1`, the stevedore knot.

The 3-sphere is the unit sphere of `ℝ⁴`, and a knot in it is a link with one component.
-/

open scoped Manifold

namespace Knot

/-- The knot `K` in the 3-sphere is the knot `5_2` of the knot table: the twist knot with an
alternating diagram of five crossings, a clasp of two crossings joined to a band of three
crossings, or its mirror image.  In the notation of `Knot.IsDoubleTwist`, where the two bands of
an alternating diagram have opposite handedness, that diagram is the one of `J(2, -3)` and its
mirror image the one of `J(-2, 3)`; `K` is the knot `5_2` when one of the two is a diagram
of `K`.

See more: purcell-hyperbolic-knot-theory p.22
See more: purcell-hyperbolic-knot-theory p.21
Convention: the knot table has one entry for a knot and its mirror image, so both are the knot `5_2` here; the source writes `J(2, 3)` for it, counting the crossings of an alternating diagram, which in the signed notation of `Knot.IsDoubleTwist` is `J(2, -3)`. -/
def IsFiveTwo (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  IsDoubleTwist 2 (-3) K ∨ IsDoubleTwist (-2) 3 K

/-- The knot `K` in the 3-sphere is the knot `6_1` of the knot table, the stevedore knot: the
twist knot with an alternating diagram of six crossings, a clasp of two crossings joined to a
band of four crossings, or its mirror image.  In the notation of `Knot.IsDoubleTwist`, where the
two bands of an alternating diagram have opposite handedness, that diagram is the one of
`J(2, -4)` and its mirror image the one of `J(-2, 4)`; `K` is the knot `6_1` when one of the two
is a diagram of `K`.

See more: purcell-hyperbolic-knot-theory p.22
See more: purcell-hyperbolic-knot-theory p.21
Convention: the knot table has one entry for a knot and its mirror image, so both are the knot `6_1` here; the source writes `J(2, 4)` for it, counting the crossings of an alternating diagram, which in the signed notation of `Knot.IsDoubleTwist` is `J(2, -4)`. -/
def IsSixOne (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  IsDoubleTwist 2 (-4) K ∨ IsDoubleTwist (-2) 4 K

end Knot
