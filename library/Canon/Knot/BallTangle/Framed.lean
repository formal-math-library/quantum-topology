/-
Framed oriented tangles in a ball with marked points on its boundary, after Aiston and Morton,
Idempotents of Hecke algebras of type A, section 3.
-/
import Canon.Knot.BallTangle

/-!
# Framed oriented tangles in a ball with inputs and outputs

A framed oriented tangle in a ball `B` with a set of inputs and a set of outputs marked on the
sphere `∂B` consists of oriented arcs in `B`, each running from an input to an output, and of
oriented closed curves in the interior of `B`, every component with a chosen parallel.

## Main definitions

* `Knot.FramedBallTangle c r PI PO`: the framed oriented tangles in the closed ball of centre `c`
  and radius `r` with inputs `PI` and outputs `PO`.
-/

open Set Metric
open scoped ContDiff

namespace Knot

/-- A framed oriented tangle in the pair `(B, P)`, where `B` is the closed ball of centre `c` and
radius `r` in three-space and `P` is the union of the set `PI` of inputs and the set `PO` of
outputs. It is an oriented tangle in `B`, with arcs and closed curves as its components, such
that every arc runs from an input to an output and every marked point is an end of an arc: the
starting points `arc i 0` of the arcs are exactly the inputs and their end points `arc i 1` are
exactly the outputs. Every component is framed, that is, it has a chosen parallel: the arc
`arc i` carries the smooth field of vectors `arcFrame i` and the closed curve `circle j` the
smooth field `circleFrame j`, of period `1`, and at no point of the component is the vector of
the field a multiple of the velocity, so that the field is nowhere zero and nowhere tangent;
the parallel is the component pushed off along the field.

See more: aiston-morton-idempotents-hecke p.9
See more: aiston-morton-idempotents-hecke p.9
Convention: a 3-ball is the round ball `B` of `ℝ³` of centre `c` and radius `r`, to which every smooth 3-ball is diffeomorphic; the parallel of a component is given by a smooth field of vectors along it, nowhere tangent to it; the laws force `PI` and `PO` to be disjoint sets of `n` points of `∂B`, one per arc.
-/
structure FramedBallTangle (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ)
    (PI PO : Set (EuclideanSpace ℝ (Fin 3))) extends BallTangle c r where
  range_arc_zero : range (fun i => arc i 0) = PI
  range_arc_one : range (fun i => arc i 1) = PO
  /-- The framing of the arcs; only the restriction of `arcFrame i` to `[0, 1]` matters. -/
  arcFrame : Fin arcs → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The framing of the closed components, as maps of period `1`. -/
  circleFrame : Fin circles → ℝ → EuclideanSpace ℝ (Fin 3)
  arcFrame_contDiff : ∀ i, ContDiff ℝ ∞ (arcFrame i)
  circleFrame_contDiff : ∀ j, ContDiff ℝ ∞ (circleFrame j)
  circleFrame_periodic : ∀ j, Function.Periodic (circleFrame j) 1
  arcFrame_ne_smul : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ, arcFrame i t ≠ a • deriv (arc i) t
  circleFrame_ne_smul : ∀ j t, ∀ a : ℝ, circleFrame j t ≠ a • deriv (circle j) t

end Knot
