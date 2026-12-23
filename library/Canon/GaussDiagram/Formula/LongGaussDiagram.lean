import Canon.GaussDiagram.Formula.LongKnot
import Canon.GaussDiagram.Based

/-!
# The Gauss diagram of a long knot diagram

The Gauss diagram of a diagram of a long knot is drawn on the parameter line: each crossing gives
an arrow from the parameter of the overpassing point to the parameter of the underpassing point,
with the local writhe of the crossing as its sign.

## Main definitions

* `Knot.LongKnot.HasGaussDiagram`: the based Gauss diagram of a regular long knot.
-/

namespace Knot.LongKnot

/-- `G` is the Gauss diagram of the diagram of the long knot `K` seen from above: the projection
of `K` is regular, and the `2n` points of `G` can be placed at increasing parameters `θ` such
that the two points of each arrow lie over the same point of the plane, the head at the lower
point of `K` and the tail at the higher one, such that the sign of the arrow is `1` exactly when
the velocity of the lower branch points to the left of the velocity of the upper branch, and
such that every crossing parameter is one of the `θ i`.

See more: cdm-vassiliev-book p.34
Convention: the oriented line of the long knot is the circle cut at the basepoint; arrows run from overpass to underpass; a crossing is positive (sign `1`) when the turn by less than `π` from the upper to the lower direction is counterclockwise, as for `Diagram.PlaneDiagram.localWrithe`. -/
def HasGaussDiagram (K : LongKnot) (G : BasedGaussDiagram) : Prop :=
  K.IsRegular ∧ ∃ θ : Fin (2 * G.arrows) → ℝ, StrictMono θ ∧
    (∀ i, K.proj (θ i) = K.proj (θ (G.partner i)) ∧
      (G.isHead i = true ↔ K (θ i) 2 < K (θ (G.partner i)) 2)) ∧
    (∀ i, G.isHead i = true →
      (G.sign i = 1 ↔
        0 < Diagram.planeDet (deriv K.proj (θ (G.partner i))) (deriv K.proj (θ i)))) ∧
    ∀ s t, s ≠ t → K.proj s = K.proj t → ∃ i, θ i = s

end Knot.LongKnot
