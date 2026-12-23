/-
The blackboard framing of a plane diagram.
-/
import Canon.Knot.Framed
import Canon.Diagram.Projection

/-!
# Blackboard framing

A plane diagram of a link determines a framing of the link it is a picture of: the field of
vectors that lie in the plane of the picture and are perpendicular to the link.  With this framing
a plane diagram presents a framed link.

## Main definitions

* `Diagram.PlaneDiagram.IsBlackboardProjectionOf D K`: the diagram `D` is the vertical projection
  of the framed link `K`, and the framing of `K` is the blackboard framing.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The plane diagram `D`, taken with its blackboard framing, is the picture of the framed link
`K` in `ℝ³`: the diagram `D` is the vertical projection of the link of `K`, and the framing of `K`
is the blackboard framing of this projection, that is, every vector `K.framing i t` of the field is
parallel to the plane of projection (its third coordinate is zero) and perpendicular to the
velocity of the link at the point where it is attached. Up to isotopy, the framed links with this
picture are the framed links with diagram `D` in which each component has as self-linking number the
number of the crossings of its curve with itself, counted with signs
(`Diagram.PlaneDiagram.exists_isotopicB_isBlackboardProjectionOf_iff`), and every framed knot has
such a picture (`Diagram.PlaneDiagram.exists_isBlackboardProjectionOf_isotopicB`). A plane diagram
is the picture of the framed links of exactly one isotopy class
(`Diagram.PlaneDiagram.exists_forall_isotopicB_iff`), so the choice between the two horizontal
directions does not matter.

See more: cdm-vassiliev-book p.32
See more: cdm-vassiliev-book p.33
Convention: the plane of projection is the plane of the first two coordinates, as for diagrams of links; both horizontal directions perpendicular to a component are allowed for its field, and they give isotopic framed links. -/
def IsBlackboardProjectionOf (D : PlaneDiagram n)
    (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  D.IsProjectionOf K.toLink ∧
    ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0

end PlaneDiagram

end Diagram
