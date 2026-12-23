import Canon.Diagram.PlaneMoves

/-!
# The tangency move of plane diagrams of links

`Diagram.PlaneDiagram.IsPlaneTangencyMove D D₁` says that the plane diagrams `D` and `D₁` of links
differ by the tangency move, the second Reidemeister move: they coincide outside a disc, in which
two arcs that do not meet in one of the diagrams are pushed across one another in the other, one
arc passing over the other at both of the two new crossings.
-/

namespace Diagram.PlaneDiagram

/-- The plane diagrams `D` and `D₁` differ by the tangency move (Reidemeister II move).  They
coincide outside a disc; inside the disc one of them has two arcs that do not meet, and in the
other the same two arcs are pushed across one another, one arc passing entirely over the other,
so that they meet in exactly two new crossings.  The move passes from either diagram to the
other.

Convention: a link diagram is a parametrized plane diagram with `n ≥ 0` numbered components, so the move keeps the directions and the numbering of the strands; the disc is a closed round disc, which meets both diagrams in the two arcs only.

See more: khovanov-functor-valued-tangles p.40
See more: khovanov-functor-valued-tangles p.29
See more: cdm-vassiliev-book p.21 -/
def IsPlaneTangencyMove {n : ℕ} (D D₁ : PlaneDiagram n) : Prop :=
  (∃ c r i j a b a' b' p q, AddsBigon D D₁ c r i j a b a' b' p q) ∨
    ∃ c r i j a b a' b' p q, AddsBigon D₁ D c r i j a b a' b' p q

end Diagram.PlaneDiagram
