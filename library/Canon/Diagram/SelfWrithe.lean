/-
The writhe of a single component of a plane diagram: its blackboard framing.
-/
import Canon.Diagram.Plane

/-!
# The self-writhe of a component of a plane diagram

A plane diagram of a link gives every component its blackboard framing, the framing by a normal
vector field parallel to the plane.  The integer (the self-linking number) of this framing is the
writhe of the component alone: the number of positive crossings of the component with itself minus
the number of negative ones.  The crossings of the component with other components do not count.

## Main definitions

* `Diagram.PlaneDiagram.selfWrithe D i`: the writhe of the component `i` of the diagram `D`.
-/

namespace Diagram

namespace PlaneDiagram

variable {n : ℕ}

/-- The self-writhe of the component `i` of a plane diagram `D`: the sum of the local writhes of
the crossings at which the component `i` meets itself, that is the number of positive such
crossings minus the number of negative ones.  It is the integer of the blackboard framing of the
component: the linking number of the component with its parallel pushed off inside the plane of
the diagram.

Only the crossings of the component `i` with itself count; their signs are those of
`Diagram.PlaneDiagram.localWrithe` (right-handed is positive), and they are the same for either
direction of the component.  A diagram has finitely many crossings, so the sum is finite: the
value `0` of an infinite `finsum` never occurs. -/
noncomputable def selfWrithe (D : PlaneDiagram n) (i : Fin n) : ℤ :=
  ∑ᶠ p ∈ {p | ∃ s t, D i s = p ∧ D i t = p ∧ ¬ SameParam i i s t}, D.localWrithe p

end PlaneDiagram

end Diagram
