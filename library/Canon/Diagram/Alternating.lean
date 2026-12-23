/-
Alternating link diagrams.
-/
import Canon.Diagram.Basic

/-!
# Alternating diagrams

A link diagram is alternating when, along each of its components, overcrossings and
undercrossings are met in turn.

## Main definitions

* `Diagram.PD.IsAlternating`: the diagram is alternating.
-/

namespace Diagram

namespace PD

/-- A diagram is alternating when, travelling along any of its components, one passes
alternately over and under at the successive crossings.  An arc leaves a crossing at one of its
ends and reaches the next crossing at the other, so the condition is that no arc joins two ends
on overcrossing strands or two ends on undercrossing strands: each arc has one end on the
overcrossing strand of a crossing and the other end on the undercrossing strand of a crossing.

See more: cdm-vassiliev-book p.22
See more: purcell-hyperbolic-knot-theory p.25
Convention: the condition is imposed along every component of a link diagram, so a diagram without crossings is alternating. -/
def IsAlternating (D : PD) : Prop :=
  ∀ d : D.Dart, D.isOver (D.edge d) = !D.isOver d

instance (D : PD) : Decidable D.IsAlternating := by
  unfold IsAlternating; infer_instance

end PD

end Diagram
