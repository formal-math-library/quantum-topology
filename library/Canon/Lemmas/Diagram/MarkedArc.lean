/-
The ends of an arc of a marked diagram.
-/
import Canon.Diagram.Circle
import Canon.Lemmas.Diagram.PresentsComponents

/-!
# The ends of an arc of a marked diagram

The two ends of an arc are placed on the same curve of the plane diagram.
-/

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation}

/-- Two darts at the ends of one arc are placed on the same curve of the plane diagram. -/
theorem IsMarking.comp_eq_of_edgeOf_eq {D : PlaneDiagram k} {comp : P.Dart → Fin k}
    {par : P.Dart → ℝ} (h : P.IsMarking o D comp par) {d d' : P.Dart}
    (hd : P.edgeOf d' = P.edgeOf d) : comp d' = comp d := by
  have h1 : P.edgeSetoid d' d := Quotient.exact (Sum.inl_injective hd)
  rcases (P.edgeSetoid_iff d' d).1 h1 with rfl | rfl
  · rfl
  · exact (h.comp_edge d').symm

end PD

end Diagram
