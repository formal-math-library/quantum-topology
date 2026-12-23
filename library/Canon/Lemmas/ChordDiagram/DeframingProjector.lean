/-
Part of the Canon library: the deframing projector on chord diagrams on a circle.
-/
import Canon.ChordDiagram.DeframingProjector
import Canon.Lemmas.ChordDiagram.Deframing

/-!
# The deframing projector

The deframing projector `ChordDiagram.deframingProjector` on the algebra of chord diagrams on a
circle is the deframing operator `ChordDiagram.deframe` on one circle; the facts about the
operator are carried over through this equality.
-/

noncomputable section

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- The deframing projector is the deframing operator on one circle. -/
theorem deframingProjector_eq_deframe : deframingProjector R = deframe R 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact (LinearMap.liftQOrZero_mk (OnCircles.fourTerm_le_ker_isolateSum (-1 : R)) y).symm

end ChordDiagram

end
