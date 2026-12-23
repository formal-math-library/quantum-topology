/-
Definitions and first lemmas: the linearised Reeb flow in a contact tube.
-/
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.Flat.ReebVector

/-!
# The linearised Reeb flow in a contact tube: definitions and first lemmas
-/

open Complex Filter Manifold3 Topology
open scoped ContDiff Manifold RealInnerProductSpace

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi
  NormedShortcuts.piLp

noncomputable section

namespace EmbeddedContact.Flat

variable {H : ℝ × ℂ → ℝ}

/-- The Reeb field in a contact tube. -/
def reebField (H : ℝ × ℂ → ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (1 - H p + ⟪p.2, gradient (fun w => H (p.1, w)) p.2⟫ / 2)⁻¹ •
    (1, I * gradient (fun w => H (p.1, w)) p.2)

end EmbeddedContact.Flat
