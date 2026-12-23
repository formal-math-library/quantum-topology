import Canon.CobordismProgram.Noncompact.Proofs.Oriented.FrameTurn
import Canon.CobordismProgram.Noncompact.Proofs.Oriented.UpperLocality
import Canon.CobordismProgram.Noncompact.Proofs.StructureExcision.ForgetLabels

/-!
# Forgetting the labels of surfaces meeting their upper cuts

Meeting the upper cuts reads only the family, so forgetting a label in the plane, fixed by the
matrices, is a weak equivalence between the surfaces with classes meeting their upper cuts.

## Main definitions

* `CobordismProgram.Oriented.forgetUpper P`: forgetting the labels.

## Main results

* `CobordismProgram.Oriented.isWeakEquivalence_forgetUpper_app`.
-/

open CategoryTheory MonoidalCategory Opposite Set Canon Canon.Bordism HigherCat Topology
open CobordismLow
open CobordismProgram.Noncompact (upperSub)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Oriented

attribute [local instance] fixedLabelAction continuousSMul_fixedLabel

variable (P : Type) [TopologicalSpace P] [MulAction (Matrix.orthogonalGroup (Fin 2) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin 2) ℝ) P]

/-- Forgetting the labels of surfaces with classes meeting their upper cuts. -/
def forgetUpper :
    (upperSub (labelledClassType P (ℝ × ℝ))).toDiagram ⟶
      (upperSub (structureClassType 2 P)).toDiagram :=
  forgetSubMap (S := upperSub (labelledClassType P (ℝ × ℝ)))
    (T := upperSub (structureClassType 2 P)) fun _ hz ↦ hz

/-- **Forgetting the labels is a weak equivalence** on the surfaces meeting their upper cuts. -/
theorem isWeakEquivalence_forgetUpper_app (d : Local.Index 2) :
    HigherCat.IsWeakEquivalence ((forgetUpper P).app d) :=
  have hc : Continuous fun z : I × (ℝ × ℝ) ↦ (z.1 : ℝ) • z.2 := by fun_prop
  isWeakEquivalence_forgetSubMap_app (S := upperSub (labelledClassType P (ℝ × ℝ)))
    (T := upperSub (structureClassType 2 P)) (fun _ _ ↦ rfl) 0 ⟨_, hc⟩
    (fun l ↦ zero_smul ℝ l) (fun l ↦ one_smul ℝ l) (fun _ hz ↦ hz) (fun _ hz ↦ hz)
    (fun _ hz ↦ hz) d

end CobordismProgram.Oriented
