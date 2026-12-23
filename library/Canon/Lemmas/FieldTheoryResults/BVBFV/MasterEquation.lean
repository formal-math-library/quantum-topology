/-
The master equation for states on spaces of residual fields.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.StateScaling
import Canon.Lemmas.FieldTheoryResults.BVBFV.Collapse.Operator
import Canon.Lemmas.FieldTheoryResults.BVBFV.State

/-!
# The master equation for states

A state is the Feynman series times a monomial in `ħ`, so one solves the modified quantum master
equation if and only if the other does.

## Main results

* `FieldTheoryResults.BVBFV.masterOperator_eq_zero_iff`
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W : ResidualSpace P} {ι : Type} [Fintype ι]
  [DecidableEq ι] {V : BFLikeTheory n P.M (1 : ι → ℤ)}

/-- **A state solves the master equation** if and only if the Feynman series does. -/
theorem masterOperator_eq_zero_iff {Ψ : List (W.fields ι).Point → StateRing} (h : W.IsState V Ψ) :
    W.masterOperator V Ψ = 0 ↔ _root_.BVBFV.masterOperator V.toInteraction W.gaugeData
      P.boundaryOrientation (W.state V.toInteraction) = 0 := by
  obtain ⟨z, e, hz, rfl⟩ := isState_iff.1 h
  have hF := Submodule.smul_mem _ (PowerSeries.C (hbarMonomial z e))
    (state_mem_formalFunctionals V.toInteraction W)
  have h' := (W.masterOperator_eq (V := V) (chi := fun r => (W.chi r).1)
    (chiDual := fun r => (W.chiDual r).1) hF.2.1).trans (StateScaling.masterOperator_smul _ _)
  refine (congrArg (· = 0) h').to_iff.trans ⟨fun h0 => ?_, fun h0 => ?_⟩
  · rw [← monomial_smul_cancel (Supplements.ResidualTorsion.ne_zero_of_isTorsionFactor hz) e
      (masterOperator _ _ _ _)]
    exact (congrArg _ h0).trans (smul_zero _)
  · exact (congrArg _ h0).trans (smul_zero _)

end FieldTheoryResults.BVBFV
