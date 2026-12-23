/-
Weak derivatives on discs of the complex plane as weak partial derivatives.
-/
import Canon.FloerAnalysis.SobolevStrip
import Canon.Lemmas.EmbeddedContact.ManyValued.WeakDerivative

/-!
# Weak partial derivatives

The weak derivatives of functions on discs of `ℂ` are weak partial derivatives in `ℝ × ℝ`.

## Main results

* `EmbeddedContact.IsWeakDeriv.hasWeakPartial`: this statement.
-/

open Complex MeasureTheory Metric Set
open FloerAnalysis
open scoped ContDiff ENNReal

noncomputable section

namespace EmbeddedContact

namespace IsWeakDeriv

variable {ρ : ℝ} {v : ℂ} {u p : ℂ → ℂ}

private theorem measurePreserving_symm :
    MeasurePreserving equivRealProdCLM.symm (volume : Measure (ℝ × ℝ)) volume :=
  volume_preserving_equiv_real_prod.symm

/-- Square integrability in real coordinates. -/
theorem memLp_symm (h : IsWeakDeriv ρ v u p) {K : Set (ℝ × ℝ)}
    (hK : K ⊆ equivRealProdCLM.symm ⁻¹' ball 0 ρ) :
    MemLp (fun x => p (equivRealProdCLM.symm x)) 2 (volume.restrict K) :=
  (h.memLp.comp_measurePreserving (measurePreserving_symm.restrict_preimage
    measurableSet_ball)).mono_measure (Measure.restrict_mono hK le_rfl)

/-- Weak derivatives in real coordinates. -/
theorem hasWeakPartial (h : IsWeakDeriv ρ v u p) :
    HasWeakPartial (equivRealProdCLM.symm ⁻¹' ball 0 ρ) (equivRealProdCLM v)
      (fun x => u (equivRealProdCLM.symm x)) fun x => p (equivRealProdCLM.symm x) := by
  set e := equivRealProdCLM
  intro w hw hc hs
  rw [(isOpen_ball.preimage e.symm.continuous).interior_eq] at hs
  set φ : ℂ → ℂ := fun z => (w (e z) : ℂ)
  have hφ : ContDiff ℝ ∞ φ := ofRealCLM.contDiff.comp (hw.comp e.contDiff)
  have hφc : HasCompactSupport φ := (hc.comp_homeomorph e.toHomeomorph).comp_left ofReal_zero
  have hφs : tsupport φ ⊆ ball 0 ρ := by
    refine (closure_minimal (fun z hz => ?_) ((isClosed_tsupport w).preimage e.continuous)).trans
      (fun z (hz : e z ∈ tsupport w) => by simpa using hs hz)
    exact subset_tsupport _ fun h0 => hz (by simp only [φ, h0, ofReal_zero])
  have hd : ∀ z, fderiv ℝ φ z v = fderiv ℝ w (e z) (e v) := fun z => by
    have h1 : HasFDerivAt φ _ z := ofRealCLM.hasFDerivAt.comp z
      ((hw.differentiable (by simp) (e z)).hasFDerivAt.comp z e.hasFDerivAt)
    rw [h1.fderiv]
    simp
  have h0 := h.integral_eq φ hφ hφc hφs
  have i1 := h.integrable_mul_fderiv hφ hφc hφs
  have i2 := integrable_mul h.memLp hφ.continuous hφc hφs
  have e1 : (fun x => fderiv ℝ w x (e v) • u (e.symm x)) =
      (fun z => u z * fderiv ℝ φ z v) ∘ e.symm := funext fun x => by
    simp [hd, mul_comm]
  have e2 : (fun x => w x • p (e.symm x)) = (fun z => p z * φ z) ∘ e.symm := funext fun x => by
    simp [φ, mul_comm]
  have hm : MeasurableEmbedding e.symm := e.symm.toHomeomorph.measurableEmbedding
  refine ⟨?_, ?_, ?_⟩
  · rw [e2]
    exact (measurePreserving_symm.integrable_comp_of_integrable i2).integrableOn
  · rw [e1]
    exact (measurePreserving_symm.integrable_comp_of_integrable i1).integrableOn
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_, e1, e2]
    · exact (measurePreserving_symm.integral_comp hm _).trans ((neg_eq_iff_eq_neg.2 h0).symm.trans
        (congrArg Neg.neg (measurePreserving_symm.integral_comp hm _).symm))
    · rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hs h), zero_apply, zero_smul]
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), zero_smul]

end IsWeakDeriv

end EmbeddedContact
