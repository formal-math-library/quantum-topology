/-
Substitution with a factor whose power is dominated by the Jacobian.
-/
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Substitutions dominated by the Jacobian

An operator `η ↦ 1_A · M (η ∘ τ)` is bounded on `L^p` as soon as `‖M x‖^p` is at most a multiple
of the Jacobian of the injective map `τ`.  Neither the factor nor the Jacobian has to be bounded,
so this covers the weights at a puncture of a strip, where both blow up.

## Main results

* `FloerAnalysis.exists_continuousLinearMap_toLp`: a linear, bounded family of maps of class
  `L^p` as a bounded operator into the space of classes.
* `FloerAnalysis.exists_substitution_of_pow_le_det`: the operator.
-/

open MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

namespace FloerAnalysis

section Family

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Type*} [SeminormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- A family of maps of class `L^p` that is linear almost everywhere and bounded in norm is a
bounded operator into the space of classes. -/
theorem exists_continuousLinearMap_toLp (Φ : W → α → F) (hadd : ∀ x y, Φ (x + y) =ᵐ[μ] Φ x + Φ y)
    (hsmul : ∀ (r : ℝ) (x), Φ (r • x) =ᵐ[μ] r • Φ x) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ x, AEStronglyMeasurable (Φ x) μ)
    (hb : ∀ x, eLpNorm (Φ x) p μ ≤ ENNReal.ofReal (C * ‖x‖)) :
    ∃ T : W →L[ℝ] Lp F p μ, ∀ x, T x =ᵐ[μ] Φ x := by
  have h : ∀ x, MemLp (Φ x) p μ := fun x => ⟨hm x, (hb x).trans_lt ENNReal.ofReal_lt_top⟩
  let T : W →ₗ[ℝ] Lp F p μ :=
    { toFun := fun x => (h x).toLp _
      map_add' := fun x y => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (hadd x y)
      map_smul' := fun r x => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hsmul r x) }
  refine ⟨T.mkContinuous C fun x => ?_, fun x => (h x).coeFn_toLp⟩
  show ‖(h x).toLp _‖ ≤ _
  rw [Lp.norm_toLp]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb x)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Family

section Jacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {A B : Set E}
  {τ : E → E} {τ' : E → E →L[ℝ] E}

/-- Maps that agree almost everywhere on `B` agree almost everywhere after a substitution with
nonvanishing Jacobian that carries `A` into `B`. -/
theorem ae_eq_comp_of_det_ne_zero {β : Type*} (hA : MeasurableSet A)
    (hd : ∀ x ∈ A, HasFDerivWithinAt τ (τ' x) A x) (hi : InjOn τ A) (hAB : MapsTo τ A B)
    (hdet : ∀ x ∈ A, (τ' x).det ≠ 0) {f g : E → β} (h : f =ᵐ[μ.restrict B] g) :
    f ∘ τ =ᵐ[μ.restrict A] g ∘ τ := by
  have hm : AEMeasurable τ (μ.restrict A) :=
    (show ContinuousOn τ A from fun x hx => (hd x hx).continuousWithinAt).aemeasurable hA
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h0 : ∫⁻ x in τ '' A, N.indicator 1 x ∂μ = 0 := by
    refine le_antisymm ((lintegral_mono_set hAB.image_subset).trans ?_) bot_le
    rw [lintegral_indicator_one hNm, hN0]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA hd hi,
    lintegral_eq_zero_iff'] at h0
  · filter_upwards [h0, ae_restrict_mem hA] with x hx hxA
    by_contra hne
    have hxN : τ x ∈ N := hN hne
    simp [indicator_of_mem hxN, hdet x hxA] at hx
  · exact (aemeasurable_ofReal_abs_det_fderivWithin μ hA hd).mul
      ((measurable_one.indicator hNm).comp_aemeasurable hm)

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- **Substitution dominated by the Jacobian.**  If `τ : A → B` is injective with nonvanishing
Jacobian and `‖M x‖^p` is at most `C` times the Jacobian, then `η ↦ 1_A · M (η ∘ τ)` is a bounded
operator from `L^p` of `B` to `L^p` of any `S` that contains `A`. -/
theorem exists_substitution_of_pow_le_det {S : Set E} (hp : p ≠ ∞) (hA : MeasurableSet A)
    (hAS : A ⊆ S) (hd : ∀ x ∈ A, HasFDerivWithinAt τ (τ' x) A x) (hi : InjOn τ A)
    (hAB : MapsTo τ A B) (hdet : ∀ x ∈ A, (τ' x).det ≠ 0) {M : E → F →L[ℝ] G}
    (hM : AEStronglyMeasurable M (μ.restrict A)) {C : ℝ}
    (hb : ∀ x ∈ A, ‖M x‖ ^ p.toReal ≤ C * |(τ' x).det|) :
    ∃ T : Lp F p (μ.restrict B) →L[ℝ] Lp G p (μ.restrict S),
      ∀ η, T η =ᵐ[μ.restrict S] A.indicator fun x => M x (η (τ x)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hr : (μ.restrict S).restrict A = μ.restrict A := Measure.restrict_restrict_of_subset hAS
  have hmτ : AEMeasurable τ (μ.restrict A) :=
    (show ContinuousOn τ A from fun x hx => (hd x hx).continuousWithinAt).aemeasurable hA
  have hcongr : ∀ {f g : E → F}, f =ᵐ[μ.restrict B] g →
      (A.indicator fun x => M x (f (τ x))) =ᵐ[μ.restrict S]
        A.indicator fun x => M x (g (τ x)) := by
    intro f g h
    have h' := ae_eq_comp_of_det_ne_zero hA hd hi hAB hdet h
    rw [← hr, EventuallyEq, ae_restrict_iff' hA] at h'
    filter_upwards [h'] with x hx
    by_cases hxA : x ∈ A
    · simp only [indicator_of_mem hxA]
      exact congrArg (M x) (hx hxA)
    · simp [indicator_of_notMem hxA]
  refine exists_continuousLinearMap_toLp (fun η : Lp F p (μ.restrict B) =>
    A.indicator fun x => M x (η (τ x))) (fun η ζ => ?_) (fun r η => ?_)
    (C := max C 0 ^ p.toReal⁻¹) (Real.rpow_nonneg (le_max_right _ _) _)
    (fun η => ?_) (fun η => ?_)
  · refine (hcongr (Lp.coeFn_add η ζ)).trans (.of_forall fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  · refine (hcongr (Lp.coeFn_smul r η)).trans (.of_forall fun x => ?_)
    by_cases hx : x ∈ A <;> simp [hx]
  · obtain ⟨f, hf, hfe⟩ := Lp.aestronglyMeasurable η
    refine AEStronglyMeasurable.congr ?_ (hcongr hfe).symm
    rw [aestronglyMeasurable_indicator_iff hA, hr]
    exact (ContinuousLinearMap.id ℝ (F →L[ℝ] G)).aestronglyMeasurable_comp₂ hM
      (hf.aestronglyMeasurable.comp_aemeasurable hmτ)
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hA, hr,
      eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, one_div, ← ENNReal.le_rpow_inv_iff
        (by positivity), inv_inv, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp'.le,
      Real.mul_rpow (by positivity) (norm_nonneg _), Real.rpow_inv_rpow (le_max_right _ _) hp'.ne',
      ENNReal.ofReal_mul (le_max_right _ _), ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le,
      ofReal_norm, Lp.enorm_def]
    calc ∫⁻ x in A, ‖M x (η (τ x))‖ₑ ^ p.toReal ∂μ
        ≤ ∫⁻ x in A, ENNReal.ofReal (max C 0) *
            (ENNReal.ofReal |(τ' x).det| * ‖η (τ x)‖ₑ ^ p.toReal) ∂μ := by
          refine setLIntegral_mono' hA fun x hx => ?_
          rw [← mul_assoc, ← ENNReal.ofReal_mul (le_max_right _ _)]
          refine (ENNReal.rpow_le_rpow ((M x).le_opENorm _) hp'.le).trans ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp'.le]
          refine mul_le_mul_left ?_ _
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp'.le]
          exact ENNReal.ofReal_le_ofReal ((hb x hx).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      _ = ENNReal.ofReal (max C 0) * ∫⁻ y in τ '' A, ‖η y‖ₑ ^ p.toReal ∂μ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hA hd hi]
      _ ≤ ENNReal.ofReal (max C 0) * eLpNorm η p (μ.restrict B) ^ p.toReal := by
          refine mul_le_mul_right ((lintegral_mono_set hAB.image_subset).trans_eq ?_) _
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp, one_div,
            ENNReal.rpow_inv_rpow hp'.ne']

end Jacobian

end FloerAnalysis
