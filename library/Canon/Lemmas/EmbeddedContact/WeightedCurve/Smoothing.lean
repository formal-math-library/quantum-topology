/-
Holomorphic curves, spread out, are thick curves.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FourForm
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Monotone
import Canon.Lemmas.MeasureTheory.SmoothTranslates
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FourForm.FourFormApply

/-!
# Smoothing holomorphic curves

A holomorphic curve is a closed current. Its convolution with a density is a closed two-form, which
is a thick curve.

## Main definitions

* `EmbeddedContact.spread`: the two-form.

## Main results

* `EmbeddedContact.IsHolomorphicCycle.extDeriv_spread`: the form is closed.
* `EmbeddedContact.exists_isThickCurve`: it is a thick curve.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff

noncomputable section

namespace EmbeddedContact

/-- Densities with support in small balls. -/
theorem exists_density : ∃ C, 0 < C ∧ ∀ ε > 0, ∃ ρ : ℂ × ℂ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧
    tsupport ρ ⊆ ball 0 ε ∧ ∫ x, ρ x = 1 ∧ ∀ x, ρ x ≤ C / ε ^ 4 := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hV : 0 < volume.real (closedBall (0 : ℂ × ℂ) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos _ _ one_pos).ne' measure_closedBall_lt_top.ne
  refine ⟨256 / volume.real (closedBall (0 : ℂ × ℂ) 1), by positivity, fun ε hε => ?_⟩
  let f : ContDiffBump (0 : ℂ × ℂ) := ⟨ε / 4, ε / 2, by positivity, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.nonneg_normed, ?_, f.integral_normed, fun x => ?_⟩
  · rw [f.tsupport_normed_eq]
    exact closedBall_subset_ball (half_lt_self hε)
  · refine (f.normed_le_div_measure_closedBall_rIn volume x).trans_eq ?_
    have h₁ : volume.real (closedBall (0 : ℂ × ℂ) f.rIn) =
        (ε / 4) ^ 4 * volume.real (closedBall (0 : ℂ × ℂ) 1) := by
      rw [Measure.addHaar_real_closedBall' _ _ (by positivity : 0 ≤ f.rIn)]
      simp only [f, Module.finrank_prod, Complex.finrank_real_complex]
    rw [h₁]
    field_simp
    norm_num

/-- The mass of a measure that is spread out. -/
theorem integral_spread {μ : Measure (ℂ × ℂ)} [IsFiniteMeasure μ] {ρ : ℂ × ℂ → ℝ} {ε : ℝ}
    (hρ : Continuous ρ) (h₀ : ∀ x, 0 ≤ ρ x) (hs : tsupport ρ ⊆ ball 0 ε) (h₁ : ∫ x, ρ x = 1)
    (p : ℂ × ℂ) (R : ℝ) :
    IntegrableOn (fun x => ∫ z, ρ (x - z) ∂μ) (ball p R) ∧
      ∫ x in ball p R, ∫ z, ρ (x - z) ∂μ ≤ μ.real univ ∧
      ∀ A, MeasurableSet A → (∀ z ∈ A, ball z ε ⊆ ball p R) →
        μ.real A ≤ ∫ x in ball p R, ∫ z, ρ (x - z) ∂μ := by
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have hc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) (hs.trans ball_subset_closedBall)
  obtain ⟨M, hM⟩ := hρ.bounded_above_of_compact_support hc
  have : IsFiniteMeasure ((volume : Measure (ℂ × ℂ)).restrict (ball p R)) :=
    ⟨by simpa using measure_ball_lt_top⟩
  have hi : Integrable (fun q : (ℂ × ℂ) × ℂ × ℂ => ρ (q.1 - q.2))
      ((volume.restrict (ball p R)).prod μ) :=
    Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) M (.of_forall fun q => hM _)
  have hi' (z : ℂ × ℂ) : Integrable fun x => ρ (x - z) :=
    (hρ.integrable_of_hasCompactSupport hc).comp_sub_right z
  have h₁' (z : ℂ × ℂ) : ∫ x, ρ (x - z) = 1 := by rw [integral_sub_right_eq_self ρ z, h₁]
  have hsw : ∫ x in ball p R, ∫ z, ρ (x - z) ∂μ = ∫ z, (∫ x in ball p R, ρ (x - z)) ∂μ :=
    integral_integral_swap (f := fun x z => ρ (x - z)) hi
  refine ⟨hi.integral_prod_left, ?_, fun A hA hAR => ?_⟩
  · rw [hsw]
    refine (integral_mono hi.integral_prod_right (integrable_const 1) fun z => ?_).trans_eq
      (by simp)
    exact (setIntegral_le_integral (hi' z) (.of_forall fun x => h₀ _)).trans_eq (h₁' z)
  · rw [hsw, ← integral_indicator_one hA]
    refine integral_mono ((integrable_const 1).indicator hA) hi.integral_prod_right fun z => ?_
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz, Pi.one_apply, ← h₁' z]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).ge
      refine image_eq_zero_of_notMem_tsupport fun h => hx (hAR z hz ?_)
      exact mem_ball_iff_norm.2 (mem_ball_zero_iff.1 (hs h))
    · rw [indicator_of_notMem hz]
      exact integral_nonneg fun x => h₀ _

variable {Ω : Type*} [MeasurableSpace Ω] {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K : ℝ}
  {U : Set (ℂ × ℂ)} {ν : Measure Ω} {y v : Ω → ℂ × ℂ} {ρ : ℂ × ℂ → ℝ} {ε : ℝ}

/-- The norm of the two-form of a plane. -/
theorem norm_planeForm_le (v w : ℂ × ℂ) : ‖planeForm v w‖ ≤ ‖fourForm‖ * (‖v‖ * ‖w‖) := by
  refine ((fourForm.curryLeft v).curryLeft.le_opNorm w).trans ?_
  rw [ContinuousAlternatingMap.norm_curryLeft, ← mul_assoc]
  gcongr
  refine (fourForm.curryLeft.le_opNorm v).trans_eq ?_
  rw [ContinuousAlternatingMap.norm_curryLeft]

/-- The determinant is linear in the last vector. -/
theorem exists_linear_eq_fourDet (a b c : ℂ × ℂ) :
    ∃ l : ℂ × ℂ →L[ℝ] ℝ, ∀ w, l w = fourDet a b c w :=
  ⟨LinearMap.toContinuousLinearMap
    { toFun := fourDet a b c
      map_add' := fun w w' => by
        simp only [fourDet_eq, Prod.fst_add, Prod.snd_add, add_re, add_im]
        ring
      map_smul' := fun r w => by
        simp only [fourDet_eq, Prod.smul_fst, Prod.smul_snd, real_smul, re_ofReal_mul,
          im_ofReal_mul, RingHom.id_apply, smul_eq_mul]
        ring }, fun _ => rfl⟩

variable (J ν y v ρ) in
/-- The current of a holomorphic cycle, spread out with the density `ρ`. -/
def spread (x : ℂ × ℂ) : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ :=
  ∫ t, ρ (x - y t) • planeForm (v t) (J (y t) (v t)) ∂ν

namespace IsHolomorphicCycle

/-- The two-forms of the tangent planes are integrable. -/
theorem integrable_planeForm (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) : Integrable (fun t => planeForm (v t) (J (y t) (v t))) ν := by
  refine h.integrable_of_norm_le hU hJ.continuousOn (F := fun _ v w => planeForm v w)
    (continuous_planeForm.comp continuous_snd) (C := ‖fourForm‖ * (9 / 8)) fun x hx v => ?_
  refine (norm_planeForm_le _ _).trans ?_
  have := hJ.norm_apply_le hx v
  calc _ ≤ ‖fourForm‖ * (‖v‖ * (9 / 8 * ‖v‖)) := by gcongr
    _ = _ := by ring

/-- The form that is spread out is smooth. -/
theorem contDiff_spread (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) :
    ContDiff ℝ ∞ (spread J ν y v ρ) :=
  contDiff_integral_translate (ContinuousLinearMap.lsmul ℝ ℝ) hρ hc
    h.aemeasurable_point.aestronglyMeasurable (h.integrable_planeForm hU hJ)

/-- The values of the form. -/
theorem spread_apply (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) (hρ : Continuous ρ) (hc : HasCompactSupport ρ)
    (x a b : ℂ × ℂ) :
    Integrable (fun t => ρ (x - y t) * fourDet a b (v t) (J (y t) (v t))) ν ∧
      spread J ν y v ρ x ![a, b] = ∫ t, ρ (x - y t) * fourDet a b (v t) (J (y t) (v t)) ∂ν := by
  have h₁ := integrable_translate (ContinuousLinearMap.lsmul ℝ ℝ) hρ hc
    h.aemeasurable_point.aestronglyMeasurable (h.integrable_planeForm hU hJ) x
  simp only [ContinuousLinearMap.lsmul_apply] at h₁
  let e := ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![a, b]
  have h₂ := e.integrable_comp h₁
  have h₃ := e.integral_comp_comm h₁
  simp only [e, map_smul, ContinuousAlternatingMap.apply_apply, planeForm_apply, smul_eq_mul]
    at h₂ h₃
  exact ⟨h₂, h₃.symm⟩

/-- The derivative of the form. -/
theorem fderiv_spread_apply (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (x a b c : ℂ × ℂ) :
    Integrable (fun t => fderiv ℝ ρ (x - y t) a * fourDet b c (v t) (J (y t) (v t))) ν ∧
      fderiv ℝ (spread J ν y v ρ) x a ![b, c] =
        ∫ t, fderiv ℝ ρ (x - y t) a * fourDet b c (v t) (J (y t) (v t)) ∂ν := by
  have h₁ := fderiv_integral_translate (ContinuousLinearMap.lsmul ℝ ℝ) (hρ.of_le (by simp)) hc
    h.aemeasurable_point.aestronglyMeasurable (h.integrable_planeForm hU hJ) x a
  simp only [ContinuousLinearMap.lsmul_apply] at h₁
  let e := ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![b, c]
  have h₂ := e.integrable_comp h₁.1
  have h₃ := e.integral_comp_comm h₁.1
  simp only [e, map_smul, ContinuousAlternatingMap.apply_apply, planeForm_apply, smul_eq_mul]
    at h₂ h₃
  refine ⟨h₂, ?_⟩
  rw [h₃, ← h₁.2]
  rfl

/-- The form is closed. -/
theorem extDeriv_spread (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) (hρ : ContDiff ℝ ∞ ρ) (hs : tsupport ρ ⊆ ball 0 ε) {x : ℂ × ℂ}
    (hx : closedBall x ε ⊆ U) : extDeriv (spread J ν y v ρ) x = 0 := by
  have hc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) (hs.trans ball_subset_closedBall)
  ext u
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, u = ![a, b, c] := ⟨u 0, u 1, u 2, by
    ext i : 1
    fin_cases i <;> rfl⟩
  have e₁ : Fin.removeNth 1 ![a, b, c] = ![a, c] := by
    ext i : 1
    fin_cases i <;> rfl
  have e₂ : Fin.removeNth 2 ![a, b, c] = ![a, b] := by
    ext i : 1
    fin_cases i <;> rfl
  have h₁ := h.fderiv_spread_apply hU hJ hρ hc x a b c
  have h₂ := h.fderiv_spread_apply hU hJ hρ hc x b a c
  have h₃ := h.fderiv_spread_apply hU hJ hρ hc x c a b
  -- Stokes' theorem
  obtain ⟨l, hl⟩ := exists_linear_eq_fourDet a b c
  have hρ' : ContDiff ℝ ∞ fun z => ρ (x - z) := hρ.comp (contDiff_const.sub contDiff_id)
  have hs' : tsupport (fun z => ρ (x - z)) ⊆ ball x ε := by
    refine (closure_minimal (t := (fun z => x - z) ⁻¹' tsupport ρ)
      (fun z hz => subset_tsupport ρ hz)
      ((isClosed_tsupport ρ).preimage (by fun_prop))).trans fun z hz => ?_
    exact mem_ball_iff_norm'.2 (mem_ball_zero_iff.1 (hs hz))
  have h₄ := h.integral_linear hU hρ' ((isCompact_closedBall x ε).of_isClosed_subset
    (isClosed_tsupport _) (hs'.trans ball_subset_closedBall))
    (hs'.trans (ball_subset_closedBall.trans hx)) l
  have hd (z w : ℂ × ℂ) : fderiv ℝ (fun z => ρ (x - z)) z w = -fderiv ℝ ρ (x - z) w := by
    have h₅ : HasFDerivAt (fun z => ρ (x - z)) _ z :=
      (hρ.differentiable (by simp) (x - z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_sub x)
    rw [h₅.fderiv]
    simp
  have h₅ := integral_add (h₁.1.sub h₂.1) h₃.1
  rw [integral_sub' h₁.1 h₂.1, ← h₁.2, ← h₂.2, ← h₃.2] at h₅
  have h₆ : fderiv ℝ (spread J ν y v ρ) x a ![b, c] - fderiv ℝ (spread J ν y v ρ) x b ![a, c] +
      fderiv ℝ (spread J ν y v ρ) x c ![a, b] = 0 := by
    rw [← h₅, ← neg_eq_zero, ← h₄, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t => ?_)
    have := five_vectors (fderiv ℝ ρ (x - y t)) a b c (v t) (J (y t) (v t))
    simp only [Pi.sub_apply, hl, hd]
    linarith
  simp only [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  simp [Fin.sum_univ_three, e₁, e₂]
  exact h₆

end IsHolomorphicCycle

/-- The area of a cycle as a measure. -/
theorem IsHolomorphicCycle.exists_areaMeasure (h : IsHolomorphicCycle J U ν y v) :
    ∃ μ : Measure (ℂ × ℂ), IsFiniteMeasure μ ∧
      (∀ g : ℂ × ℂ → ℝ, Measurable g → ∫ z, g z ∂μ = ∫ t, g (y t) * ‖v t‖ ^ 2 ∂ν) ∧
      ∀ A, MeasurableSet A → μ.real A = ∫ t in y ⁻¹' A, ‖v t‖ ^ 2 ∂ν := by
  have hv := h.aemeasurable_vector
  have hm : AEMeasurable (fun t => ENNReal.ofReal (‖v t‖ ^ 2)) ν :=
    (hv.norm.pow_const 2).ennreal_ofReal
  set ν' := ν.withDensity fun t => ENNReal.ofReal (‖v t‖ ^ 2) with hν'
  have hy : AEMeasurable y ν' := h.aemeasurable_point.mono_ac (withDensity_absolutelyContinuous _ _)
  have : IsFiniteMeasure ν' := isFiniteMeasure_withDensity_ofReal h.integrable.2
  have key (g : ℂ × ℂ → ℝ) (hg : Measurable g) :
      ∫ z, g z ∂ν'.map y = ∫ t, g (y t) * ‖v t‖ ^ 2 ∂ν := by
    rw [integral_map hy hg.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ hm (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (.of_forall fun t => ?_)
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, mul_comm]
  refine ⟨ν'.map y, inferInstance, key, fun A hA => ?_⟩
  rw [← integral_indicator_one hA, key _ (measurable_one.indicator hA),
    ← integral_indicator₀ (h.aemeasurable_point.nullMeasurable hA)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  by_cases ht : y t ∈ A <;> simp [ht]

/-- Lower bounds for integrals against a density. -/
theorem IsHolomorphicCycle.neg_mul_le_integral (h : IsHolomorphicCycle J U ν y v)
    (hρ : Continuous ρ) (h₀ : ∀ x, 0 ≤ ρ x) (hs : tsupport ρ ⊆ ball 0 ε)
    {x : ℂ × ℂ} {q : Ω → ℝ} {C : ℝ}
    (hi : Integrable (fun t => ρ (x - y t) * q t) ν)
    (hq : ∀ᵐ t ∂ν, y t ∈ ball x ε → -(C * ‖v t‖ ^ 2) ≤ q t) :
    -(C * ∫ t, ρ (x - y t) * ‖v t‖ ^ 2 ∂ν) ≤ ∫ t, ρ (x - y t) * q t ∂ν := by
  have hc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) (hs.trans ball_subset_closedBall)
  have hi' : Integrable (fun t => ρ (x - y t) * ‖v t‖ ^ 2) ν :=
    integrable_translate (ContinuousLinearMap.mul ℝ ℝ) hρ hc
      h.aemeasurable_point.aestronglyMeasurable h.integrable x
  rw [← integral_const_mul, ← integral_neg]
  refine integral_mono_ae (hi'.const_mul C).neg hi (hq.mono fun t ht => ?_)
  by_cases hx : y t ∈ ball x ε
  · have := mul_le_mul_of_nonneg_left (ht hx) (h₀ (x - y t))
    change -(C * (ρ (x - y t) * ‖v t‖ ^ 2)) ≤ ρ (x - y t) * q t
    linarith
  · have : ρ (x - y t) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
      hx (mem_ball_iff_norm'.2 (mem_ball_zero_iff.1 (hs h')))
    simp [this]

/-- The norm of the form that is spread out. -/
theorem IsHolomorphicCycle.norm_spread_le (h : IsHolomorphicCycle J U ν y v)
    (hJ : IsNearlyStandard J K U) (hρ : Continuous ρ) (h₀ : ∀ x, 0 ≤ ρ x)
    (hc : HasCompactSupport ρ) (x : ℂ × ℂ) : ‖spread J ν y v ρ x‖ ≤
      ‖fourForm‖ * (9 / 8) * ∫ t, ρ (x - y t) * ‖v t‖ ^ 2 ∂ν := by
  have hi : Integrable (fun t => ρ (x - y t) * ‖v t‖ ^ 2) ν :=
    integrable_translate (ContinuousLinearMap.mul ℝ ℝ) hρ hc
      h.aemeasurable_point.aestronglyMeasurable h.integrable x
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (h.ae_mem.mono fun t ht => ?_)
  rw [norm_smul, Real.norm_of_nonneg (h₀ _)]
  have h₁ := norm_planeForm_le (v t) (J (y t) (v t))
  have h₂ := hJ.norm_apply_le ht (v t)
  calc _ ≤ ρ (x - y t) * (‖fourForm‖ * (‖v t‖ * (9 / 8 * ‖v t‖))) := by
        refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (h₀ _)
        gcongr
    _ = _ := by ring

/-- The norm of the form that is spread out, from below. -/
theorem IsHolomorphicCycle.le_norm_spread (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) (hρ : Continuous ρ) (h₀ : ∀ x, 0 ≤ ρ x)
    (hc : HasCompactSupport ρ) (x : ℂ × ℂ) :
    ∫ t, ρ (x - y t) * ‖v t‖ ^ 2 ∂ν ≤ 4 * ‖spread J ν y v ρ x‖ := by
  have hi : Integrable (fun t => ρ (x - y t) * ‖v t‖ ^ 2) ν :=
    integrable_translate (ContinuousLinearMap.mul ℝ ℝ) hρ hc
      h.aemeasurable_point.aestronglyMeasurable h.integrable x
  have h₁ := h.spread_apply hU hJ hρ hc x (1, 0) (I, 0)
  have h₂ := h.spread_apply hU hJ hρ hc x (0, 1) (0, I)
  have hb (a b : ℂ × ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
      spread J ν y v ρ x ![a, b] ≤ ‖spread J ν y v ρ x‖ := by
    refine (le_abs_self _).trans (((spread J ν y v ρ x).le_opNorm ![a, b]).trans ?_)
    rw [Fin.prod_univ_two]
    exact mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ ha (norm_nonneg _) hb)
  have h₃ := integral_mono_ae hi ((h₁.1.add h₂.1).const_mul 2) (h.ae_mem.mono fun t ht => by
    have := mul_le_mul_of_nonneg_left (sq_norm_le_fourDet (hJ.norm_sub_smul_le _ ht) (v t))
      (h₀ (x - y t))
    change ρ (x - y t) * ‖v t‖ ^ 2 ≤ 2 * (ρ (x - y t) * _ + ρ (x - y t) * _)
    linarith)
  rw [integral_const_mul, integral_add' h₁.1 h₂.1, ← h₁.2, ← h₂.2] at h₃
  have h₄ := hb (1, 0) (I, 0) (by simp) (by simp)
  have h₅ := hb (0, 1) (0, I) (by simp) (by simp)
  linarith

/-- The structure changes little on the support of the density. -/
theorem IsNearlyStandard.norm_apply_sub_le (hJ : IsNearlyStandard J K U) {p q : ℂ × ℂ} (hp : p ∈ U)
    (hq : q ∈ U) (hpq : q ∈ ball p ε) (x : ℂ × ℂ) : ‖J p x - J q x‖ ≤ |K| * ε * ‖x‖ := by
  rw [← sub_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  gcongr
  refine (hJ.norm_sub_le p q hp hq).trans ?_
  have := (mem_ball_iff_norm'.1 hpq).le
  gcongr
  exact le_abs_self K

/-- The form that is spread out is nearly positive. -/
theorem IsHolomorphicCycle.neg_le_spread (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) (hρ : Continuous ρ) (h₀ : ∀ x, 0 ≤ ρ x)
    (hs : tsupport ρ ⊆ ball 0 ε) {C : ℝ} (hC : 0 < C)
    (hdet : ∀ a b v w, |fourDet a b v w| ≤ C * (‖a‖ * ‖b‖ * (‖v‖ * ‖w‖))) {p : ℂ × ℂ} (hp : p ∈ U)
    (x : ℂ × ℂ) : -(2 * C * |K| * ε * ‖x‖ ^ 2 * ∫ t, ρ (p - y t) * ‖v t‖ ^ 2 ∂ν) ≤
      spread J ν y v ρ p ![x, J p x] := by
  have hc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) (hs.trans ball_subset_closedBall)
  have i₁ := h.spread_apply hU hJ hρ hc p x (J p x)
  rw [i₁.2]
  refine h.neg_mul_le_integral hρ h₀ hs i₁.1 (h.ae_mem.mono fun t ht hpt => ?_)
  have i₂ := fourDet_nonneg (hJ.apply_apply _ ht) (hJ.norm_sub_smul_le _ ht) x (v t)
  have i₃ := neg_le_of_abs_le (hdet x (J p x - J (y t) x) (v t) (J (y t) (v t)))
  have i₄ : C * (‖x‖ * ‖J p x - J (y t) x‖ * (‖v t‖ * ‖J (y t) (v t)‖)) ≤
      C * (‖x‖ * (|K| * ε * ‖x‖) * (‖v t‖ * (2 * ‖v t‖))) := by
    have j₀ : 0 ≤ ε := dist_nonneg.trans (mem_ball.1 hpt).le
    have j₁ := hJ.norm_apply_sub_le hp ht hpt x
    have j₂ := (hJ.norm_apply_le ht (v t)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg (v t)) : _ ≤ 2 * ‖v t‖)
    gcongr
  have i₅ : fourDet x (J p x - J (y t) x) (v t) (J (y t) (v t)) =
      fourDet x (J p x) (v t) (J (y t) (v t)) - fourDet x (J (y t) x) (v t) (J (y t) (v t)) := by
    simp only [fourDet_eq, Prod.fst_sub, Prod.snd_sub, sub_re, sub_im]
    ring
  linarith

/-- The form that is spread out is nearly of type `(1, 1)`. -/
theorem IsHolomorphicCycle.abs_spread_sub_le (h : IsHolomorphicCycle J U ν y v) (hU : IsOpen U)
    (hJ : IsNearlyStandard J K U) (hρ : Continuous ρ) (h₀ : ∀ x, 0 ≤ ρ x)
    (hs : tsupport ρ ⊆ ball 0 ε) {C : ℝ} (hC : 0 < C)
    (hdet : ∀ a b v w, |fourDet a b v w| ≤ C * (‖a‖ * ‖b‖ * (‖v‖ * ‖w‖))) {p : ℂ × ℂ} (hp : p ∈ U)
    (x x' : ℂ × ℂ) : |spread J ν y v ρ p ![J p x, J p x'] - spread J ν y v ρ p ![x, x']| ≤
      4 * C * |K| * ε * (‖x‖ * ‖x'‖) * ∫ t, ρ (p - y t) * ‖v t‖ ^ 2 ∂ν := by
  have hc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) (hs.trans ball_subset_closedBall)
  have i₁ := h.spread_apply hU hJ hρ hc p (J p x) (J p x')
  have i₂ := h.spread_apply hU hJ hρ hc p x x'
  have i₃ := i₁.1.sub i₂.1
  have i₄ := integral_sub' i₁.1 i₂.1
  rw [← i₁.2, ← i₂.2] at i₄
  set q : Ω → ℝ := fun t => fourDet (J p x) (J p x') (v t) (J (y t) (v t)) -
    fourDet x x' (v t) (J (y t) (v t)) with hq
  have e : ((fun t => ρ (p - y t) * fourDet (J p x) (J p x') (v t) (J (y t) (v t))) -
      fun t => ρ (p - y t) * fourDet x x' (v t) (J (y t) (v t))) = fun t => ρ (p - y t) * q t := by
    funext t
    exact (mul_sub _ _ _).symm
  rw [e] at i₃ i₄
  have hqb : ∀ᵐ t ∂ν, y t ∈ ball p ε → |q t| ≤ 4 * C * |K| * ε * (‖x‖ * ‖x'‖) * ‖v t‖ ^ 2 := by
    filter_upwards [h.ae_mem] with t ht hpt
    have j₀ : 0 ≤ ε := dist_nonneg.trans (mem_ball.1 hpt).le
    have j₁ := hdet (J p x - J (y t) x) (J p x') (v t) (J (y t) (v t))
    have j₂ := hdet (J (y t) x) (J p x' - J (y t) x') (v t) (J (y t) (v t))
    have j₃ : q t = fourDet (J p x - J (y t) x) (J p x') (v t) (J (y t) (v t)) +
        fourDet (J (y t) x) (J p x' - J (y t) x') (v t) (J (y t) (v t)) := by
      change fourDet (J p x) (J p x') (v t) (J (y t) (v t)) -
        fourDet x x' (v t) (J (y t) (v t)) = _
      rw [← fourDet_apply_apply (hJ.apply_apply _ ht) (hJ.norm_sub_smul_le _ ht) x x' (v t)]
      simp only [fourDet_eq, Prod.fst_sub, Prod.snd_sub, sub_re, sub_im]
      ring
    have j₄ := hJ.norm_apply_le ht (v t)
    have j₅ := hJ.norm_apply_sub_le hp ht hpt x
    have j₆ := hJ.norm_apply_sub_le hp ht hpt x'
    have j₇ := hJ.norm_apply_le hp x'
    have j₈ := hJ.norm_apply_le ht x
    rw [j₃]
    refine (abs_add_le _ _).trans ((add_le_add j₁ j₂).trans ?_)
    calc _ ≤ C * (|K| * ε * ‖x‖ * (9 / 8 * ‖x'‖) * (‖v t‖ * (9 / 8 * ‖v t‖))) +
          C * (9 / 8 * ‖x‖ * (|K| * ε * ‖x'‖) * (‖v t‖ * (9 / 8 * ‖v t‖))) := by gcongr
      _ = 81 / 32 * (C * |K| * ε * (‖x‖ * ‖x'‖) * ‖v t‖ ^ 2) := by ring
      _ ≤ 4 * (C * |K| * ε * (‖x‖ * ‖x'‖) * ‖v t‖ ^ 2) := by
        gcongr
        norm_num
      _ = _ := by ring
  have k₁ := h.neg_mul_le_integral hρ h₀ hs i₃ (hqb.mono fun t ht hpt => neg_le_of_abs_le (ht hpt))
  have k₂ := h.neg_mul_le_integral hρ h₀ hs (q := fun t => -q t)
    (i₃.neg.congr (.of_forall fun t => (mul_neg _ _).symm)) (hqb.mono fun t ht hpt =>
      neg_le_neg (le_of_abs_le (ht hpt)))
  simp only [mul_neg, integral_neg] at k₂
  beta_reduce at i₄
  rw [i₄] at k₁ k₂
  exact abs_le.2 ⟨k₁, by linarith⟩

/-- **Smoothing**: a holomorphic curve is the limit of thick curves. -/
theorem exists_isThickCurve (K : ℝ) : ∃ C, 0 < C ∧ ∀ (Ω : Type) [MeasurableSpace Ω]
    (J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ) (S : Set (ℂ × ℂ)) (ν : Measure Ω) (y v : Ω → ℂ × ℂ)
    (c : (ℂ → ℂ × ℂ) → ℤ), IsNearlyStandard J K (ball 0 2) →
    IsBoxCurve J K (ball 0 2) S ν y v c → ∀ ε, 0 < ε → ε ≤ C⁻¹ → ∃ τ,
      IsThickCurve J C ε (ball 0 1) {p | ∃ q ∈ S, dist p q < ε} τ ∧ ∫ p in ball 0 1, ‖τ p‖ ≤ C ∧
      ∀ D : ℂ → ℂ × ℂ, ContDiff ℝ ∞ D → MapsTo D (closedBall 0 1) (ball 0 1) →
        (∀ z, ‖z‖ = 1 → ∀ q ∈ S, ε ≤ dist (D z) q) →
          ∫ z in ball 0 1, τ (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = c D := by
  obtain ⟨C₁, hC₁, hmon⟩ := exists_area_div_sq_le K
  obtain ⟨C₂, hC₂, hdet⟩ := exists_abs_fourDet_le
  obtain ⟨C₃, hC₃, hden⟩ := exists_density
  obtain ⟨t₀, ht₀, ht₁, ht₂⟩ : ∃ t₀, 0 < t₀ ∧ t₀ ≤ C₁⁻¹ ∧ t₀ ≤ 1 / 4 :=
    ⟨min C₁⁻¹ (1 / 4), by positivity, min_le_left _ _, min_le_right _ _⟩
  set M := C₃ * (C₁ * |K| / t₀ ^ 2) with hM
  have hM₀ : 0 ≤ M := by positivity
  set F := ‖fourForm‖ * (9 / 8) with hF
  have hF₀ : 0 ≤ F := by positivity
  set C := 4 + t₀⁻¹ + F * M + F * |K| + 4 * C₂ * |K| * M + 64 * |K| * C₁ with hC
  have hCp : 0 < C := by positivity
  refine ⟨C, hCp, fun Ω _ J S ν y v c hJ h ε hε hεC => ?_⟩
  have hεt : ε ≤ t₀ := by
    refine hεC.trans (inv_le_of_inv_le₀ ht₀ ?_)
    have : 0 ≤ 4 + F * M + F * |K| + 4 * C₂ * |K| * M + 64 * |K| * C₁ := by positivity
    linarith
  obtain ⟨ρ, hρ, h₀, hs, h₁, hρC⟩ := hden ε hε
  have hc : HasCompactSupport ρ := (isCompact_closedBall 0 ε).of_isClosed_subset
    (isClosed_tsupport ρ) (hs.trans ball_subset_closedBall)
  have hU : IsOpen (ball (0 : ℂ × ℂ) 2) := isOpen_ball
  have hy := h.toIsHolomorphicCycle
  obtain ⟨μ, hμ, hμg, hμA⟩ := hy.exists_areaMeasure
  have hμK : μ.real univ ≤ |K| := by
    rw [hμA univ MeasurableSet.univ, preimage_univ, setIntegral_univ]
    exact h.integral_le.trans (le_abs_self K)
  have hm (x : ℂ × ℂ) : ∫ t, ρ (x - y t) * ‖v t‖ ^ 2 ∂ν = ∫ z, ρ (x - z) ∂μ :=
    (hμg (fun z => ρ (x - z))
      (hρ.continuous.comp (continuous_const.sub continuous_id)).measurable).symm
  have hball {x : ℂ × ℂ} (hx : x ∈ ball 0 1) {r : ℝ} (hr : r ≤ 1) : closedBall x r ⊆ ball 0 2 :=
    fun z hz => by
      rw [mem_ball_zero_iff] at hx ⊢
      have := norm_le_norm_sub_add z x
      have := mem_closedBall_iff_norm.1 hz
      linarith
  -- the mass near a point
  have hmM {x : ℂ × ℂ} (hx : x ∈ ball 0 1) : ∫ t, ρ (x - y t) * ‖v t‖ ^ 2 ∂ν ≤ M / ε ^ 2 := by
    have i₁ := hmon Ω J _ ν y v hU hJ hy x ε t₀ hε hεt ht₁ (hball hx (by linarith))
    rw [← hμA _ measurableSet_ball, ← hμA _ measurableSet_ball, div_le_iff₀ (by positivity)] at i₁
    have i₂ : ∫ z, ρ (x - z) ∂μ ≤ C₃ / ε ^ 4 * μ.real (ball x ε) := by
      rw [← integral_indicator_one measurableSet_ball, ← integral_const_mul]
      refine integral_mono_of_nonneg (.of_forall fun z => h₀ _)
        (((integrable_const 1).indicator measurableSet_ball).const_mul _) (.of_forall fun z => ?_)
      by_cases hz : z ∈ ball x ε
      · simpa [indicator_of_mem hz] using hρC (x - z)
      · have : ρ (x - z) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
          hz (mem_ball_iff_norm'.2 (mem_ball_zero_iff.1 (hs h')))
        simp [this, indicator_of_notMem hz]
    have i₃ : μ.real (ball x (2 * t₀)) ≤ |K| := (measureReal_mono (subset_univ _)).trans hμK
    rw [hm]
    calc _ ≤ C₃ / ε ^ 4 * (C₁ * |K| / t₀ ^ 2 * ε ^ 2) := by
          refine i₂.trans ?_
          gcongr
          exact i₁.trans (by gcongr)
      _ = _ := by
          rw [hM]
          field_simp
  set τ := spread J ν y v ρ with hτ
  have hm₀ (x : ℂ × ℂ) : 0 ≤ ∫ t, ρ (x - y t) * ‖v t‖ ^ 2 ∂ν :=
    integral_nonneg fun t => mul_nonneg (h₀ _) (sq_nonneg _)
  -- the discs
  have disc (D : ℂ → ℂ × ℂ) (hD : ContDiff ℝ ∞ D) (hDU : MapsTo D (closedBall 0 1) (ball 0 1))
      (hDS : ∀ z, ‖z‖ = 1 → ∀ q ∈ S, ε ≤ dist (D z) q) :
      ∫ z in ball 0 1, τ (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = c D := by
    have := h.hasDiscIntegral D hD (fun z hz => ball_subset_ball one_le_two (hDU hz))
      (fun z hz hzS => (hDS z hz _ hzS).not_gt ((dist_self (D z)).trans_lt hε)) ρ ε hρ h₀ hs h₁
      (fun z hz => (ball_subset_closedBall).trans (hball (hDU (mem_closedBall_zero_iff.2 hz))
        (hεt.trans (ht₂.trans (by norm_num))))) fun z hz x hx => hDS z hz x hx.2
    rw [← this]
    exact integral_congr_ae (.of_forall fun z => (hy.spread_apply hU hJ hρ.continuous hc _ _ _).2)
  have hp2 {p : ℂ × ℂ} (hp : p ∈ ball 0 1) : p ∈ ball (0 : ℂ × ℂ) 2 :=
    ball_subset_ball one_le_two hp
  have hCb : 0 ≤ C₂ * |K| * M ∧ 4 * (C₂ * |K| * M) ≤ C := by
    have : 0 ≤ 4 + t₀⁻¹ + F * M + F * |K| + 64 * |K| * C₁ := by positivity
    exact ⟨by positivity, by linarith⟩
  refine ⟨τ, ⟨(hy.contDiff_spread hU hJ hρ hc).contDiffOn, fun p hp => ?_, fun p hp hpZ => ?_,
    fun p hp => ?_, fun p hp x => ?_, fun p hp x x' => ?_, fun p hp hpU => ?_,
    fun p L hL hLZ => ?_⟩, ?_, disc⟩
  · exact hy.extDeriv_spread hU hJ hρ hs (hball hp (hεt.trans (ht₂.trans (by norm_num))))
  · have i₁ := hy.norm_spread_le hJ hρ.continuous h₀ hc p
    rw [integral_eq_zero_of_ae, mul_zero] at i₁
    · exact norm_le_zero_iff.1 i₁
    · filter_upwards [h.ae_mem_support] with t ht
      have : ρ (p - y t) = 0 := image_eq_zero_of_notMem_tsupport fun h' =>
        hpZ ⟨y t, ht, by rw [dist_eq_norm]; exact mem_ball_zero_iff.1 (hs h')⟩
      simp [this]
  · refine (hy.norm_spread_le hJ hρ.continuous h₀ hc p).trans ?_
    calc _ ≤ F * (M / ε ^ 2) := mul_le_mul_of_nonneg_left (hmM hp) hF₀
      _ = F * M / ε ^ 2 := by ring
      _ ≤ _ := by
        have : 0 ≤ 4 + t₀⁻¹ + F * |K| + 4 * C₂ * |K| * M + 64 * |K| * C₁ := by positivity
        gcongr
        linarith
  · refine le_trans (neg_le_neg ?_) (hy.neg_le_spread hU hJ hρ.continuous h₀ hs hC₂ hdet (hp2 hp) x)
    calc _ ≤ 2 * C₂ * |K| * ε * ‖x‖ ^ 2 * (M / ε ^ 2) :=
          mul_le_mul_of_nonneg_left (hmM hp) (by positivity)
      _ = 2 * (C₂ * |K| * M) / ε * ‖x‖ ^ 2 := by field_simp
      _ ≤ _ := by
        gcongr
        linarith [hCb.1, hCb.2]
  · refine (hy.abs_spread_sub_le hU hJ hρ.continuous h₀ hs hC₂ hdet (hp2 hp) x x').trans ?_
    calc _ ≤ 4 * C₂ * |K| * ε * (‖x‖ * ‖x'‖) * (M / ε ^ 2) :=
          mul_le_mul_of_nonneg_left (hmM hp) (by positivity)
      _ = 4 * (C₂ * |K| * M) / ε * ‖x‖ * ‖x'‖ := by field_simp
      _ ≤ _ := by
        gcongr
        exact hCb.2
  · obtain ⟨q, hqS, hpq⟩ := hp
    have hC4 : 4 * ε ≤ C * ε := by
      have : 0 ≤ t₀⁻¹ + F * M + F * |K| + 4 * C₂ * |K| * M + 64 * |K| * C₁ := by positivity
      gcongr
      linarith
    have hq1 : q ∈ ball 0 1 := hpU (mem_closedBall'.2 (by linarith))
    obtain ⟨p', hp', hev⟩ := h.exists_le q (ε / 4) (ball_subset_ball one_le_two hq1) hqS
      (by positivity)
    have hd {z : ℂ × ℂ} (hz : z ∈ ball p' (ε / 2)) : ball z ε ⊆ ball p (C * ε) := fun x hx => by
      have i₁ := dist_triangle4 x z p' q
      have i₂ := dist_triangle x q p
      rw [mem_ball] at hx hz hp' ⊢
      rw [dist_comm] at hpq
      linarith
    have hp'1 : p' ∈ ball 0 1 := hpU (ball_subset_closedBall
      (hd (mem_ball_self (by positivity)) (mem_ball_self hε)))
    obtain ⟨s, hs₁, hs₂, hs₃⟩ :=
      (hev.and (Ioc_mem_nhdsGT (by positivity : (0 : ℝ) < ε / 4))).exists
    have i₁ := hmon Ω J _ ν y v hU hJ hy p' s (ε / 4) hs₂ hs₃ (by linarith)
      (hball hp'1 (by linarith))
    rw [← hμA _ measurableSet_ball] at hs₁
    rw [← hμA _ measurableSet_ball, ← hμA _ measurableSet_ball, (by ring : 2 * (ε / 4) = ε / 2),
      div_le_iff₀ (by positivity)] at i₁
    have i₂ := integral_spread (μ := μ) hρ.continuous h₀ hs h₁ p (C * ε)
    have i₃ := i₂.2.2 (ball p' (ε / 2)) measurableSet_ball fun z hz => hd hz
    have i₄ : ∫ x in ball p (C * ε), ∫ z, ρ (x - z) ∂μ ≤ 4 * ∫ x in ball p (C * ε), ‖τ x‖ := by
      rw [← integral_const_mul]
      refine integral_mono_ae i₂.1 ?_ (.of_forall fun x => ?_)
      · exact (((hy.contDiff_spread hU hJ hρ hc).continuous.norm.const_mul 4).continuousOn
          |>.integrableOn_compact (isCompact_closedBall p (C * ε))).mono_set ball_subset_closedBall
      · simp only [← hm]
        exact hy.le_norm_spread hU hJ hρ.continuous h₀ hc x
    have i₅ : s ^ 2 ≤ 64 * |K| * C₁ / ε ^ 2 * (∫ x in ball p (C * ε), ‖τ x‖) * s ^ 2 :=
      calc _ ≤ |K| * μ.real (ball p' s) := by
            refine hs₁.trans ?_
            gcongr
            exact le_abs_self K
        _ ≤ |K| * (C₁ * (4 * ∫ x in ball p (C * ε), ‖τ x‖) / (ε / 4) ^ 2 * s ^ 2) := by
            gcongr
            refine i₁.trans ?_
            gcongr
            exact i₃.trans i₄
        _ = _ := by
            field_simp
            ring
    have i₆ : 1 ≤ 64 * |K| * C₁ / ε ^ 2 * ∫ x in ball p (C * ε), ‖τ x‖ :=
      le_of_mul_le_mul_right (by rwa [one_mul]) (pow_pos hs₂ 2)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul] at i₆
    refine i₆.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => norm_nonneg _))
    have : 0 ≤ 4 + t₀⁻¹ + F * M + F * |K| + 4 * C₂ * |K| * M := by positivity
    exact le_add_of_nonneg_left this
  · obtain ⟨m, hm⟩ : ∃ m : ℤ, m = c fun z => p + L z := ⟨_, rfl⟩
    refine ⟨m, ?_⟩
    rw [hm, ← disc (fun z => p + L z) (by fun_prop)
      (fun z hz => hL z (mem_closedBall_zero_iff.1 hz)) fun z hz q hq => not_lt.1 fun hlt =>
        hLZ z hz ⟨q, hq, hlt⟩]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have : fderiv ℝ (fun z => p + L z) z = L := (L.hasFDerivAt.const_add p).fderiv
    simp only [this]
  · have i₁ := integral_spread (μ := μ) hρ.continuous h₀ hs h₁ 0 1
    calc _ ≤ ∫ x in ball 0 1, F * ∫ z, ρ (x - z) ∂μ := by
          refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (i₁.1.const_mul F)
            (.of_forall fun x => ?_)
          simp only [← hm]
          exact hy.norm_spread_le hJ hρ.continuous h₀ hc x
      _ ≤ F * |K| := by
          rw [integral_const_mul]
          gcongr
          exact i₁.2.1.trans hμK
      _ ≤ _ := by
        have : 0 ≤ 4 + t₀⁻¹ + F * M + 4 * C₂ * |K| * M + 64 * |K| * C₁ := by positivity
        linarith

end EmbeddedContact
