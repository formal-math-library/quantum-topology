/-
Green's formula on a strip for functions which are holomorphic inside.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.PlaneDensity
import Mathlib.Analysis.Complex.Hadamard

/-!
# Green's formula on a strip

For a function that is holomorphic inside the strip `0 ≤ re ζ ≤ 1` and continuous up to the edges,
the pairing with the Cauchy-Riemann operator is given by integrals over the edges.

## Main result

* `FloerAnalysis.GenericCurves.integral_re_mul_dbar`
-/

open Complex MeasureTheory Metric Set Topology
open Complex.HadamardThreeLines (verticalStrip verticalClosedStrip)
open scoped ContDiff Interval

noncomputable section

namespace FloerAnalysis.GenericCurves

/-- The integral over a strip of a function that vanishes far away. -/
private theorem setIntegral_strip_eq {F : ℂ → ℂ} (hF : IntegrableOn F (verticalClosedStrip 0 1))
    {T : ℝ} (h0 : ∀ ζ : ℂ, T ≤ |ζ.im| → F ζ = 0) :
    ∫ ζ in verticalClosedStrip 0 1, F ζ =
      ∫ x in (0 : ℝ)..1, ∫ y in (-T)..T, F (x + y * I) := by
  have h1 : measurableEquivRealProd.symm ⁻¹' verticalClosedStrip 0 1 = Icc (0 : ℝ) 1 ×ˢ univ := by
    ext p
    simp [verticalClosedStrip, measurableEquivRealProd]
  have h2 := volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb
    measurableEquivRealProd.symm.measurableEmbedding F (verticalClosedStrip 0 1)
  have h3 := (volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage
    measurableEquivRealProd.symm.measurableEmbedding).2 hF
  rw [h1] at h2 h3
  rw [← h2, Measure.volume_eq_prod,
    setIntegral_prod (fun p => F (measurableEquivRealProd.symm p)) h3, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  simp only [Measure.restrict_univ]
  rw [intervalIntegral.integral_eq_integral_of_support_subset fun y hy => ?_]
  · exact integral_congr_ae (.of_forall fun y => congrArg F (mk_eq_add_mul_I x y))
  · by_contra h
    refine hy (h0 _ ?_)
    have h4 : (x + y * I : ℂ).im = y := by simp
    rw [h4, le_abs']
    rw [mem_Ioc, not_and_or, not_lt, not_le] at h
    exact h.imp id le_of_lt

/-- **Green's formula** for a function that is holomorphic inside the strip and continuous up to the
edges. -/
theorem integral_re_mul_dbar {O : Set ℂ} (hO : IsOpen O) {w : ℂ → ℂ}
    (hw : ContinuousOn w (O ∩ verticalClosedStrip 0 1))
    (hd : DifferentiableOn ℂ w (O ∩ verticalStrip 0 1)) {χ : ℂ → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) :
    ∫ ζ in verticalClosedStrip 0 1, (w ζ * (fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I)).re =
      (∫ t : ℝ, (w (1 + t * I) * χ (1 + t * I)).re) - ∫ t : ℝ, (w (t * I) * χ (t * I)).re := by
  have hfd := hχ.continuous_fderiv one_ne_zero
  have h1 : Continuous fun ζ => fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I :=
    (hfd.clm_apply continuous_const).add (continuous_const.mul (hfd.clm_apply continuous_const))
  have h2 : tsupport (fun ζ => fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I) ⊆ tsupport χ :=
    closure_minimal (fun z hz => by_contra fun h => hz (by
      simp [fderiv_of_notMem_tsupport ℝ h])) (isClosed_tsupport χ)
  have h3 : IntegrableOn (fun ζ => w ζ * (fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I))
      (verticalClosedStrip 0 1) := integrableOn_mul_test (isClosed_Icc.preimage continuous_re) hw
    ⟨_, h1, hc.of_isClosed_subset (isClosed_tsupport _) h2, h2.trans hs⟩
  obtain ⟨T, hT, hT'⟩ : ∃ T > 0, ∀ ζ ∈ tsupport χ, |ζ.im| < T := by
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball 0
    refine ⟨max R 1, by positivity, fun ζ hζ => (abs_im_le_norm ζ).trans_lt ?_⟩
    exact (mem_ball_zero_iff.1 (hR hζ)).trans_le (le_max_left _ _)
  have hout {ζ : ℂ} (hζ : T ≤ |ζ.im|) : χ ζ = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => (hT' ζ h).not_ge hζ
  have h4 : ContinuousOn (fun ζ => w ζ * χ ζ) (verticalClosedStrip 0 1) := fun ζ hζ => by
    by_cases h : ζ ∈ O
    · have h5 := hw ζ ⟨h, hζ⟩
      rw [inter_comm, continuousWithinAt_inter (hO.mem_nhds h)] at h5
      exact h5.mul hχ.continuous.continuousWithinAt
    · have h5 : (fun ζ => w ζ * χ ζ) =ᶠ[𝓝 ζ] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds fun h' => h (hs h')] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      exact (continuousAt_const.congr h5.symm).continuousWithinAt
  have h5 (ζ : ℂ) : I • (w ζ • fderiv ℝ χ ζ + χ ζ • (deriv w ζ • (1 : ℂ →L[ℝ] ℂ))) 1 -
      (w ζ • fderiv ℝ χ ζ + χ ζ • (deriv w ζ • (1 : ℂ →L[ℝ] ℂ))) I =
        I * (w ζ * (fderiv ℝ χ ζ 1 + I * fderiv ℝ χ ζ I)) := by
    simp
    linear_combination (-(w ζ * fderiv ℝ χ ζ I)) * I_sq
  have h6 : [[(0 : ℝ), 1]] ×ℂ [[-T, T]] ⊆ verticalClosedStrip 0 1 := fun ζ hζ => by
    have h7 := hζ.1
    rwa [mem_preimage, uIcc_of_le zero_le_one] at h7
  have h7 := integral_boundary_rect_of_hasFDerivAt_real_off_countable (fun ζ => w ζ * χ ζ)
    (fun ζ => w ζ • fderiv ℝ χ ζ + χ ζ • (deriv w ζ • (1 : ℂ →L[ℝ] ℂ))) ⟨0, -T⟩ ⟨1, T⟩ ∅
    countable_empty (h4.mono h6) (fun ζ hζ => by
      by_cases h : ζ ∈ O
      · have h8 : ζ ∈ verticalStrip 0 1 := by
          have h9 := hζ.1.1
          rwa [mem_preimage, min_eq_left zero_le_one, max_eq_right zero_le_one] at h9
        have h10 := (hd.differentiableAt ((hO.inter
          (isOpen_Ioo.preimage continuous_re)).mem_nhds ⟨h, h8⟩)).hasDerivAt.complexToReal_fderiv
        exact h10.mul (hχ.differentiable one_ne_zero ζ).hasFDerivAt
      · have h8 : ζ ∉ tsupport χ := fun h' => h (hs h')
        have h9 : w ζ • fderiv ℝ χ ζ + χ ζ • (deriv w ζ • (1 : ℂ →L[ℝ] ℂ)) = 0 := by
          simp [fderiv_of_notMem_tsupport ℝ h8, image_eq_zero_of_notMem_tsupport h8]
        rw [h9]
        refine (hasFDerivAt_const 0 ζ).congr_of_eventuallyEq ?_
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds h8] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero])
    (by
      simp only [h5]
      exact IntegrableOn.mono_set (h3.const_mul I) h6)
  simp only [h5] at h7
  have h8 {a : ℝ} (ha : |a| = T) : ∫ x in (0 : ℝ)..1, w (x + a * I) * χ (x + a * I) = 0 := by
    have h9 (x : ℝ) : χ (x + a * I) = 0 := hout (by simp [ha])
    simp [h9]
  have h9 {c : ℝ} (h : c ∈ Icc (0 : ℝ) 1) :
      Integrable (fun y : ℝ => w (c + y * I) * χ (c + y * I)) ∧
        ∫ y in (-T)..T, w (c + y * I) * χ (c + y * I) = ∫ y : ℝ, w (c + y * I) * χ (c + y * I) := by
    have h10 {y : ℝ} (hy : T ≤ |y|) : w (c + y * I) * χ (c + y * I) = 0 := by
      rw [hout (by simpa using hy), mul_zero]
    refine ⟨Continuous.integrable_of_hasCompactSupport (h4.comp_continuous (by fun_prop) fun y => by
      simpa [verticalClosedStrip] using h)
      (HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun y hy => h10 ?_),
      intervalIntegral.integral_eq_integral_of_support_subset fun y hy => ?_⟩
    · rw [mem_Icc, not_and_or, not_le, not_le] at hy
      exact le_abs'.2 (hy.imp le_of_lt le_of_lt)
    · by_contra h11
      rw [mem_Ioc, not_and_or, not_lt, not_le] at h11
      exact hy (h10 (le_abs'.2 (h11.imp id le_of_lt)))
  rw [← setIntegral_strip_eq (h3.const_mul I) fun ζ hζ => by
      rw [fderiv_of_notMem_tsupport ℝ fun h => (hT' ζ h).not_ge hζ]
      simp, integral_const_mul,
    h8 (by rw [abs_neg, abs_of_pos hT]), h8 (abs_of_pos hT), sub_self, zero_add, ← smul_sub,
    smul_eq_mul, (h9 (right_mem_Icc.2 zero_le_one)).2, (h9 (left_mem_Icc.2 zero_le_one)).2] at h7
  have h10 := congrArg re (mul_left_cancel₀ I_ne_zero h7)
  rw [sub_re] at h10
  have h11 := reCLM.integral_comp_comm h3
  have h12 := reCLM.integral_comp_comm (h9 (right_mem_Icc.2 zero_le_one)).1
  have h13 := reCLM.integral_comp_comm (h9 (left_mem_Icc.2 zero_le_one)).1
  simp only [reCLM_apply, ofReal_one, ofReal_zero, zero_add] at h10 h11 h12 h13
  rw [h11, h12, h13, h10]

end FloerAnalysis.GenericCurves
