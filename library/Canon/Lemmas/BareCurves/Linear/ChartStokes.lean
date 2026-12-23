/-
Stokes' theorem in a chart of a surface with boundary.
-/
import Canon.Lemmas.BareCurves.Linear.ChartIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Stokes' theorem in a chart

The integral of the Cauchy-Riemann operator of a function with support in a chart has the real part
zero, if the function is real on the boundary.

## Main results

* `BareCurves.re_setIntegral_halfPlane_eq_zero`: the theorem in the half plane.
* `BareCurves.setIntegral_re_dbar_eq_zero`: the theorem in a chart.
-/

open Complex MeasureTheory Metric Set SkeinCount
open scoped ContDiff Interval Manifold Topology

noncomputable section

namespace BareCurves

/-- **Stokes' theorem in the half plane.** Let a function with compact support be real on the real
line. Then the integral of `∂ₛ f + i ∂ₜ f` over the half plane has the real part zero. -/
theorem re_setIntegral_halfPlane_eq_zero {f g : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (h0 : ∀ z ∉ K, f z = 0) (hf : ContinuousOn f {z | 0 ≤ z.im})
    (hr : ∀ z, z.im = 0 → (f z).im = 0)
    (hd : ∀ z, 0 < z.im → DifferentiableAt ℝ f z ∧ fderiv ℝ f z 1 + I * fderiv ℝ f z I = g z)
    (hg : IntegrableOn g {z | 0 ≤ z.im}) : (∫ z in {z | 0 ≤ z.im}, g z).re = 0 := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.exists_pos_norm_lt
  set H : Set ℂ := {z | 0 < z.im} with hH
  have hm : MeasurableSet H := measurableSet_lt measurable_const measurable_im
  have hHs : H ⊆ {z | 0 ≤ z.im} := fun z (hz : 0 < z.im) => hz.le
  have hHe : {z : ℂ | 0 ≤ z.im} =ᵐ[volume] H := by
    refine (ae_le_set.2 (measure_mono_null (t := (LinearMap.ker imLm : Set ℂ)) (fun z hz => ?_)
      (Measure.addHaar_submodule volume _ fun h => ?_))).antisymm (LE.le.eventuallyLE hHs)
    · exact le_antisymm (not_lt.1 hz.2) hz.1
    · have h1 : I ∈ LinearMap.ker imLm := h ▸ Submodule.mem_top
      exact one_ne_zero (h1 : I.im = 0)
  rw [setIntegral_congr_set hHe]
  set F : ℂ → ℂ := H.indicator g with hF
  have hout {z : ℂ} (hz : R ≤ ‖z‖) : f z = 0 ∧ F z = 0 := by
    have h1 : z ∉ K := fun h => (hKR z h).not_ge hz
    refine ⟨h0 z h1, ?_⟩
    by_cases h : z ∈ H
    · have h2 : f =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds h1] with w hw using h0 w hw
      rw [hF, indicator_of_mem h, ← (hd z h).2, h2.fderiv_eq]
      simp
    · exact indicator_of_notMem h g
  let f' : ℂ → ℂ →L[ℝ] ℂ := H.indicator (fderiv ℝ f)
  have hf' (z : ℂ) : I • f' z 1 - f' z I = I * F z := by
    by_cases h : z ∈ H
    · simp only [f', F]
      rw [indicator_of_mem h, indicator_of_mem h, ← (hd z h).2, smul_eq_mul]
      linear_combination (-fderiv ℝ f z I) * I_sq
    · simp only [f', F]
      rw [indicator_of_notMem h, indicator_of_notMem h]
      simp
  have hFi : Integrable F := (integrable_indicator_iff hm).2 (hg.mono_set hHs)
  have h1 := integral_boundary_rect_of_hasFDerivAt_real_off_countable f f' ⟨-R, 0⟩ ⟨R, R⟩ ∅
    countable_empty (hf.mono fun z hz => ?_) (fun z hz => ?_) ?_
  · simp only [hf'] at h1
    have h2 (x : ℝ) : f (x + R * I) = 0 := (hout (by
      have := abs_im_le_norm (x + R * I)
      simpa [abs_of_pos hR] using this)).1
    have h3 (y : ℝ) : f (R + y * I) = 0 := (hout (by
      have := abs_re_le_norm (R + y * I)
      simpa [abs_of_pos hR] using this)).1
    have h4 (y : ℝ) : f ((-R : ℝ) + y * I) = 0 := (hout (by
      have := abs_re_le_norm ((-R : ℝ) + y * I)
      simpa [abs_of_pos hR] using this)).1
    simp only [h2, h3, h4, intervalIntegral.integral_zero, smul_zero, sub_zero, add_zero] at h1
    have h5 : ∫ x in (-R)..R, ∫ y in (0 : ℝ)..R, I * F (x + y * I) = I * ∫ z in H, g z := by
      have h6 (x : ℝ) : ∫ y in (0 : ℝ)..R, I * F (x + y * I) = ∫ y : ℝ, I * F (x + y * I) := by
        refine intervalIntegral.integral_eq_integral_of_support_subset fun y hy => ?_
        have h7 : F (x + y * I) ≠ 0 := fun h => hy (by simp [h])
        refine ⟨?_, not_lt.1 fun h => h7 (hout (h.le.trans ?_)).2⟩
        · have h8 : (x + y * I : ℂ) ∈ H := by_contra fun h => h7 (indicator_of_notMem h g)
          simpa [hH] using h8
        · have := abs_im_le_norm (x + y * I)
          exact (le_abs_self y).trans (by simpa using this)
      simp only [h6]
      rw [intervalIntegral.integral_eq_integral_of_support_subset fun x hx => ?_,
        ← integral_indicator hm, ← integral_const_mul,
        ← volume_preserving_equiv_real_prod.symm.integral_comp
          measurableEquivRealProd.symm.measurableEmbedding, Measure.volume_eq_prod, integral_prod]
      · exact integral_congr_ae (.of_forall fun x => integral_congr_ae (.of_forall fun y =>
          congrArg (fun z => I * F z) (mk_eq_add_mul_I x y).symm))
      · exact (volume_preserving_equiv_real_prod.symm.integrable_comp_emb
          measurableEquivRealProd.symm.measurableEmbedding).2 (hFi.const_mul I)
      · by_contra h
        refine hx ?_
        have h7 (y : ℝ) : F (x + y * I) = 0 := (hout (z := x + y * I) (by
          have h8 : R ≤ |x| := by
            rw [mem_Ioc, not_and_or, not_lt, not_le] at h
            exact le_abs'.2 (h.imp id le_of_lt)
          have := abs_re_le_norm (x + y * I)
          exact h8.trans (by simpa using this))).2
        simp [h7]
    have h6 (x : ℝ) : f (x + (0 : ℝ) * I) = (f x).re := by
      rw [ofReal_zero, zero_mul, add_zero]
      exact ext rfl (hr x (ofReal_im x))
    simp only [h5, h6] at h1
    rw [intervalIntegral.integral_ofReal] at h1
    simpa using (congrArg im h1).symm
  · have h2 := hz.2
    rw [mem_preimage, uIcc_of_le hR.le] at h2
    exact h2.1
  · have h2 := hz.1.2
    rw [mem_preimage, min_eq_left hR.le] at h2
    have h3 : z ∈ H := h2.1
    simp only [f']
    rw [indicator_of_mem h3]
    exact (hd z h3).1.hasFDerivAt
  · simp only [hf']
    exact (hFi.const_mul I).integrableOn

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S]

omit [BorderedRiemannSurface S] in
private theorem chartCoord_chartPoint_eq {q : S} {z : ℂ}
    (hz : z ∈ planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target) :
    chartCoord q (chartPoint q z) = z := by
  rw [chartCoord, chartPoint, (extChartAt (𝓡∂ 2) q).right_inv hz, planeEquiv.apply_symm_apply]

omit [BorderedRiemannSurface S] in
private theorem mem_target {q : S} {z : ℂ}
    (hz : z ∈ BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q)) :
    z ∈ planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target :=
  interior_subset (s := (extChartAt (𝓡∂ 2) q).target) (chartPoint_mem hz)

/-- The derivative of a function in a chart. -/
private theorem hasFDerivAt_comp_chartPoint {q : S} {h : S → ℂ} {z : ℂ}
    (hh : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) h (chartPoint q z))
    (hz : z ∈ BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q)) :
    ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (fun z => h (chartPoint q z)) L z ∧
      L 1 = mvfderiv (𝓡∂ 2) h (chartPoint q z) (unitVector q (chartPoint q z)) ∧
      L I = mvfderiv (𝓡∂ 2) h (chartPoint q z) (turn (unitVector q (chartPoint q z))) := by
  have hps : chartPoint q z ∈ (extChartAt (𝓡∂ 2) q).source :=
    (extChartAt (𝓡∂ 2) q).map_target (interior_subset (chartPoint_mem hz))
  have h1 := ((contMDiffAt_chartPoint hz).mdifferentiableAt (by simp)).hasMFDerivAt
  set P : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (chartPoint q) z
  have h2 : (chartDeriv q (chartPoint q z)).comp P = ContinuousLinearMap.id ℝ ℂ := by
    have h3 : HasFDerivAt (fun w => chartCoord q (chartPoint q w))
        ((chartDeriv q (chartPoint q z)).comp P) z :=
      ((hasMFDerivAt_chartCoord hps).comp z h1).hasFDerivAt
    refine h3.unique ((hasFDerivAt_id z).congr_of_eventuallyEq ?_)
    filter_upwards [(BorderedRiemannSurface.isOpen_insideTarget _).mem_nhds hz] with w hw
    exact chartCoord_chartPoint_eq (mem_target hw)
  have h3 (v : ℂ) : chartDeriv q (chartPoint q z) (P v) = v :=
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h2
  refine ⟨(mvfderiv (𝓡∂ 2) h (chartPoint q z)).comp P, (hh.hasMFDerivAt.comp z h1).hasFDerivAt,
    congrArg (mvfderiv (𝓡∂ 2) h _) (chartDeriv_injective hps ?_),
    congrArg (mvfderiv (𝓡∂ 2) h _) (chartDeriv_injective hps ?_)⟩
  · exact (h3 1).trans (chartDeriv_unitVector hps).symm
  · exact (h3 I).trans (by rw [chartDeriv_turn hps, chartDeriv_unitVector hps, mul_one])

/-- **Stokes' theorem in a chart.** -/
theorem setIntegral_re_dbar_eq_zero [CompactSpace S] {q : S} {h g : S → ℂ}
    (hh : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ h) (hs : tsupport h ⊆ (extChartAt (𝓡∂ 2) q).source)
    (hb : ∀ p ∈ (𝓡∂ 2).boundary S, (h p).im = 0) (hg : Continuous g)
    (hgs : tsupport g ⊆ (extChartAt (𝓡∂ 2) q).source)
    (hgh : ∀ p ∈ (extChartAt (𝓡∂ 2) q).source, mvfderiv (𝓡∂ 2) h p (unitVector q p) +
      I * mvfderiv (𝓡∂ 2) h p (turn (unitVector q p)) = g p) :
    ∫ z in planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target, (g (chartPoint q z)).re = 0 := by
  set T := planeEquiv.symm ⁻¹' (extChartAt (𝓡∂ 2) q).target with hT
  have hTm : MeasurableSet T := (Manifold.measurableSet_extChartAt_target (𝓡∂ 2) q).preimage
    planeEquiv.symm.continuous.measurable
  have hT0 : T = {z | 0 ≤ z.im} ∩ chartRegion q := by
    ext z
    rw [hT, mem_preimage, extChartAt_target, range_modelWithCornersEuclideanHalfSpace,
      inter_comm {z : ℂ | 0 ≤ z.im}, chartRegion, mem_inter_iff, mem_inter_iff, mem_preimage,
      mem_preimage, ← ofComplex_planeEquiv, planeEquiv.apply_symm_apply]
    rfl
  have hTs : T ⊆ {z | 0 ≤ z.im} := hT0.subset.trans inter_subset_left
  have hgi := integrableOn_chartPoint hg hgs
  have hK : IsCompact (chartCoord q '' tsupport h) :=
    (isClosed_tsupport h).isCompact.image_of_continuousOn fun p hp =>
      (contMDiffAt_chartCoord (hs hp)).continuousAt.continuousWithinAt
  have hKT : chartCoord q '' tsupport h ⊆ T := by
    rintro _ ⟨p, hp, rfl⟩
    rw [hT, mem_preimage, chartCoord, planeEquiv.symm_apply_apply]
    exact (extChartAt (𝓡∂ 2) q).map_source (hs hp)
  set f : ℂ → ℂ := T.indicator fun z => h (chartPoint q z) with hf
  have h0 (z) (hz : z ∉ chartCoord q '' tsupport h) : f z = 0 := by
    by_cases hzT : z ∈ T
    · rw [hf, indicator_of_mem hzT]
      exact image_eq_zero_of_notMem_tsupport fun h => hz ⟨_, h, chartCoord_chartPoint_eq hzT⟩
    · exact indicator_of_notMem hzT _
  have h0' {z} (hz : z ∉ T) : f =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hz (hKT h)] with w hw using h0 w hw
  have h1 := re_setIntegral_halfPlane_eq_zero (g := T.indicator fun z => g (chartPoint q z)) hK h0
    (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) ?_
  · rw [setIntegral_indicator hTm, inter_eq_right.2 hTs] at h1
    exact (reCLM.integral_comp_comm hgi).trans h1
  · by_cases hzT : z ∈ T
    · have h2 : T ∈ 𝓝[{z | 0 ≤ z.im}] z := hT0 ▸ inter_mem_nhdsWithin _
        ((isOpen_chartRegion q).mem_nhds (hT0.subset hzT).2)
      have h3 : ContinuousOn (chartPoint q) T :=
        (continuousOn_extChartAt_symm q).comp planeEquiv.symm.continuous.continuousOn fun z hz => hz
      refine ((hh.continuous.comp_continuousOn h3 z hzT).mono_of_mem_nhdsWithin
        h2).congr_of_eventuallyEq ?_ (indicator_of_mem hzT _)
      filter_upwards [h2] with w hw using indicator_of_mem hw _
    · exact (continuousAt_const.congr (h0' hzT).symm).continuousWithinAt
  · by_cases hzT : z ∈ T
    · rw [hf, indicator_of_mem hzT]
      refine hb _ ?_
      rw [← ModelWithCorners.compl_interior]
      intro h2
      have hps : chartPoint q z ∈ (extChartAt (𝓡∂ 2) q).source :=
        (extChartAt (𝓡∂ 2) q).map_target hzT
      have h3 := (BorderedRiemannSurface.isInteriorPoint_iff (chart_mem_atlas _ q)
        (by rwa [← extChartAt_source (𝓡∂ 2)])).1 h2
      rw [toComplex_eq_chartCoord, chartCoord_chartPoint_eq hzT, hz] at h3
      exact h3.false
    · rw [hf, indicator_of_notMem hzT, zero_im]
  · by_cases hzT : z ∈ T
    · have hz' : z ∈ BorderedRiemannSurface.insideTarget (chartAt (EuclideanHalfSpace 2) q) :=
        ⟨hz, (hT0.subset hzT).2⟩
      obtain ⟨L, hL, h1, hI⟩ := hasFDerivAt_comp_chartPoint
        (hh.mdifferentiable (by simp) (chartPoint q z)) hz'
      have hL' : HasFDerivAt f L z := by
        refine hL.congr_of_eventuallyEq ?_
        filter_upwards [(BorderedRiemannSurface.isOpen_insideTarget _).mem_nhds hz'] with w hw
        exact indicator_of_mem (mem_target hw) _
      rw [hL'.fderiv, h1, hI, indicator_of_mem hzT]
      exact ⟨hL'.differentiableAt, hgh _ ((extChartAt (𝓡∂ 2) q).map_target hzT)⟩
    · rw [(h0' hzT).fderiv_eq, indicator_of_notMem hzT]
      exact ⟨((hasFDerivAt_const 0 z).congr_of_eventuallyEq (h0' hzT)).differentiableAt, by simp⟩
  · exact ((integrable_indicator_iff hTm).2 hgi).integrableOn

end BareCurves
