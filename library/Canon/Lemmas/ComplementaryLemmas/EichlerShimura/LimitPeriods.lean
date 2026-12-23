import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.HolomorphicLimit
import Canon.Lemmas.FurtherTheory.Faithful.Charts.Poincare

/-!
# The periods of the function with the smallest energy

Let `w` be a smooth real function on the upper half plane with constant periods `u` and finite
energy over `Γ \ ℍ`. Then there is a holomorphic function whose real part has the same periods and
finite energy. The periods do not change in the limit by the Poincaré inequality.

## Main results

* `ComplementaryLemmas.EichlerShimura.exists_hasPeriods_re`
-/

open UpperHalfPlane hiding I
open Complex MeasureTheory Set Filter Topology
open LowDimensionalTopology.TwistedHodge (moebius moebius_coe moebius_mem contDiffOn_moebius
  exists_convex_compact)
open FurtherTheory.Faithful (exists_setLIntegral_comp_moebius_le enorm_sub_sq_le
  exists_lintegral_enorm_sub_sq_le)
open scoped ContDiff ComplexConjugate MatrixGroups ENNReal NNReal

noncomputable section

namespace ComplementaryLemmas.EichlerShimura

variable {Γ : Subgroup SL(2, ℤ)} {u : SL(2, ℤ) → ℝ} {w : ℂ → ℝ} {ν : Measure ℍ}

/-- A translate as the composition with a Moebius transformation. -/
theorem translate_eq (γ : SL(2, ℤ)) (v : ℂ → ℝ) {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    translate γ v z = v (moebius (γ : SL(2, ℝ)) z) := by
  lift z to ℍ using hz
  rw [translate, ofComplex_apply, moebius_coe]
  rfl

/-- The norm of the derivative is at most that of the gradient. -/
theorem enorm_fderiv_ofReal_le {v : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    ‖fderiv ℝ (fun z ↦ (v z : ℂ)) z‖ₑ ≤ ‖grad v z‖ₑ := by
  have h : HasFDerivAt (fun z ↦ (v z : ℂ)) _ z := ofRealCLM.hasFDerivAt.comp z hv.hasFDerivAt
  rw [h.fderiv, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun a ↦ ?_)
  rw [ContinuousLinearMap.comp_apply, ofRealCLM_apply, norm_real, fderiv_apply_eq_re, ← norm_mul]
  exact abs_re_le_norm _

/-- The square mean of the difference between a function and a translate is bounded by that of the
gradient on a larger compact set. -/
theorem exists_lintegral_translate_sub_le (γ : SL(2, ℤ)) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) : ∃ (K : Set ℂ) (C : ℝ≥0∞), IsCompact K ∧
      K ⊆ upperHalfPlaneSet ∧ C ≠ ⊤ ∧ ∀ v : ℂ → ℝ, ContDiffOn ℝ ∞ v upperHalfPlaneSet →
        (∫⁻ z in L, ‖translate γ v z - v z‖ₑ ^ 2) * volume L ≤
          C * ∫⁻ z in K, ‖grad v z‖ₑ ^ 2 := by
  obtain ⟨a, ha⟩ : ∃ a : SL(2, ℝ), a = (γ : SL(2, ℝ)) := ⟨_, rfl⟩
  obtain ⟨K, hK, hKc, hKU, hsub⟩ := exists_convex_compact
    (hL.union (hL.image_of_continuousOn ((contDiffOn_moebius a).continuousOn.mono hLU)))
    (union_subset hLU (image_subset_iff.2 fun z hz ↦ moebius_mem a (hLU hz)))
  have hLK : L ⊆ K := subset_union_left.trans hsub
  obtain ⟨J, hJ, hJle⟩ := exists_setLIntegral_comp_moebius_le a hL hLU hK.measurableSet hKU
    fun z hz ↦ hsub (Or.inr ⟨z, hz, rfl⟩)
  obtain ⟨C, hC, hP⟩ := exists_lintegral_enorm_sub_sq_le (V := ℂ) hK hKc
  refine ⟨K, 2 * ((J + 1) * C), hK, hKU, by finiteness, fun v hv ↦ ?_⟩
  set μ := volume.restrict L with hμ
  set D := ∫⁻ x in K, ∫⁻ y in K, ‖(v x : ℂ) - v y‖ₑ ^ 2 with hD
  have hv1 : ContDiffOn ℝ 1 (fun z ↦ (v z : ℂ)) upperHalfPlaneSet :=
    ofRealCLM.contDiff.comp_contDiffOn (hv.of_le (by norm_num))
  have hDle : D ≤ C * ∫⁻ z in K, ‖grad v z‖ₑ ^ 2 := by
    refine (hP _ _ isOpen_upperHalfPlaneSet hKU hv1).trans ?_
    refine mul_le_mul' le_rfl (setLIntegral_mono_ae' hK.measurableSet
      (Eventually.of_forall fun z hz ↦ ?_))
    gcongr
    exact enorm_fderiv_ofReal_le ((hv.differentiableOn (by norm_num)).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds (hKU hz)))
  let q (m : ℂ → ℂ) (p : ℂ × ℂ) : ℝ≥0∞ := ‖(v (m p.1) : ℂ) - v p.2‖ₑ ^ 2
  have hm (m : ℂ → ℂ) (hm : ContinuousOn m L) (hmU : ∀ z ∈ L, m z ∈ upperHalfPlaneSet) :
      AEMeasurable (q m) (μ.prod μ) := by
    rw [hμ, Measure.prod_restrict]
    refine AEMeasurable.pow_const (ContinuousOn.aemeasurable ?_
      (hL.measurableSet.prod hL.measurableSet)) 2
    exact ContinuousOn.enorm (ContinuousOn.sub (hv1.continuousOn.comp
      (hm.comp continuousOn_fst fun p hp ↦ hp.1) fun p hp ↦ hmU _ hp.1)
      (hv1.continuousOn.comp continuousOn_snd fun p hp ↦ hLU hp.2))
  have hm1 := hm (moebius a) ((contDiffOn_moebius a).continuousOn.mono hLU)
    fun z hz ↦ moebius_mem a (hLU hz)
  have hm2 := hm id continuousOn_id hLU
  have h1 : ∫⁻ p, q (moebius a) p ∂μ.prod μ ≤ J * D := by
    rw [lintegral_prod _ hm1]
    exact (lintegral_mono fun x ↦ lintegral_mono_set hLK).trans
      (hJle fun x ↦ ∫⁻ y in K, ‖(v x : ℂ) - v y‖ₑ ^ 2)
  have h2 : ∫⁻ p, q id p ∂μ.prod μ ≤ D := by
    rw [lintegral_prod _ hm2]
    exact (lintegral_mono fun x ↦ lintegral_mono_set hLK).trans (lintegral_mono_set hLK)
  calc (∫⁻ z in L, ‖translate γ v z - v z‖ₑ ^ 2) * volume L
      = ∫⁻ z in L, ∫⁻ _ in L, ‖(v (moebius a z) : ℂ) - v z‖ₑ ^ 2 := by
        simp only [setLIntegral_const]
        rw [lintegral_mul_const' _ _ hL.measure_ne_top]
        congr 1
        refine setLIntegral_congr_fun hL.measurableSet fun z hz ↦ ?_
        rw [translate_eq γ v (hLU hz), ← ha, ← ofReal_sub, ← ofReal_norm, ← ofReal_norm, norm_real]
    _ ≤ ∫⁻ z, ∫⁻ y, 2 * (q (moebius a) (z, y) + q id (z, y)) ∂μ ∂μ :=
        lintegral_mono fun z ↦ lintegral_mono fun y ↦ enorm_sub_sq_le _ _ _
    _ = 2 * (∫⁻ p, q (moebius a) p ∂μ.prod μ + ∫⁻ p, q id p ∂μ.prod μ) := by
        rw [← lintegral_prod (fun p ↦ 2 * (q (moebius a) p + q id p)) ((hm1.add hm2).const_mul 2),
          lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hm1]
    _ ≤ 2 * (J * D + D) := by gcongr
    _ = 2 * ((J + 1) * D) := by ring
    _ ≤ 2 * ((J + 1) * (C * ∫⁻ z in K, ‖grad v z‖ₑ ^ 2)) := by gcongr
    _ = _ := by ring

/-- The energy over a compact set does not depend on the metric. -/
theorem setLIntegral_hgrad {K : Set ℂ} (hK : MeasurableSet K) (hKU : K ⊆ upperHalfPlaneSet)
    (v : ℂ → ℝ) : ∫⁻ z : ℍ in UpperHalfPlane.coe ⁻¹' K, ‖hgrad v z‖ₑ ^ 2 =
      ∫⁻ z in K, ‖grad v z‖ₑ ^ 2 := by
  have h1 : Measurable fun z : ℍ ↦ NNReal.mk z.im z.im_pos.le :=
    UpperHalfPlane.continuous_im.measurable.subtype_mk
  have hm : Measurable fun z : ℍ ↦ (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2 :=
    (measurable_const.div h1).pow_const 2
  have hK' : MeasurableSet (UpperHalfPlane.coe ⁻¹' K) := measurable_coe hK
  rw [volume_def, setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable _
    hm.coe_nnreal_ennreal _ hK' (Eventually.of_forall fun z ↦ ENNReal.coe_lt_top)]
  have h2 : (volume : Measure ℂ).restrict K =
      ((Measure.comap UpperHalfPlane.coe volume).restrict (UpperHalfPlane.coe ⁻¹' K)).map
        UpperHalfPlane.coe := by
    rw [← measurableEmbedding_coe.restrict_map, measurableEmbedding_coe.map_comap, range_coe_eq,
      Measure.restrict_restrict hK, inter_eq_left.2 hKU]
  rw [h2, measurableEmbedding_coe.lintegral_map]
  refine lintegral_congr fun z ↦ ?_
  have h3 : ‖(z.im : ℂ)‖ₑ = (NNReal.mk z.im z.im_pos.le : ℝ≥0∞) := by
    rw [← ofReal_norm, norm_real, Real.norm_of_nonneg z.im_pos.le]
    exact ENNReal.ofReal_eq_coe_nnreal z.im_pos.le
  have h4 : NNReal.mk z.im z.im_pos.le ≠ 0 := fun h ↦ z.im_pos.ne' (congrArg NNReal.toReal h)
  rw [Pi.mul_apply, hgrad, enorm_mul, h3, mul_pow, ← mul_assoc, ← ENNReal.coe_pow,
    ← ENNReal.coe_mul, ← mul_pow, one_div, inv_mul_cancel₀ h4, one_pow, ENNReal.coe_one, one_mul]

/-- **The periods do not change in the limit.** If a function with periods `u` has finite energy
over the quotient, then there is a holomorphic function whose real part has periods `u` and finite
energy. -/
theorem exists_hasPeriods_re (hν : IsQuotientMeasure Γ volume ν) (hw : HasPeriods Γ u w)
    (h2 : MemLp (hgrad w) 2 ν) : ∃ F : ℂ → ℂ, DifferentiableOn ℂ F upperHalfPlaneSet ∧
      HasPeriods Γ u (fun z ↦ (F z).re) ∧ MemLp (hgrad fun z ↦ (F z).re) 2 ν := by
  obtain ⟨k, hk, hk2, w', hw', hlim⟩ := exists_holomorphic_limit hν hw h2
  obtain ⟨F, hF'⟩ := (convex_halfSpace_im_gt 0).exists_forall_hasDerivWithinAt hk
  have hF (z : ℍ) : HasDerivAt F (k z) z :=
    (hF' z z.im_pos).hasDerivAt (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hFd : DifferentiableOn ℂ F upperHalfPlaneSet := fun z hz ↦
    (hF ⟨z, hz⟩).differentiableAt.differentiableWithinAt
  have hFs : ContDiffOn ℝ ∞ (fun z ↦ (F z).re) upperHalfPlaneSet :=
    reCLM.contDiff.comp_contDiffOn ((hFd.analyticOnNhd isOpen_upperHalfPlaneSet).contDiffOn
      isOpen_upperHalfPlaneSet.uniqueDiffOn |>.restrict_scalars ℝ)
  have hFg : (hgrad fun z ↦ (F z).re) = fun z : ℍ ↦ z.im * k z := by
    ext z
    rw [hgrad, grad_re (hF z)]
  refine ⟨F, hFd, ⟨hFs, fun γ hγ z ↦ ?_⟩, hFg ▸ hk2⟩
  let c (z : ℂ) : ℝ := u γ - (translate γ (fun z ↦ (F z).re) z - (F z).re)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hL := isCompact_closedBall (z : ℂ) r
  obtain ⟨K, C, hK, hKU, hC, h⟩ := exists_lintegral_translate_sub_le γ hL hrU
  have hlim' := hν.tendsto_eLpNorm_restrict (K := UpperHalfPlane.coe ⁻¹' K)
    ((isOpenEmbedding_coe.isInducing.isCompact_preimage_iff (range_coe_eq.symm ▸ hKU)).2 hK) hlim
  have hle (n : ℕ) : (∫⁻ z in Metric.closedBall (z : ℂ) r, ‖c z‖ₑ ^ 2) *
      volume (Metric.closedBall (z : ℂ) r) ≤
        C * eLpNorm (hgrad (w' n) - fun z : ℍ ↦ z.im * k z) 2
          (volume.restrict (UpperHalfPlane.coe ⁻¹' K)) ^ 2 := by
    have h1 := h _ ((hw' n).contDiffOn.sub hFs)
    rw [← setLIntegral_hgrad hK.measurableSet hKU] at h1
    refine (le_of_eq ?_).trans (h1.trans (le_of_eq ?_))
    · congr 1
      refine setLIntegral_congr_fun hL.measurableSet fun v hv ↦ ?_
      lift v to ℍ using hrU hv
      simp only [c, translate, ofComplex_apply, (hw' n).smul γ hγ v]
      ring_nf
    · congr 1
      rw [eLpNorm_two_sq]
      refine lintegral_congr fun v ↦ ?_
      rw [Pi.sub_apply, ← congrFun hFg v, hgrad, hgrad, hgrad, ← mul_sub, ← grad_sub
        ((hw' n).differentiableAt v) ((hFs.differentiableOn (by norm_num)).differentiableAt
          (isOpen_upperHalfPlaneSet.mem_nhds v.im_pos))]
  have hzero : ∫⁻ z in Metric.closedBall (z : ℂ) r, ‖c z‖ₑ ^ 2 = 0 := by
    have h1 := ENNReal.Tendsto.const_mul (a := C) (ENNReal.Tendsto.pow (n := 2) hlim') (Or.inr hC)
    rw [zero_pow two_ne_zero, mul_zero] at h1
    refine (mul_eq_zero.1 (nonpos_iff_eq_zero.1 (ge_of_tendsto' h1 hle))).resolve_right ?_
    exact (Metric.measure_closedBall_pos volume _ hr).ne'
  have hc : ContinuousOn c (Metric.ball (z : ℂ) r) := by
    have h1 : ContinuousOn (translate γ fun z ↦ (F z).re) upperHalfPlaneSet :=
      (hFs.continuousOn.comp (contDiffOn_moebius (γ : SL(2, ℝ))).continuousOn fun v hv ↦
        moebius_mem _ hv).congr fun v hv ↦ translate_eq γ _ hv
    exact (continuousOn_const.sub (h1.sub hFs.continuousOn)).mono
      (Metric.ball_subset_closedBall.trans hrU)
  have hc0 : c =ᵐ[volume.restrict (Metric.ball (z : ℂ) r)] fun _ ↦ 0 := by
    have h1 : AEMeasurable (fun z ↦ ‖c z‖ₑ ^ 2) (volume.restrict (Metric.ball (z : ℂ) r)) :=
      (hc.aemeasurable measurableSet_ball).enorm.pow_const 2
    filter_upwards [(lintegral_eq_zero_iff' h1).1 (nonpos_iff_eq_zero.1
      (hzero ▸ lintegral_mono_set Metric.ball_subset_closedBall))] with v hv
    simpa using hv
  have h3 : c z = 0 := Measure.eqOn_open_of_ae_eq hc0 Metric.isOpen_ball hc continuousOn_const
    (Metric.mem_ball_self hr)
  simp only [c, translate, ofComplex_apply] at h3
  linarith

end ComplementaryLemmas.EichlerShimura
