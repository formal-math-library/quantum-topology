/-
The adjoint of a linearised equation that is onto has no solutions.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.SectionRealisation
import Canon.Lemmas.FloerAnalysis.TR.Augmented
import Canon.Lemmas.FloerAnalysis.Transverse.DecayingPreimage

/-!
# Solutions of the adjoint equation

When `∂ξ/∂s + J ∂ξ/∂t + B ξ` maps the decaying sections of the strip onto the decaying right-hand
sides, a field of linear forms of moderate growth whose integral against this expression is zero
for every smooth section with compact support that is real on the edges is zero. The same holds
when finitely many unknowns and equations are added which make the operator bijective.

## Main results

* `FloerAnalysis.Transverse.ae_eq_zero_of_forall_integral`: there are no solutions.
* `FloerAnalysis.Transverse.eq_zero_of_isFraming`: there are none for an operator with a border.
-/

open Filter Set MeasureTheory HeegaardFloer SingularInstanton
open scoped ContDiff Topology

noncomputable section

namespace FloerAnalysis.Transverse

variable {d : ℕ}

/-- A field of linear forms of moderate growth is integrable against decaying fields. -/
private theorem integrable_apply {W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hW : ∀ δ > 0, IntegrableOn (fun q => Real.exp (-δ * |q.2|) • W q) strip)
    {g : ℝ × ℝ → Fin d → ℂ} (hg : ContinuousOn g strip) {δ C : ℝ} (hδ : 0 < δ)
    (hb : ∀ q ∈ strip, ‖g q‖ ≤ C * Real.exp (-δ * |q.2|)) :
    IntegrableOn (fun q => W q (g q)) strip ∧
      |∫ q in strip, W q (g q)| ≤ C * ∫ q in strip, ‖Real.exp (-δ * |q.2|) • W q‖ := by
  have hW' := (hW δ hδ).norm.const_mul C
  have hms : MeasurableSet strip := measurableSet_Icc.prod MeasurableSet.univ
  have hle : ∀ᵐ q ∂volume.restrict strip, ‖W q (g q)‖ ≤ C * ‖Real.exp (-δ * |q.2|) • W q‖ :=
    (ae_restrict_mem hms).mono fun q hq => by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      nlinarith [(W q).le_opNorm (g q), mul_le_mul_of_nonneg_left (hb q hq) (norm_nonneg (W q))]
  have hm : AEStronglyMeasurable (fun q => W q (g q)) (volume.restrict strip) := by
    have h1 : AEStronglyMeasurable (fun q : ℝ × ℝ => Real.exp (δ * |q.2|) • Real.exp (-δ * |q.2|) •
        W q) (volume.restrict strip) :=
      (show Continuous fun q : ℝ × ℝ => Real.exp (δ * |q.2|) by fun_prop).aestronglyMeasurable.smul
        (hW δ hδ).1
    refine (ContinuousLinearMap.id ℝ ((Fin d → ℂ) →L[ℝ] ℝ)).aestronglyMeasurable_comp₂
      (h1.congr (.of_forall fun q => ?_)) (hg.aestronglyMeasurable hms)
    dsimp only
    rw [smul_smul, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨hW'.mono' hm hle, ?_⟩
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le hW' hle

/-- A field of linear forms of moderate growth is integrable against admitted right-hand sides. -/
private theorem integrableOn_apply {W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hW : ∀ δ > 0, IntegrableOn (fun q => Real.exp (-δ * |q.2|) • W q) strip)
    {f : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) :
    IntegrableOn (fun q => W q (f q)) strip := by
  obtain ⟨δ, hδ, M, hM⟩ := hf.2.2 0
  refine (integrable_apply (C := M) hW hf.2.1.continuousOn hδ fun q hq => ?_).1
  rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := strip)]
  exact hM q hq

/-- If the integral against the operator is given by values at points, for all sections with compact
support, it is so for the decaying sections. -/
private theorem integral_eq_sum {ι : Type*} [Fintype ι]
    {J B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : ContinuousOn J strip)
    (hJb : ∃ C, ∀ q ∈ strip, ‖J q‖ ≤ C) {W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hW : ∀ δ > 0, IntegrableOn (fun q => Real.exp (-δ * |q.2|) • W q) strip) {a : ι → ℝ × ℝ}
    (ha : ∀ i, a i ∈ strip) {ℓ : ι → (Fin d → ℂ) →L[ℝ] ℝ}
    (h : ∀ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) →
        ∫ q in strip, W q (fderiv ℝ η q (1, 0) + J q (fderiv ℝ η q (0, 1)) + B q (η q)) =
          ∑ i, ℓ i (η (a i)))
    {f ξ : ℝ × ℝ → Fin d → ℂ} (hf : f ∈ stripTargets d) (hξ : ξ ∈ stripSections d)
    (he : ∀ q ∈ openStrip,
      fderiv ℝ ξ q (1, 0) + J q (fderiv ℝ ξ q (0, 1)) + B q (ξ q) = f q) :
    ∫ q in strip, W q (f q) = ∑ i, ℓ i (ξ (a i)) := by
  obtain ⟨C, hC⟩ := hJb
  obtain ⟨F, hF, hFξ⟩ := TR.exists_extension_strip hξ.1.2.1
  obtain ⟨δ, hδ, M, hM⟩ := hξ.1.2.2 0
  obtain ⟨δ', hδ', M', hM'⟩ := hf.2.2 0
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hbs : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨K, hK⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hbs.continuous_fderiv (by simp))
  let χ : ℝ → ℝ × ℝ → ℝ := fun r q => b (r⁻¹ • q)
  have hχ1 : ∀ q : ℝ × ℝ, ∀ᶠ r in atTop, χ r q = 1 := fun q => by
    filter_upwards [eventually_ge_atTop ‖q‖, eventually_gt_atTop 0] with r hr hr0
    refine b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hr0).le, inv_mul_le_one₀ hr0]
    exact hr
  have hfb : ∀ q ∈ strip, ‖f q‖ ≤ M' * Real.exp (-δ' * |q.2|) := fun q hq => by
    rw [← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := strip)]
    exact hM' q hq
  obtain ⟨hfi, -⟩ := integrable_apply hW hf.2.1.continuousOn hδ' hfb
  -- the three terms
  let g : ℝ → ℝ × ℝ → Fin d → ℂ := fun r q =>
    fderiv ℝ (χ r) q (1, 0) • F q + fderiv ℝ (χ r) q (0, 1) • J q (F q)
  have key : ∀ r > 0, |∫ q in strip, W q (g r q)| ≤
        r⁻¹ * K * (1 + C) * M * ∫ q in strip, ‖Real.exp (-δ * |q.2|) • W q‖ ∧
      (∫ q in strip, W q (χ r q • f q)) + ∫ q in strip, W q (g r q) =
        ∑ i, χ r (a i) * ℓ i (ξ (a i)) := by
    intro r hr0
    have hχ : ContDiff ℝ ∞ (χ r) := hbs.comp (contDiff_const_smul _)
    have hχc : HasCompactSupport (χ r) := b.hasCompactSupport.comp_smul (inv_pos.2 hr0).ne'
    have hχd : ∀ q v, |fderiv ℝ (χ r) q v| ≤ r⁻¹ * K * ‖v‖ := fun q v => by
      rw [show fderiv ℝ (χ r) q = r⁻¹ • fderiv ℝ b (r⁻¹ • q) from fderiv_comp_smul r⁻¹, smul_apply,
        smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hr0), mul_assoc]
      exact mul_le_mul_of_nonneg_left ((fderiv ℝ b _).le_of_opNorm_le (hK _) v) (inv_pos.2 hr0).le
    have hgc : ContinuousOn (g r) strip := by
      have hd := hχ.continuous_fderiv (by simp)
      have hFc := hF.continuous
      exact ((hd.clm_apply continuous_const).smul hFc).continuousOn.add
        ((hd.clm_apply continuous_const).continuousOn.smul (hJ.clm_apply hFc.continuousOn))
    have hgb : ∀ q ∈ strip, ‖g r q‖ ≤ r⁻¹ * K * (1 + C) * M * Real.exp (-δ * |q.2|) := by
      intro q hq
      have h1 : ‖F q‖ ≤ M * Real.exp (-δ * |q.2|) := by
        rw [(hFξ q hq).1, ← norm_iteratedFDerivWithin_zero (𝕜 := ℝ) (s := strip)]
        exact hM q hq
      have h2 : ‖J q (F q)‖ ≤ C * ‖F q‖ := (J q).le_of_opNorm_le (hC q hq) _
      have h3 := hχd q (1, 0)
      have h4 := hχd q (0, 1)
      simp only [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one,
        max_eq_right zero_le_one, mul_one] at h3 h4
      have h5 : 0 ≤ r⁻¹ * K := (abs_nonneg _).trans h3
      have h6 : 0 ≤ C := (norm_nonneg _).trans (hC q hq)
      calc ‖g r q‖ ≤ |fderiv ℝ (χ r) q (1, 0)| * ‖F q‖ + |fderiv ℝ (χ r) q (0, 1)| * ‖J q (F q)‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs,
              Real.norm_eq_abs])
        _ ≤ r⁻¹ * K * ‖F q‖ + r⁻¹ * K * (C * ‖F q‖) := by gcongr
        _ = r⁻¹ * K * (1 + C) * ‖F q‖ := by ring
        _ ≤ r⁻¹ * K * (1 + C) * (M * Real.exp (-δ * |q.2|)) := by gcongr
        _ = _ := by ring
    obtain ⟨hgi, hgle⟩ := integrable_apply hW hgc hδ hgb
    obtain ⟨hχi, -⟩ := integrable_apply hW (hχ.continuous.continuousOn.smul hf.2.1.continuousOn) hδ'
      fun q hq => by
        rw [Pi.smul_apply', norm_smul, Real.norm_of_nonneg b.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg _) b.le_one).trans (hfb q hq)
    have hre : ∀ (c : ℝ) {v : Fin d → ℂ}, v ∈ realVectors d → c • v ∈ realVectors d :=
      fun c v hv k => by simp [show (v k).im = 0 from hv k]
    refine ⟨hgle, (integral_add hχi hgi).symm.trans (Eq.trans ?_
      ((h (fun q => χ r q • F q) (hχ.smul hF) hχc.smul_right fun t => ?_).trans ?_))⟩
    · rw [← restrict_openStrip]
      refine setIntegral_congr_fun (isOpen_openStrip.measurableSet) fun q hq => ?_
      have hqs : q ∈ strip := openStrip_subset_strip hq
      have hd : fderiv ℝ F q = fderiv ℝ ξ q := (hFξ q hqs).2.trans
        (fderivWithin_of_mem_nhds (mem_of_superset (isOpen_openStrip.mem_nhds hq)
          openStrip_subset_strip))
      have h3 : ∀ v, fderiv ℝ (fun q => χ r q • F q) q v =
          χ r q • fderiv ℝ ξ q v + fderiv ℝ (χ r) q v • F q := fun v => by
        rw [fderiv_fun_smul (hχ.differentiable (by simp) q) (hF.differentiable (by simp) q), hd]
        rfl
      rw [Pi.smul_apply', ← he q hq, h3, h3, ← map_add]
      congr 1
      simp only [g, (hFξ q hqs).1, map_add, map_smul, smul_add]
      abel
    · rw [(hFξ (0, t) ⟨by simp, trivial⟩).1, (hFξ (1, t) ⟨by simp, trivial⟩).1]
      exact ⟨hre _ (hξ.2 t).1, hre _ (hξ.2 t).2⟩
    · exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, (hFξ _ (ha i)).1]
  have hlim : Tendsto (fun r : ℝ => r⁻¹ * K * (1 + C) * M *
      ∫ q in strip, ‖Real.exp (-δ * |q.2|) • W q‖) atTop (𝓝 0) := by
    simpa using (((tendsto_inv_atTop_zero.mul_const K).mul_const (1 + C)).mul_const M).mul_const
      (∫ q in strip, ‖Real.exp (-δ * |q.2|) • W q‖)
  have h1 : Tendsto (fun r => ∫ q in strip, W q (g r q)) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun r hr => (key r hr).1) hlim
  have h2 : Tendsto (fun r => ∫ q in strip, W q (χ r q • f q)) atTop
      (𝓝 (∫ q in strip, W q (f q))) := by
    simp only [map_smul]
    refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖W q (f q)‖)
      (.of_forall fun r => ?_) (.of_forall fun r => .of_forall fun q => ?_) hfi.norm
      (.of_forall fun q => tendsto_const_nhds.congr' ((hχ1 q).mono fun r hr => ?_))
    · exact (b.continuous.comp (continuous_const_smul r⁻¹)).aestronglyMeasurable.smul hfi.1
    · rw [norm_smul, Real.norm_of_nonneg b.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) b.le_one
    · dsimp only
      rw [hr, one_smul]
  have h3 : Tendsto (fun r => ∑ i, χ r (a i) * ℓ i (ξ (a i))) atTop (𝓝 (∑ i, ℓ i (ξ (a i)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.congr' ((hχ1 (a i)).mono fun r hr => by
      dsimp only
      rw [hr, one_mul])
  have h4 := (h2.add h1).congr' ((eventually_gt_atTop 0).mono fun r hr => (key r hr).2)
  rw [add_zero] at h4
  exact tendsto_nhds_unique h4 h3

/-- A field of linear forms with no integral against decaying fields is zero. -/
private theorem ae_eq_zero_of_integral_eq_zero {W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
    (hW : ∀ δ > 0, IntegrableOn (fun q => Real.exp (-δ * |q.2|) • W q) strip)
    (h : ∀ f ∈ stripTargets d, ∫ q in strip, W q (f q) = 0) : W =ᵐ[volume.restrict strip] 0 := by
  have hloc : LocallyIntegrableOn W openStrip := by
    have h1 : LocallyIntegrableOn (fun q => Real.exp (-1 * |q.2|) • W q) openStrip :=
      (hW 1 one_pos).locallyIntegrableOn.mono_set openStrip_subset_strip
    refine (h1.continuousOn_smul isOpen_openStrip.isLocallyClosed
      (g := fun q => Real.exp |q.2|) (by fun_prop)).congr (.of_forall fun q => ?_)
    rw [smul_smul, ← Real.exp_add, neg_one_mul, add_neg_cancel, Real.exp_zero, one_smul]
  have h0 := isOpen_openStrip.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      fun g hg hgc hgs => by
    have hi : Integrable fun q => g q • W q :=
      (integrableOn_iff_integrable_of_support_subset ((Function.support_smul_subset_left _ _).trans
        (subset_tsupport g))).1 (((locallyIntegrableOn_iff isOpen_openStrip.isLocallyClosed).1 hloc
          _ hgs hgc).continuousOn_smul hg.continuous.continuousOn hgc)
    refine ContinuousLinearMap.ext fun v => ?_
    have hf := Orientation.indicator_mem_stripTargets (hgc.smul_right (f' := fun _ => v))
      (hg.smul contDiff_const)
    rw [ContinuousLinearMap.integral_apply hi, zero_apply, ← h _ hf,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := strip) fun q hq => by
        rw [image_eq_zero_of_notMem_tsupport fun h => hq (openStrip_subset_strip (hgs h)),
          zero_smul, zero_apply]]
    refine setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ) fun q hq => ?_
    rw [indicator_of_mem hq, Pi.smul_apply', map_smul, smul_apply]
  rw [← restrict_openStrip]
  exact (ae_restrict_iff' isOpen_openStrip.measurableSet).2 h0

variable {J B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hJ : ContinuousOn J strip)
  (hJb : ∃ C, ∀ q ∈ strip, ‖J q‖ ≤ C) {W : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] ℝ}
  (hW : ∀ δ > 0, IntegrableOn (fun q => Real.exp (-δ * |q.2|) • W q) strip)

include hJ hJb hW

/-- **The adjoint equation has no solutions.** If `∂ξ/∂s + J ∂ξ/∂t + B ξ` takes every admitted
right-hand side, a field of linear forms of moderate growth that is orthogonal to its values at the
smooth sections with compact support is zero. -/
theorem ae_eq_zero_of_forall_integral
    (hpre : ∀ f ∈ stripTargets d, ∃ ξ ∈ stripSections d, ∀ q ∈ openStrip,
      fderiv ℝ ξ q (1, 0) + J q (fderiv ℝ ξ q (0, 1)) + B q (ξ q) = f q)
    (h : ∀ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) →
        ∫ q in strip, W q (fderiv ℝ η q (1, 0) + J q (fderiv ℝ η q (0, 1)) + B q (η q)) = 0) :
    W =ᵐ[volume.restrict strip] 0 := by
  refine ae_eq_zero_of_integral_eq_zero hW fun f hf => ?_
  obtain ⟨ξ, hξ, he⟩ := hpre f hf
  exact integral_eq_sum hJ hJb hW (ι := Fin 0) (a := Fin.elim0) (ℓ := Fin.elim0) (fun i => i.elim0)
    (fun η hη hc hr => (h η hη hc hr).trans (Fin.sum_univ_zero _).symm) hf hξ he

/-- **The adjoint equation with a border has no solutions**, if the border makes the operator
bijective. -/
theorem eq_zero_of_isFraming {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ}
    (hD : ∀ ξ ∈ stripSections d, ∀ q ∈ openStrip,
      D ξ q = fderiv ℝ ξ q (1, 0) + J q (fderiv ℝ ξ q (0, 1)) + B q (ξ q)) {b : StripBorder d}
    (hb : b.IsFraming D (stripSections d) (stripTargets d) (stripForms d)) {c : Fin b.n → ℝ}
    (h : ∀ η : ℝ × ℝ → Fin d → ℂ, ContDiff ℝ ∞ η → HasCompactSupport η →
      (∀ t : ℝ, η (0, t) ∈ realVectors d ∧ η (1, t) ∈ realVectors d) →
        (∫ q in strip, W q (fderiv ℝ η q (1, 0) + J q (fderiv ℝ η q (0, 1)) + B q (η q))) +
          ∑ i, c i * b.Q η i = 0)
    (h' : ∀ j, (∫ q in strip, W q (b.ψ j q)) + ∑ i, c i * b.M i j = 0) :
    W =ᵐ[volume.restrict strip] 0 ∧ c = 0 := by
  obtain ⟨hψ, hQ, -, -, hsol⟩ := hb
  choose a ℓ ha hQ using hQ
  have key : ∀ f ∈ stripTargets d, ∀ y : Fin b.n → ℝ,
      (∫ q in strip, W q (f q)) + ∑ i, c i * y i = 0 := fun f hf y => by
    obtain ⟨⟨ξ, e⟩, ⟨hξ, hx⟩, -⟩ := hsol f hf y
    have hx1 : D ξ + ∑ j, e j • b.ψ j = f := congrArg Prod.fst hx
    obtain rfl : b.Q ξ + b.M.mulVec e = y := congrArg Prod.snd hx
    have hg : D ξ ∈ stripTargets d := by
      rw [eq_sub_of_add_eq hx1]
      exact (Orientation.targetSubmodule d).sub_mem hf
        ((Orientation.targetSubmodule d).sum_mem fun j _ =>
          (Orientation.targetSubmodule d).smul_mem _ (hψ j))
    have h1 := integral_eq_sum hJ hJb hW ha (ℓ := fun i => -(c i • ℓ i)) (fun η hη hc hr => by
      rw [eq_neg_of_add_eq_zero_left (h η hη hc hr), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [neg_apply, smul_apply, smul_eq_mul, ← congrFun (hQ i) η]) hg hξ
        fun q hq => (hD ξ hξ q hq).symm
    have h2 : ∫ q in strip, W q (f q) =
        (∫ q in strip, W q (D ξ q)) + ∑ j, e j * ∫ q in strip, W q (b.ψ j q) := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ fun j _ => (integrableOn_apply hW (hψ j)).const_mul (e j),
        ← integral_add (integrableOn_apply hW hg) (integrable_finsetSum _ fun j _ =>
          (integrableOn_apply hW (hψ j)).const_mul (e j))]
      refine integral_congr_ae (.of_forall fun q => ?_)
      simp [← hx1]
    have h3 : ∑ j, e j * ∫ q in strip, W q (b.ψ j q) = -∑ i, c i * b.M.mulVec e i := by
      simp_rw [eq_neg_of_add_eq_zero_left (h' _), Matrix.mulVec, dotProduct, Finset.mul_sum,
        mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
    have h4 : ∑ i, (-(c i • ℓ i)) (ξ (a i)) = -∑ i, c i * b.Q ξ i := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        rw [neg_apply, smul_apply, smul_eq_mul, ← congrFun (hQ i) ξ]
    rw [h2, h1, h3, h4]
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hc : c = 0 := by
    have h1 := key 0 (Orientation.targetSubmodule d).zero_mem c
    simp only [Pi.zero_apply, map_zero, integral_zero, zero_add] at h1
    exact funext fun i => mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_self_nonneg (c i)).1 h1 i (Finset.mem_univ i))
  refine ⟨ae_eq_zero_of_integral_eq_zero hW fun f hf => ?_, hc⟩
  simpa using key f hf 0

end FloerAnalysis.Transverse
