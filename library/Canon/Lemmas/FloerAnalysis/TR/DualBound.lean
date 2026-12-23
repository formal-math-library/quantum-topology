/-
Functionals on test maps that annihilate a Cauchy-Riemann operator: the `L²` bound.
-/
import Canon.Lemmas.FloerAnalysis.TR.CauchyKernel
import Canon.Lemmas.FloerAnalysis.TR.DbarEstimates
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A functional killing the range of `∂_s + i ∂_t + B` is bounded on `L²`

The continuous maps with compact support in an open set are `FloerAnalysis.continuousTests`.  A
functional on them that is bounded for an `L^p` norm, `p ≥ 2` finite, and vanishes on the image of
the smooth test maps under `∂_s + i ∂_t + B` is locally bounded for the `L²` norm: a right-hand
side is solved by the Cauchy kernel and cut off, and the error is small in `L^p` by the embedding.

## Main results

* `FloerAnalysis.exists_bound_two`.
-/

open MeasureTheory Set Filter Metric ContinuousLinearMap
open scoped ENNReal NNReal Topology Convolution

noncomputable section

namespace FloerAnalysis

/-- The continuous maps of the plane with compact support inside `Ω`, as a subspace of all maps. -/
def continuousTests (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (Ω : Set ℂ) :
    Submodule ℝ (ℂ → F) where
  carrier := {f | Continuous f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ω}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩
  zero_mem' := ⟨continuous_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => c) _).trans hf.2.2⟩

/-- A field of operators that is continuous on an open set, applied to a continuous map supported
inside it, is continuous everywhere. -/
theorem continuous_apply_of_tsupport_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {O : Set ℂ} (hO : IsOpen O) {B : ℂ → E →L[ℝ] F}
    (hB : ContinuousOn B O) {f : ℂ → E} (hf : Continuous f) (hs : tsupport f ⊆ O) :
    Continuous fun z => B z (f z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ O
  · exact (hB.continuousAt (hO.mem_nhds hz)).clm_apply hf.continuousAt
  · refine continuousAt_const.congr (f := fun _ => (0 : F)) ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hz (hs h)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

variable {ι : Type*} [Fintype ι] {O : Set ℂ} {p : ℝ≥0} {B : ℂ → (ι → ℂ) →L[ℝ] (ι → ℂ)}
  {C : ℝ} {l : continuousTests (ι → ℂ) O →ₗ[ℝ] ℝ}

/-- A functional that is bounded in `L^p` and annihilates the image of `∂_s + i ∂_t + B` is
bounded in `L²` on smooth maps supported in a smaller disc. -/
theorem exists_bound_two_smooth (hO : IsOpen O) (hp : 2 ≤ p) (hB : ContinuousOn B O) (hC : 0 ≤ C)
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → ι → ℂ) p volume).toReal)
    (hker : ∀ ξ : ℂ → ι → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ O → ∀ f : continuousTests (ι → ℂ) O, (∀ z, (f : ℂ → ι → ℂ) z =
        fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B z (ξ z)) → l f = 0)
    {z₀ : ℂ} {r₁ r₃ : ℝ} (h₁ : 0 < r₁) (h₁₃ : r₁ < r₃) (hsub : closedBall z₀ r₃ ⊆ O) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ f : continuousTests (ι → ℂ) O,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : ℂ → ι → ℂ) →
      tsupport (f : ℂ → ι → ℂ) ⊆ closedBall z₀ r₁ →
      |l f| ≤ C' * (eLpNorm (f : ℂ → ι → ℂ) 2 volume).toReal := by
  obtain ⟨r₂, h₁₂, h₂₃⟩ := exists_between h₁₃
  set R := ‖z₀‖ + r₃ with hRdef
  set K := closedBall (0 : ℂ) R with hK
  have hin : closedBall z₀ r₃ ⊆ K := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [hK, mem_closedBall, dist_zero_right, hRdef]
    linarith [norm_le_norm_add_norm_sub' z z₀]
  set χ : ContDiffBump z₀ := ⟨r₁, r₂, h₁, h₁₂⟩ with hχdef
  set χ' : ContDiffBump z₀ := ⟨r₂, r₃, h₁.trans h₁₂, h₂₃⟩ with hχ'def
  have hχO : tsupport χ ⊆ O := by
    rw [χ.tsupport_eq]
    exact (closedBall_subset_closedBall h₂₃.le).trans hsub
  -- the derivative term of the first cut-off and the bound of the error
  set ω : ℂ → ℂ := fun z => (fderiv ℝ χ z 1 : ℂ) + Complex.I * fderiv ℝ χ z Complex.I with hω
  set ω' : ℂ → ℂ := fun z => (fderiv ℝ χ' z 1 : ℂ) + Complex.I * fderiv ℝ χ' z Complex.I with hω'
  have hωc : ∀ c : ContDiffBump z₀, Continuous fun z : ℂ =>
      ((fderiv ℝ c z 1 : ℝ) : ℂ) + Complex.I * (fderiv ℝ c z Complex.I : ℝ) := fun c => by
    have h := (c.contDiff (n := 1)).continuous_fderiv one_ne_zero
    exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r₂).exists_bound_of_continuousOn
    (((hωc χ).continuousOn.norm.add
      (hB.mono ((closedBall_subset_closedBall h₂₃.le).trans hsub)).norm))
  obtain ⟨M', hM'⟩ := (isCompact_closedBall z₀ r₃).exists_bound_of_continuousOn
      (hωc χ').continuousOn
  obtain ⟨C₂, hC₂top, hC₂⟩ := exists_dbar_solution (F := ι → ℂ) R (n := ⊤) le_top
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_le_dbar_two R hp
  set A : ℝ≥0∞ := ENNReal.ofReal (max M' 0) * C₂ ^ (1 / 2 : ℝ) + 1 with hA
  have hAtop : A ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC₂top), ENNReal.one_ne_top⟩
  set T : ℝ≥0∞ := ENNReal.ofReal (max M 0) * ((Fintype.card ι : ℝ≥0∞) * (C₁ * A)) with hT
  have hTtop : T ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
    (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top ENNReal.coe_ne_top hAtop))
  refine ⟨C * T.toReal, mul_nonneg hC ENNReal.toReal_nonneg, fun f hf hsf => ?_⟩
  obtain ⟨hfc, hfcs, hfO⟩ := f.2
  set g : ℂ → ι → ℂ := (f : ℂ → ι → ℂ) with hg
  obtain ⟨u, hu, hdu, hu2⟩ := hC₂ g hf hfcs
    (hsf.trans ((closedBall_subset_closedBall h₁₃.le).trans hin))
  set ξ : ℂ → ι → ℂ := fun z => χ z • u z with hξdef
  have hξ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ := χ.contDiff.smul hu
  have hξc : HasCompactSupport ξ := χ.hasCompactSupport.smul_right
  have hξO : tsupport ξ ⊆ O := (tsupport_smul_subset_left χ u).trans hχO
  set ψ : ℂ → ι → ℂ := fun z => ω z • u z + B z (ξ z) with hψdef
  have hψ0 : ∀ z ∉ closedBall z₀ r₂, ψ z = 0 := fun z hz => by
    have hz' : z ∉ tsupport χ := by rwa [χ.tsupport_eq]
    simp [hψdef, hω, hξdef, fderiv_of_notMem_tsupport ℝ hz',
      image_eq_zero_of_notMem_tsupport hz']
  have hψ : ψ ∈ continuousTests (ι → ℂ) O :=
    ⟨((hωc χ).smul hu.continuous).add
      (continuous_apply_of_tsupport_subset hO hB hξ.continuous hξO),
    HasCompactSupport.intro (isCompact_closedBall z₀ r₂) hψ0,
    (closure_minimal (fun z hz => by_contra fun h => Function.mem_support.1 hz (hψ0 z h))
      isClosed_closedBall).trans ((closedBall_subset_closedBall h₂₃.le).trans hsub)⟩
  have hdξ : ∀ z e, fderiv ℝ ξ z e = χ z • fderiv ℝ u z e + fderiv ℝ χ z e • u z := fun z e => by
    rw [hξdef, fderiv_fun_smul ((χ.contDiff (n := 1)).differentiable one_ne_zero z)
      (hu.differentiable (by simp) z)]
    simp
  have hD : ∀ z, fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B z (ξ z) = g z + ψ z := by
    intro z
    have hχg : χ z • g z = g z := by
      rcases eq_or_ne (g z) 0 with h | h
      · simp [h]
      · rw [χ.one_of_mem_closedBall (hsf (subset_tsupport _ h)), one_smul]
    rw [← hχg, ← hdu, hdξ, hdξ]
    simp only [hψdef, hω, ← Complex.coe_smul]
    module
  have hl0 := hker ξ hξ hξc hξO (f + ⟨ψ, hψ⟩) fun z => by
    rw [hD]
    rfl
  rw [map_add, add_eq_zero_iff_eq_neg] at hl0
  rw [hl0, abs_neg, mul_assoc]
  refine (hl ⟨ψ, hψ⟩).trans (mul_le_mul_of_nonneg_left ?_ hC)
  -- the components of the second cut-off
  set w : ι → ℂ → ℂ := fun i z => (χ' z : ℂ) * u z i with hw
  have hwsm : ∀ i, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (w i) := fun i =>
    (Complex.ofRealCLM.contDiff.comp χ'.contDiff).mul ((contDiff_apply ℝ ℂ i).comp hu)
  have hwK : ∀ i, (w i).support ⊆ K := fun i z hz => hin (by
    have hne : (χ' z : ℝ) ≠ 0 := fun h => hz (by simp [hw, h])
    have := subset_tsupport _ hne
    rwa [χ'.tsupport_eq] at this)
  have hψle : ∀ z, ‖ψ z‖ ≤ max M 0 * ‖∑ i, ‖w i z‖‖ := by
    intro z
    have hs : 0 ≤ ∑ i, ‖w i z‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hs]
    by_cases hz : z ∈ closedBall z₀ r₂
    swap
    · rw [hψ0 z hz, norm_zero]
      exact mul_nonneg (le_max_right _ _) hs
    have h1 : ‖ψ z‖ ≤ (‖ω z‖ + ‖B z‖) * ‖u z‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, add_mul]
      refine add_le_add le_rfl (((B z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
      rw [hξdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (χ.nonneg)]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    have h2 : ‖u z‖ ≤ ∑ i, ‖w i z‖ := by
      refine (pi_norm_le_iff_of_nonneg hs).2 fun i => ?_
      refine le_of_eq_of_le ?_ (Finset.single_le_sum (fun j _ => norm_nonneg (w j z))
        (Finset.mem_univ i))
      simp [hw, χ'.one_of_mem_closedBall hz]
    refine h1.trans (mul_le_mul ?_ h2 (norm_nonneg _) (le_max_right _ _))
    exact ((le_abs_self _).trans (hM z hz)).trans (le_max_left _ _)
  have hu2' : eLpNorm u 2 (volume.restrict K) ≤ C₂ ^ (1 / 2 : ℝ) * eLpNorm g 2 volume := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp only [ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow hu2 (by norm_num)
  have hdw : ∀ i, eLpNorm (fun z => fderiv ℝ (w i) z 1 +
      Complex.I * fderiv ℝ (w i) z Complex.I) 2 volume ≤ A * eLpNorm g 2 volume := by
    intro i
    have e : ∀ z, fderiv ℝ (w i) z 1 + Complex.I * fderiv ℝ (w i) z Complex.I =
        ω' z * u z i + (χ' z : ℂ) * g z i := by
      intro z
      have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z
        (((χ'.contDiff (n := 1)).differentiable one_ne_zero) z).hasFDerivAt).fun_mul
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℂ) i).hasFDerivAt.comp z
          ((hu.differentiable (by simp)) z).hasFDerivAt)
      rw [show w i = _ from rfl]
      simp only [Function.comp_def, proj_apply, Complex.ofRealCLM_apply] at h1
      rw [h1.fderiv, ← hdu]
      simp [hω']
      ring
    rw [funext e, hA, add_mul, one_mul]
    refine (eLpNorm_add_le ?_ ?_ one_le_two).trans (add_le_add ?_ ?_)
    · exact ((hωc χ').mul ((continuous_apply i).comp hu.continuous)).aestronglyMeasurable
    · exact ((Complex.continuous_ofReal.comp χ'.continuous).mul
        ((continuous_apply i).comp hfc)).aestronglyMeasurable
    · have hsupp : (fun z => ω' z * u z i).support ⊆ K := fun z hz => hin (by_contra fun h => hz (by
        have hz' : z ∉ tsupport χ' := by rwa [χ'.tsupport_eq]
        simp [hω', fderiv_of_notMem_tsupport ℝ hz']))
      rw [← eLpNorm_restrict_eq_of_support_subset hsupp, mul_assoc]
      refine le_trans ?_ (mul_le_mul_right hu2' _)
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall fun z => ?_) _
      rw [norm_mul]
      refine mul_le_mul ?_ (norm_le_pi_norm (u z) i) (norm_nonneg _) (le_max_right _ _)
      by_cases hz : z ∈ closedBall z₀ r₃
      · exact (hM' z hz).trans (le_max_left _ _)
      · have hz' : z ∉ tsupport χ' := by rwa [χ'.tsupport_eq]
        simp [hω', fderiv_of_notMem_tsupport ℝ hz']
    · refine eLpNorm_mono fun z => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg χ'.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ'.le_one).trans (norm_le_pi_norm (g z) i)
  have key : eLpNorm ψ p volume ≤ T * eLpNorm g 2 volume := by
    rw [hT, mul_assoc, mul_assoc]
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Eventually.of_forall hψle) _).trans
        (mul_le_mul_right ?_ _)
    have hsum : eLpNorm (∑ i, fun z => ‖w i z‖) p volume ≤
        ∑ i, eLpNorm (fun z => ‖w i z‖) p volume :=
      eLpNorm_sum_le (fun i _ => (hwsm i).continuous.norm.aestronglyMeasurable)
        (by exact_mod_cast (show (1 : ℝ≥0) ≤ p from one_le_two.trans hp))
    rw [show (fun z => ∑ i, ‖w i z‖) = ∑ i, fun z => ‖w i z‖ from funext fun z => by simp]
    refine hsum.trans ((Finset.sum_le_card_nsmul _ _ (C₁ * A * eLpNorm g 2 volume)
      fun i _ => ?_).trans (le_of_eq (by simp)))
    rw [eLpNorm_norm, mul_assoc]
    exact (hC₁ (w i) (hwsm i) (hwK i)).trans (mul_le_mul_right (hdw i) _)
  have hgfin : eLpNorm g 2 volume ≠ ∞ := (hfc.memLp_of_hasCompactSupport hfcs).2.ne
  rw [← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hTtop hgfin) key

/-- A functional that is bounded in `L^p` and annihilates the image of `∂_s + i ∂_t + B` is
bounded in `L²` on the continuous maps supported in a smaller disc. -/
theorem exists_bound_two (hO : IsOpen O) (hp : 2 ≤ p) (hB : ContinuousOn B O) (hC : 0 ≤ C)
    (hl : ∀ f, |l f| ≤ C * (eLpNorm (f : ℂ → ι → ℂ) p volume).toReal)
    (hker : ∀ ξ : ℂ → ι → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ξ → HasCompactSupport ξ →
      tsupport ξ ⊆ O → ∀ f : continuousTests (ι → ℂ) O, (∀ z, (f : ℂ → ι → ℂ) z =
        fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I + B z (ξ z)) → l f = 0)
    {z₀ : ℂ} {r₀ r₃ : ℝ} (h₀ : 0 < r₀) (h₀₃ : r₀ < r₃) (hsub : closedBall z₀ r₃ ⊆ O) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ f : continuousTests (ι → ℂ) O,
      tsupport (f : ℂ → ι → ℂ) ⊆ closedBall z₀ r₀ →
      |l f| ≤ C' * (eLpNorm (f : ℂ → ι → ℂ) 2 volume).toReal := by
  obtain ⟨r₁, h₀₁, h₁₃⟩ := exists_between h₀₃
  obtain ⟨C', hC', hb⟩ := exists_bound_two_smooth hO hp hB hC hl hker (h₀.trans h₀₁) h₁₃ hsub
  refine ⟨C', hC', fun f hsf => ?_⟩
  obtain ⟨hfc, hfcs, hfO⟩ := f.2
  set g : ℂ → ι → ℂ := (f : ℂ → ι → ℂ)
  set gn := fun n => (planeMollifier n).normed volume ⋆[lsmul ℝ ℝ, volume] g with hgn
  have hgsm : ∀ n, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (gn n) := fun n =>
    (planeMollifier n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (planeMollifier n).contDiff_normed hfc.locallyIntegrable
  have hsupp : ∀ᶠ n in atTop, tsupport (gn n) ⊆ closedBall z₀ r₁ := by
    filter_upwards [tendsto_planeMollifier_rOut.eventually_le_const (sub_pos.2 h₀₁)] with n hn
    refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_closedBall
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have h1 := hsf (subset_tsupport _ hb)
    rw [(planeMollifier n).support_normed_eq, mem_ball, dist_zero_right] at ha
    rw [mem_closedBall, dist_eq_norm] at h1 ⊢
    rw [show a + b - z₀ = a + (b - z₀) by ring]
    linarith [norm_add_le a (b - z₀)]
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast (one_le_two.trans hp)
  have htend := LP.tendsto_eLpNorm_normed_convolution_sub tendsto_planeMollifier_rOut hp1
    ENNReal.coe_ne_top (hfc.memLp_of_hasCompactSupport (μ := volume) hfcs)
  have hlim : Tendsto (fun n => C' * (eLpNorm g 2 volume).toReal +
      C * (eLpNorm (gn n - g) p volume).toReal) atTop
        (𝓝 (C' * (eLpNorm g 2 volume).toReal)) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend).const_mul C
      |>.const_add (C' * (eLpNorm g 2 volume).toReal)
  refine ge_of_tendsto hlim (hsupp.mono fun n hn => ?_)
  have hmem : gn n ∈ continuousTests (ι → ℂ) O :=
    ⟨(hgsm n).continuous, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans hn), hn.trans ((closedBall_subset_closedBall h₁₃.le).trans hsub)⟩
  have h1 : |l ⟨gn n, hmem⟩| ≤ C' * (eLpNorm g 2 volume).toReal := by
    refine (hb ⟨gn n, hmem⟩ (hgsm n) hn).trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (hfc.memLp_of_hasCompactSupport hfcs).2.ne ?_) hC')
    exact LP.eLpNorm_convolution_le_of_integral_eq_one one_le_two ENNReal.ofNat_ne_top
      hfc.aestronglyMeasurable (planeMollifier n).continuous_normed
      (planeMollifier n).hasCompactSupport_normed (planeMollifier n).nonneg_normed
      (planeMollifier n).integral_normed
  have h2 := hl (⟨gn n, hmem⟩ - f)
  rw [map_sub, Submodule.coe_sub] at h2
  linarith [abs_sub_abs_le_abs_sub (l f) (l ⟨gn n, hmem⟩), abs_sub_comm (l f) (l ⟨gn n, hmem⟩)]

end FloerAnalysis
