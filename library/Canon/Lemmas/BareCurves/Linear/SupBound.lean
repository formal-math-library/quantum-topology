/-
Functionals on smooth maps of the plane that are bounded in the supremum norm.
-/
import Canon.Lemmas.FloerAnalysis.TR.DualDensity

/-!
# Functionals that are bounded by the supremum

A functional on smooth maps with compact support that is bounded by the supremum, and that kills the
image of `∂ₛ + i ∂ₜ + B`, is locally bounded in `L⁴`, so it extends to the continuous maps.

## Main results

* `BareCurves.exists_dbar_eq_enorm_le`: solutions of `∂ₛ u + i ∂ₜ u = f` with a bound.
* `BareCurves.exists_continuousTests_extension`: the extension.
* `BareCurves.exists_nhds_vanishing_of_le_sup`: the zeros of such a functional spread.
-/

open Filter FloerAnalysis MeasureTheory Metric Set
open scoped ContDiff Convolution ENNReal NNReal Topology

noncomputable section

namespace BareCurves

/-- The smooth maps of the plane with compact support in `O`, as a subspace of all maps. -/
def smoothTests (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] (O : Set ℂ) :
    Submodule ℝ (ℂ → F) where
  carrier := {f | ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O}
  add_mem' hf hg := ⟨hf.1.add hg.1, hf.2.1.add hg.2.1,
    (tsupport_add _ _).trans (union_subset hf.2.2 hg.2.2)⟩
  zero_mem' := ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
  smul_mem' c _ hf := ⟨hf.1.const_smul c, hf.2.1.smul_left,
    (tsupport_smul_subset_right (fun _ => c) _).trans hf.2.2⟩

/-- The operator `∂ₛ + i ∂ₜ` on a function, cut off. -/
private theorem exists_cutoff_le (c : ContDiffBump (0 : ℂ)) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    ∃ M : ℝ≥0, ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u →
      eLpNorm (fun z => fderiv ℝ (fun y => (c y : ℂ) * u y) z 1 +
          Complex.I * fderiv ℝ (fun y => (c y : ℂ) * u y) z Complex.I) q volume ≤
        M * eLpNorm u q (volume.restrict (closedBall 0 c.rOut)) +
          eLpNorm (fun z => fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I) q
            (volume.restrict (closedBall 0 c.rOut)) := by
  set η : ℂ → ℂ := fun z => (fderiv ℝ c z 1 : ℂ) + Complex.I * fderiv ℝ c z Complex.I with hη
  have hηc : Continuous η := by
    have h := (c.contDiff (n := 1)).continuous_fderiv one_ne_zero
    exact (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp (h.clm_apply continuous_const)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall 0 c.rOut).exists_bound_of_continuousOn hηc.continuousOn
  refine ⟨M.toNNReal, fun u hu => ?_⟩
  set d : ℂ → ℂ := fun z => fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I with hd
  have hdc : Continuous d := by
    have h := hu.continuous_fderiv (by simp)
    exact (h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))
  have he : (fun z => fderiv ℝ (fun y => (c y : ℂ) * u y) z 1 +
      Complex.I * fderiv ℝ (fun y => (c y : ℂ) * u y) z Complex.I) =
        (fun z => η z * u z) + fun z => (c z : ℂ) * d z := by
    funext z
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp z
      (((c.contDiff (n := 1)).differentiable one_ne_zero) z).hasFDerivAt).fun_mul
      (hu.differentiable (by simp) z).hasFDerivAt
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h1
    rw [h1.fderiv]
    simp [hη, hd]
    ring
  have h0 : ((fun z => η z * u z) + fun z => (c z : ℂ) * d z).support ⊆ closedBall 0 c.rOut :=
    fun z hz => by_contra fun h => hz <| by
      have hz' : z ∉ tsupport c := by rwa [c.tsupport_eq]
      simp [hη, fderiv_of_notMem_tsupport ℝ hz', image_eq_zero_of_notMem_tsupport hz']
  rw [he, ← eLpNorm_restrict_eq_of_support_subset h0]
  refine (eLpNorm_add_le (hηc.mul hu.continuous).aestronglyMeasurable
    ((Complex.continuous_ofReal.comp c.continuous).mul hdc).aestronglyMeasurable hq).trans
      (add_le_add ?_ (eLpNorm_mono fun z => ?_))
  · refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul ?_ q
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm]
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ((hM z hz).trans (Real.le_coe_toNNReal M)) (norm_nonneg _))
  · refine (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [Function.comp_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg c.nonneg]
    exact c.le_one

/-- The interior estimate for the supremum of a function. -/
private theorem exists_enorm_le (R : ℝ) :
    ∃ C : ℝ≥0, ∀ u : ℂ → ℂ, ContDiff ℝ ∞ u → ∀ z ∈ closedBall (0 : ℂ) R,
      ‖u z‖ₑ ≤ C * (eLpNorm u 2 (volume.restrict (closedBall 0 (|R| + 2))) +
        eLpNorm (fun z => fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I) 4 volume) := by
  have hR := abs_nonneg R
  set c : ContDiffBump (0 : ℂ) := ⟨|R| + 1 / 2, |R| + 1, by positivity, by linarith⟩ with hc
  set c' : ContDiffBump (0 : ℂ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩ with hc'
  obtain ⟨M, hM⟩ := exists_cutoff_le c (q := 4) (by norm_num)
  obtain ⟨M', hM'⟩ := exists_cutoff_le c' (q := 2) one_le_two
  obtain ⟨C, hC⟩ := exists_enorm_le_dbar_four (|R| + 1)
  obtain ⟨C', hC'⟩ := exists_eLpNorm_le_dbar_two (|R| + 2) (r := 4) (by norm_num)
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0, volume.restrict (closedBall (0 : ℂ) (|R| + 2)) univ ^
      (1 / (2 : ℝ≥0∞).toReal - 1 / (4 : ℝ≥0∞).toReal) = V := by
    refine ⟨_, (ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ?_)).symm⟩
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top.ne
  refine ⟨C * (M * (C' * (M' + V)) + 1), fun u hu z hz => ?_⟩
  have hs : ∀ e : ContDiffBump (0 : ℂ),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun y => (e y : ℂ) * u y :=
    fun e => (Complex.ofRealCLM.contDiff.comp e.contDiff).mul hu
  have hsupp : ∀ e : ContDiffBump (0 : ℂ),
      (fun y => (e y : ℂ) * u y).support ⊆ closedBall 0 e.rOut := fun e y hy => by
    have hne : (e y : ℝ) ≠ 0 := fun h => hy (by simp [h])
    have := subset_tsupport _ hne
    rwa [e.tsupport_eq] at this
  set d : ℂ → ℂ := fun z => fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I with hd
  have hdc : Continuous d := by
    have h := hu.continuous_fderiv (by simp)
    exact (h.clm_apply continuous_const).add (continuous_const.mul (h.clm_apply continuous_const))
  set s := eLpNorm u 2 (volume.restrict (closedBall 0 (|R| + 2))) + eLpNorm d 4 volume with hsdef
  have h1 : eLpNorm d 2 (volume.restrict (closedBall 0 (|R| + 2))) ≤ V * s := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (q := 4) (by norm_num)
      hdc.aestronglyMeasurable).trans ?_
    rw [hV, mul_comm]
    gcongr
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans le_add_self
  have h2 : eLpNorm u 4 (volume.restrict (closedBall 0 (|R| + 1))) ≤ C' * (M' * s + V * s) := by
    have : eLpNorm u 4 (volume.restrict (closedBall 0 (|R| + 1))) ≤
        eLpNorm (fun y => (c' y : ℂ) * u y) 4 volume := by
      refine (eLpNorm_congr_ae ?_).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with y hy
      rw [c'.one_of_mem_closedBall hy, Complex.ofReal_one, one_mul]
    refine this.trans ((hC' _ (hs c') (hsupp c')).trans ?_)
    gcongr
    refine (hM' u hu).trans (add_le_add ?_ h1)
    gcongr
    exact le_self_add
  have h3 : ‖u z‖ₑ = ‖(c z : ℂ) * u z‖ₑ := by
    have hz' : z ∈ closedBall (0 : ℂ) c.rIn := by
      rw [mem_closedBall] at hz ⊢
      exact hz.trans ((le_abs_self R).trans (by simp [hc]))
    rw [c.one_of_mem_closedBall hz', Complex.ofReal_one, one_mul]
  rw [h3]
  calc ‖(c z : ℂ) * u z‖ₑ ≤ C * (M * (C' * (M' * s + V * s)) + s) := by
        refine (hC _ (hs c) (hsupp c) z).trans ?_
        gcongr
        refine (hM u hu).trans (add_le_add ?_ ?_)
        · gcongr
        · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans le_add_self
    _ = (C * (M * (C' * (M' + V)) + 1) : ℝ≥0) * s := by
        push_cast
        ring

/-- The equation `∂ₛ u + i ∂ₜ u = f` has a solution that is bounded by `f` in `L⁴`. -/
theorem exists_dbar_eq_enorm_le (n : ℕ) (R : ℝ) :
    ∃ C : ℝ≥0, ∀ f : ℂ → Fin n → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f →
      tsupport f ⊆ closedBall 0 R → ∃ u : ℂ → Fin n → ℂ, ContDiff ℝ ∞ u ∧
        (∀ z, fderiv ℝ u z 1 + Complex.I • fderiv ℝ u z Complex.I = f z) ∧
        ∀ z ∈ closedBall (0 : ℂ) R, ‖u z‖ₑ ≤ C * eLpNorm f 4 volume := by
  obtain ⟨C, hC⟩ := exists_enorm_le R
  obtain ⟨C', hC'top, hC'⟩ := exists_dbar_solution (F := Fin n → ℂ) (|R| + 2) (n := ⊤) le_top
  obtain ⟨C'', hC''⟩ := exists_eLpNorm_le_of_support_subset (G := Fin n → ℂ) R
    (show (2 : ℝ≥0∞) ≤ 4 by norm_num)
  obtain ⟨K, hK⟩ : ∃ K : ℝ≥0, C' ^ (1 / 2 : ℝ) = K :=
    ⟨_, (ENNReal.coe_toNNReal (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hC'top)).symm⟩
  refine ⟨C * (K * C'' + 1), fun f hf hfc hfs => ?_⟩
  obtain ⟨u, hu, hdu, hu2⟩ := hC' f hf hfc (hfs.trans (closedBall_subset_closedBall
    ((le_abs_self R).trans (by linarith))))
  refine ⟨u, hu, hdu, fun z hz => ?_⟩
  have h2 : eLpNorm u 2 (volume.restrict (closedBall 0 (|R| + 2))) ≤
      K * (C'' * eLpNorm f 4 volume) := by
    refine le_trans ?_ (mul_le_mul_right (hC'' f hf.continuous.aestronglyMeasurable
      ((subset_tsupport f).trans hfs)) _)
    rw [← hK, eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
      ENNReal.toReal_ofNat, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    simp only [ENNReal.rpow_two]
    exact ENNReal.rpow_le_rpow hu2 (by norm_num)
  have h1 : ∀ i, ‖u z i‖ₑ ≤ (C * (K * C'' + 1) : ℝ≥0) * eLpNorm f 4 volume := fun i => by
    have hui : ContDiff ℝ ∞ fun y => u y i := (contDiff_apply ℝ ℂ i).comp hu
    refine (hC _ hui z hz).trans ?_
    have h3 : ∀ y, fderiv ℝ (fun y => u y i) y 1 +
        Complex.I * fderiv ℝ (fun y => u y i) y Complex.I = f y i := fun y => by
      have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i).hasFDerivAt.comp y
        ((hu.differentiable (by simp)) y).hasFDerivAt
      simp only [Function.comp_def, ContinuousLinearMap.proj_apply] at h
      rw [h.fderiv, ← hdu]
      simp
    simp only [h3]
    calc C * (eLpNorm (fun y => u y i) 2 (volume.restrict (closedBall 0 (|R| + 2))) +
          eLpNorm (fun y => f y i) 4 volume) ≤
            C * (K * (C'' * eLpNorm f 4 volume) + eLpNorm f 4 volume) := by
          gcongr
          · exact (eLpNorm_mono fun y => norm_le_pi_norm (u y) i).trans h2
          · exact eLpNorm_mono fun y => norm_le_pi_norm (f y) i
      _ = _ := by
          push_cast
          ring
  rcases eq_or_ne ((C * (K * C'' + 1) : ℝ≥0) * eLpNorm f 4 volume) ⊤ with h | h
  · exact h ▸ le_top
  lift (C * (K * C'' + 1) : ℝ≥0) * eLpNorm f 4 volume to ℝ≥0 using h with b
  rw [enorm_le_coe, pi_nnnorm_le_iff]
  exact fun i => enorm_le_coe.1 (h1 i)

variable {n : ℕ} {O : Set ℂ} {B : ℂ → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}

/-- A smooth field of operators on an open set, applied to a smooth map supported inside it, is
smooth everywhere. -/
private theorem contDiff_apply_of_tsupport_subset (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O)
    {f : ℂ → Fin n → ℂ} (hf : ContDiff ℝ ∞ f) (hs : tsupport f ⊆ O) :
    ContDiff ℝ ∞ fun z => B z (f z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ O
  · exact (hB.contDiffAt (hO.mem_nhds hz)).clm_apply hf.contDiffAt
  · refine (contDiffAt_const (c := (0 : Fin n → ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds fun h => hz (hs h)] with y hy
    simp [image_eq_zero_of_notMem_tsupport hy]

variable {l : smoothTests (Fin n → ℂ) O →ₗ[ℝ] ℝ} {C : ℝ}

/-- A functional that is bounded by the supremum and kills the image of `∂ₛ + i ∂ₜ + B` is bounded
in `L⁴` near each point. -/
private theorem exists_bound_four (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hC : 0 ≤ C)
    (hl : ∀ f : smoothTests (Fin n → ℂ) O, ∀ M, (∀ z, ‖f.1 z‖ ≤ M) → |l f| ≤ C * M)
    (hker : ∀ ξ f : smoothTests (Fin n → ℂ) O, (∀ z, f.1 z =
      fderiv ℝ ξ.1 z 1 + Complex.I • fderiv ℝ ξ.1 z Complex.I + B z (ξ.1 z)) → l f = 0)
    {z₀ : ℂ} {r r' : ℝ} (hr : 0 < r) (hr' : r < r') (hsub : closedBall z₀ r' ⊆ O) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ f : smoothTests (Fin n → ℂ) O, tsupport f.1 ⊆ closedBall z₀ r →
      |l f| ≤ C' * (eLpNorm f.1 4 volume).toReal := by
  set χ : ContDiffBump z₀ := ⟨r, r', hr, hr'⟩ with hχ
  have hχO : tsupport χ ⊆ O := by rwa [χ.tsupport_eq]
  set η : ℂ → ℂ := fun z => (fderiv ℝ χ z 1 : ℂ) + Complex.I * fderiv ℝ χ z Complex.I with hη
  have hηs : ContDiff ℝ ∞ η := by
    have h := (χ.contDiff (n := ⊤)).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    exact (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)).add
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (h.clm_apply contDiff_const)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ r').exists_bound_of_continuousOn
    (hηs.continuous.continuousOn.norm.add (hB.continuousOn.mono hsub).norm)
  obtain ⟨K, hK⟩ := exists_dbar_eq_enorm_le n (‖z₀‖ + r')
  have hin : closedBall z₀ r' ⊆ closedBall 0 (‖z₀‖ + r') := fun z hz => by
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_closedBall, dist_zero_right]
    linarith [norm_le_norm_add_norm_sub' z z₀]
  refine ⟨C * (max M 0 * K), by positivity, fun f hf => ?_⟩
  obtain ⟨u, hu, hdu, hub⟩ := hK f.1 f.2.1 f.2.2.1
    (hf.trans ((closedBall_subset_closedBall hr'.le).trans hin))
  have hfin : eLpNorm f.1 4 volume ≠ ⊤ :=
    (f.2.1.continuous.memLp_of_hasCompactSupport f.2.2.1).2.ne
  set ξ : ℂ → Fin n → ℂ := fun z => χ z • u z with hξdef
  have hξ : ξ ∈ smoothTests (Fin n → ℂ) O :=
    ⟨χ.contDiff.smul hu, χ.hasCompactSupport.smul_right, (tsupport_smul_subset_left χ u).trans hχO⟩
  set ψ : ℂ → Fin n → ℂ := fun z => η z • u z + B z (ξ z) with hψdef
  have hψ0 : ∀ z ∉ closedBall z₀ r', ψ z = 0 := fun z hz => by
    have hz' : z ∉ tsupport χ := by rwa [χ.tsupport_eq]
    simp [hψdef, hη, hξdef, fderiv_of_notMem_tsupport ℝ hz', image_eq_zero_of_notMem_tsupport hz']
  have hψ : ψ ∈ smoothTests (Fin n → ℂ) O :=
    ⟨(hηs.smul hu).add (contDiff_apply_of_tsupport_subset hO hB hξ.1 hξ.2.2),
      HasCompactSupport.intro (isCompact_closedBall z₀ r') hψ0,
      (closure_minimal (fun z hz => by_contra fun h => Function.mem_support.1 hz (hψ0 z h))
        isClosed_closedBall).trans hsub⟩
  have hl0 := hker ⟨ξ, hξ⟩ (f + ⟨ψ, hψ⟩) fun z => by
    have hdξ : ∀ e, fderiv ℝ ξ z e = χ z • fderiv ℝ u z e + fderiv ℝ χ z e • u z := fun e => by
      rw [hξdef, fderiv_fun_smul ((χ.contDiff (n := 1)).differentiable one_ne_zero z)
        (hu.differentiable (by simp) z)]
      simp
    have hχf : χ z • f.1 z = f.1 z := by
      rcases eq_or_ne (f.1 z) 0 with h | h
      · simp [h]
      · rw [χ.one_of_mem_closedBall (hf (subset_tsupport _ h)), one_smul]
    change f.1 z + ψ z = _
    rw [← hχf, ← hdu, hdξ, hdξ]
    simp only [hψdef, hη, ← Complex.coe_smul]
    module
  rw [map_add, add_eq_zero_iff_eq_neg] at hl0
  rw [hl0, abs_neg, mul_assoc]
  refine hl ⟨ψ, hψ⟩ _ fun z => ?_
  by_cases hz : z ∈ closedBall z₀ r'
  swap
  · exact ((congrArg norm (hψ0 z hz)).trans norm_zero).trans_le (by positivity)
  have h1 : ‖u z‖ ≤ K * (eLpNorm f.1 4 volume).toReal := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) (hub z (hin hz))
    simpa using this
  have h2 : ‖ψ z‖ ≤ (‖η z‖ + ‖B z‖) * ‖u z‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, add_mul]
    refine add_le_add le_rfl (((B z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)))
    rw [hξdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
  rw [mul_assoc]
  exact h2.trans (mul_le_mul (((le_abs_self _).trans (hM z hz)).trans (le_max_left _ _)) h1
    (norm_nonneg _) (le_max_right _ _))

/-- A functional that is bounded by the supremum and kills the image of `∂ₛ + i ∂ₜ + B` agrees near
each point with a functional on the continuous maps that is bounded in `L⁴`. -/
theorem exists_continuousTests_extension (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hC : 0 ≤ C)
    (hl : ∀ f : smoothTests (Fin n → ℂ) O, ∀ M, (∀ z, ‖f.1 z‖ ≤ M) → |l f| ≤ C * M)
    (hker : ∀ ξ f : smoothTests (Fin n → ℂ) O, (∀ z, f.1 z =
      fderiv ℝ ξ.1 z 1 + Complex.I • fderiv ℝ ξ.1 z Complex.I + B z (ξ.1 z)) → l f = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) :
    ∃ r > 0, ball z₀ r ⊆ O ∧ ∃ (L : continuousTests (Fin n → ℂ) (ball z₀ r) →ₗ[ℝ] ℝ) (C' : ℝ),
      0 ≤ C' ∧ (∀ f, |L f| ≤ C' * (eLpNorm (f : ℂ → Fin n → ℂ) 4 volume).toReal) ∧
        ∀ (f : smoothTests (Fin n → ℂ) O) (g : continuousTests (Fin n → ℂ) (ball z₀ r)),
          f.1 = g.1 → L g = l f := by
  obtain ⟨r', hr', hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds hz₀)
  obtain ⟨C', hC', hb⟩ := exists_bound_four hO hB hC hl hker (half_pos hr') (half_lt_self hr') hsub
  have hbO : ball z₀ (r' / 2) ⊆ O :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_lt_self hr').le)).trans hsub
  refine ⟨r' / 2, half_pos hr', hbO, ?_⟩
  let E := continuousTests (Fin n → ℂ) (ball z₀ (r' / 2))
  let N : E → ℝ := fun f => C' * (eLpNorm f.1 4 volume).toReal
  have hfin : ∀ f : E, eLpNorm f.1 4 volume ≠ ⊤ := fun f =>
    (f.2.1.memLp_of_hasCompactSupport f.2.2.1).2.ne
  let D : E →ₗ.[ℝ] ℝ :=
    { domain :=
        { carrier := {f | ContDiff ℝ ∞ f.1}
          add_mem' := fun {f g} (hf : ContDiff ℝ ∞ f.1) (hg : ContDiff ℝ ∞ g.1) =>
            (hf.add hg : ContDiff ℝ ∞ (f.1 + g.1))
          zero_mem' := (contDiff_const : ContDiff ℝ ∞ fun _ : ℂ => (0 : Fin n → ℂ))
          smul_mem' := fun c f (hf : ContDiff ℝ ∞ f.1) =>
            (hf.const_smul c : ContDiff ℝ ∞ (c • f.1)) }
      toFun :=
        { toFun := fun f => l ⟨f.1.1, f.2, f.1.2.2.1, f.1.2.2.2.trans hbO⟩
          map_add' := fun f g => map_add l ⟨f.1.1, f.2, f.1.2.2.1, f.1.2.2.2.trans hbO⟩
            ⟨g.1.1, g.2, g.1.2.2.1, g.1.2.2.2.trans hbO⟩
          map_smul' := fun c f => map_smul l c ⟨f.1.1, f.2, f.1.2.2.1, f.1.2.2.2.trans hbO⟩ } }
  obtain ⟨L, hL, hLN⟩ := exists_extension_of_le_sublinear D N (fun c hc f => by
    change C' * (eLpNorm (c • f.1) 4 volume).toReal = c * (C' * (eLpNorm f.1 4 volume).toReal)
    rw [eLpNorm_const_smul, ENNReal.toReal_mul]
    simp [abs_of_pos hc]
    ring) (fun f g => by
    change C' * (eLpNorm (f.1 + g.1) 4 volume).toReal ≤
      C' * (eLpNorm f.1 4 volume).toReal + C' * (eLpNorm g.1 4 volume).toReal
    rw [← mul_add, ← ENNReal.toReal_add (hfin f) (hfin g)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin f, hfin g⟩)
      (eLpNorm_add_le f.2.1.aestronglyMeasurable g.2.1.aestronglyMeasurable (by norm_num))) hC')
    fun f => (le_abs_self _).trans (hb _ (f.1.2.2.2.trans ball_subset_closedBall))
  refine ⟨L, C', hC', fun f => abs_le'.2 ⟨hLN f, ?_⟩, fun f g h => ?_⟩
  · rw [← map_neg]
    refine (hLN (-f)).trans_eq ?_
    change C' * (eLpNorm (-f.1) 4 volume).toReal = _
    rw [eLpNorm_neg]
  · exact (hL ⟨g, (h ▸ f.2.1 : ContDiff ℝ ∞ g.1)⟩).trans (congrArg l (Subtype.ext h.symm))

/-- A functional that is bounded in `L⁴` and vanishes on smooth maps with support in a disc vanishes
on continuous maps with support in a smaller disc. -/
private theorem eq_zero_of_smooth {Ω : Set ℂ} {L : continuousTests (Fin n → ℂ) Ω →ₗ[ℝ] ℝ}
    (hL : ∀ f, |L f| ≤ C * (eLpNorm (f : ℂ → Fin n → ℂ) 4 volume).toReal) {a : ℂ} {δ δ' : ℝ}
    (hδ : δ < δ') (hsub : closedBall a δ' ⊆ Ω)
    (h0 : ∀ f : continuousTests (Fin n → ℂ) Ω, ContDiff ℝ ∞ f.1 → tsupport f.1 ⊆ closedBall a δ' →
      L f = 0) (f : continuousTests (Fin n → ℂ) Ω) (hf : tsupport f.1 ⊆ closedBall a δ) :
    L f = 0 := by
  obtain ⟨hfc, hfcs, -⟩ := f.2
  set gn := fun k => (planeMollifier k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f.1
    with hgn
  have hgsm : ∀ k, ContDiff ℝ ∞ (gn k) := fun k =>
    (planeMollifier k).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (planeMollifier k).contDiff_normed hfc.locallyIntegrable
  have hsupp : ∀ᶠ k in atTop, tsupport (gn k) ⊆ closedBall a δ' := by
    filter_upwards [tendsto_planeMollifier_rOut.eventually_le_const (sub_pos.2 hδ)] with k hk
    refine closure_minimal ((support_convolution_subset _).trans ?_) isClosed_closedBall
    rintro _ ⟨x, hx, y, hy, rfl⟩
    have h1 := hf (subset_tsupport _ hy)
    rw [(planeMollifier k).support_normed_eq, mem_ball, dist_zero_right] at hx
    rw [mem_closedBall, dist_eq_norm] at h1 ⊢
    rw [show x + y - a = x + (y - a) by ring]
    linarith [norm_add_le x (y - a)]
  have htend := LP.tendsto_eLpNorm_normed_convolution_sub tendsto_planeMollifier_rOut
    (show (1 : ℝ≥0∞) ≤ 4 by norm_num) ENNReal.ofNat_ne_top
    (hfc.memLp_of_hasCompactSupport (μ := volume) hfcs)
  have hlim : Tendsto (fun k => C * (eLpNorm (gn k - f.1) 4 volume).toReal) atTop (𝓝 0) := by
    simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend).const_mul C
  refine abs_nonpos_iff.1 (ge_of_tendsto hlim (hsupp.mono fun k hk => ?_))
  have hmem : gn k ∈ continuousTests (Fin n → ℂ) Ω :=
    ⟨(hgsm k).continuous, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
      ((subset_tsupport _).trans hk), hk.trans hsub⟩
  have h := hL (⟨gn k, hmem⟩ - f)
  rwa [map_sub, h0 ⟨gn k, hmem⟩ (hgsm k) hk, zero_sub, abs_neg] at h

/-- The zeros of a functional that is bounded by the supremum and kills the image of
`∂ₛ + i ∂ₜ + B` spread over discs. -/
theorem exists_nhds_vanishing_of_le_sup (hO : IsOpen O) (hB : ContDiffOn ℝ ∞ B O) (hC : 0 ≤ C)
    (hl : ∀ f : smoothTests (Fin n → ℂ) O, ∀ M, (∀ z, ‖f.1 z‖ ≤ M) → |l f| ≤ C * M)
    (hker : ∀ ξ f : smoothTests (Fin n → ℂ) O, (∀ z, f.1 z =
      fderiv ℝ ξ.1 z 1 + Complex.I • fderiv ℝ ξ.1 z Complex.I + B z (ξ.1 z)) → l f = 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ O) :
    ∃ W ∈ 𝓝 z₀, ∀ a ∈ W, (∃ δ > 0, ∀ f : smoothTests (Fin n → ℂ) O,
        tsupport f.1 ⊆ closedBall a δ → l f = 0) →
      ∃ δ > 0, ∀ f : smoothTests (Fin n → ℂ) O, tsupport f.1 ⊆ closedBall z₀ δ → l f = 0 := by
  obtain ⟨r, hr, hrO, L, C', hC', hL, hLl⟩ := exists_continuousTests_extension hO hB hC hl hker hz₀
  obtain ⟨W, hW, hWa⟩ := exists_nhds_vanishing (O := ball z₀ r) (p := 4) isOpen_ball (by norm_num)
    (hB.continuousOn.mono hrO) hC' hL (fun ξ hξ hξc hξs f hf => by
      have hfs : ContDiff ℝ ∞ f.1 := by
        rw [show f.1 = _ from funext hf]
        have h := hξ.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
        exact ((h.clm_apply contDiff_const).add ((h.clm_apply contDiff_const).const_smul _)).add
          (contDiff_apply_of_tsupport_subset hO hB hξ (hξs.trans hrO))
      rw [hLl ⟨f.1, hfs, f.2.2.1, f.2.2.2.trans hrO⟩ f rfl]
      exact hker ⟨ξ, hξ, hξc, hξs.trans hrO⟩ _ hf) (mem_ball_self hr)
  refine ⟨W ∩ ball z₀ r, Filter.inter_mem hW (ball_mem_nhds _ hr), fun a ha ⟨δ, hδ, h0⟩ => ?_⟩
  obtain ⟨ρ, hρ, hρs⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds ha.2)
  have hm : 0 < min δ ρ := lt_min hδ hρ
  obtain ⟨δ', hδ', h0'⟩ := hWa a ha.1 ⟨min δ ρ / 2, half_pos hm, eq_zero_of_smooth hL
    (half_lt_self hm) ((closedBall_subset_closedBall (min_le_right _ _)).trans hρs)
      fun f hf hfs => by
        rw [hLl ⟨f.1, hf, f.2.2.1, f.2.2.2.trans hrO⟩ f rfl]
        exact h0 _ (hfs.trans (closedBall_subset_closedBall (min_le_left _ _)))⟩
  refine ⟨min δ' (r / 2), lt_min hδ' (half_pos hr), fun f hf => ?_⟩
  rw [← hLl f ⟨f.1, f.2.1.continuous, f.2.2.1, hf.trans ((closedBall_subset_closedBall
    (min_le_right _ _)).trans (closedBall_subset_ball (half_lt_self hr)))⟩ rfl]
  exact h0' _ (hf.trans (closedBall_subset_closedBall (min_le_left _ _)))

end BareCurves
