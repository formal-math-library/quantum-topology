/-
Limits of solutions of semilinear equations whose terms grow at most quadratically.
-/
import Canon.Lemmas.Analysis.SemilinearFlow.LineLimits
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Limits of solutions over an interval

Let `v' + D v = f` for a diagonal operator `D` whose eigenvalues tend to infinity, where `f` grows
at most quadratically in `v`.  If solutions of a sequence are bounded in square mean over an
interval, then they are bounded inside, and a subsequence converges uniformly there.

## Main results

* `SemilinearFlow.exists_norm_le_of_integral_le`: the bound.
* `SemilinearFlow.exists_subseq_tendstoUniformlyOn`: the limit.
* `SemilinearFlow.hasDerivAt_of_tendsto`: limits of solutions are solutions.
-/

open Set MeasureTheory Filter Topology
open FarTopology.InstantonClosed.Cylinder (IsSolution)
open scoped Interval RealInnerProductSpace

noncomputable section

namespace SemilinearFlow

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H}
  {lam : ι → ℝ}

/-- **Solutions are bounded by their square means**, if the right side grows at most
quadratically. -/
theorem exists_norm_le_of_integral_le (C : ℝ) {c c' d' d : ℝ} (hc : c < c') (hcd : c ≤ d)
    (hd : d' < d) :
    ∃ M, ∀ f g v : ℝ → H, Continuous f → Continuous g → Continuous v → IsSolution b lam f v →
      (∀ t ∈ Icc c d, ‖f t‖ ≤ C * (1 + ‖v t‖ ^ 2) + ‖g t‖) → ∫ t in c..d, ‖v t‖ ^ 2 ≤ C →
        ∫ t in c..d, ‖g t‖ ^ 2 ≤ C → ∀ t ∈ Icc c' d', ‖v t‖ ≤ M := by
  set r := min (c' - c) (d - d')
  have hr : 0 < r := lt_min (sub_pos.2 hc) (sub_pos.2 hd)
  have hr1 : r ≤ c' - c := min_le_left _ _
  have hr2 : r ≤ d - d' := min_le_right _ _
  refine ⟨(r⁻¹ + C + 1) * (d - c) + (r⁻¹ + C) * C + C, fun f g v hf hg hv h hfg hvC hgC t ht => ?_⟩
  have hi {F : ℝ → ℝ} (hF : Continuous F) (s t : ℝ) : IntervalIntegrable F volume s t :=
    hF.intervalIntegrable s t
  have h1 := norm_le_integral_of_isSolution hf hv h t hr
  have h2 : ∫ s in (t - r)..(t + r), (r⁻¹ * ‖v s‖ + ‖f s‖) ≤
      ∫ s in c..d, (r⁻¹ * ‖v s‖ + ‖f s‖) :=
    intervalIntegral.integral_mono_interval (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
      (ae_of_all _ fun s => by positivity) (hi (by fun_prop) _ _)
  have h3 : ∫ s in c..d, (r⁻¹ * ‖v s‖ + ‖f s‖) ≤
      ∫ s in c..d, (r⁻¹ + C + 1 + (r⁻¹ + C) * ‖v s‖ ^ 2 + ‖g s‖ ^ 2) := by
    refine intervalIntegral.integral_mono_on hcd (hi (by fun_prop) _ _) (hi (by fun_prop) _ _)
      fun s hs => ?_
    have h4 : 0 < r⁻¹ := inv_pos.2 hr
    nlinarith [hfg s hs, sq_nonneg (‖v s‖ - 1 / 2), sq_nonneg (‖g s‖ - 1 / 2)]
  have h4 : ∫ s in c..d, (r⁻¹ + C + 1 + (r⁻¹ + C) * ‖v s‖ ^ 2 + ‖g s‖ ^ 2) =
      (d - c) * (r⁻¹ + C + 1) + (r⁻¹ + C) * (∫ s in c..d, ‖v s‖ ^ 2) + ∫ s in c..d, ‖g s‖ ^ 2 := by
    rw [intervalIntegral.integral_add (hi (by fun_prop) _ _) (hi (by fun_prop) _ _),
      intervalIntegral.integral_add (hi (by fun_prop) _ _) (hi (by fun_prop) _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
  have hC : 0 ≤ C := (intervalIntegral.integral_nonneg hcd fun s _ => sq_nonneg _).trans hvC
  have h5 := mul_le_mul_of_nonneg_left hvC (show 0 ≤ r⁻¹ + C by positivity)
  linarith

/-- **Limits of solutions are solutions.** -/
theorem hasDerivAt_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {f v : α → ℝ → H}
    (h : ∀ n, IsSolution b lam (f n) (v n)) {I : Set ℝ} (hI : IsOpen I) {g w : ℝ → H}
    (hg : ContinuousOn g I) (hw : ContinuousOn w I)
    (hv : ∀ t ∈ I, Tendsto (fun p : α × ℝ => v p.1 p.2) (l ×ˢ 𝓝 t) (𝓝 (w t))) {k : ι}
    (hf : ∀ t ∈ I, Tendsto (fun p : α × ℝ => ⟪b k, f p.1 p.2⟫) (l ×ˢ 𝓝 t) (𝓝 ⟪b k, g t⟫))
    {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun t => ⟪b k, w t⟫) (⟪b k, g t⟫ - lam k * ⟪b k, w t⟫) t := by
  have h1 (s : ℝ) (hs : s ∈ I) : Tendsto (fun p : α × ℝ => ⟪b k, v p.1 p.2⟫) (l ×ˢ 𝓝 s)
      (𝓝 ⟪b k, w s⟫) := tendsto_const_nhds.inner (hv s hs)
  refine hasDerivAt_of_tendstoUniformlyOnFilter (l := l) (f := fun n s => ⟪b k, v n s⟫)
    (f' := fun n s => ⟪b k, f n s⟫ - lam k * ⟪b k, v n s⟫)
    (g' := fun s => ⟪b k, g s⟫ - lam k * ⟪b k, w s⟫) ?_ (.of_forall fun p => h p.1 k p.2) ?_
  · have h2 : ContinuousAt (fun s => ⟪b k, g s⟫ - lam k * ⟪b k, w s⟫) t :=
      (continuousAt_const.inner (hg.continuousAt (hI.mem_nhds ht))).sub
        ((continuousAt_const.inner (hw.continuousAt (hI.mem_nhds ht))).const_mul _)
    exact tendstoUniformlyOnFilter_iff_tendsto.2 (((h2.tendsto.comp tendsto_snd).prodMk_nhds
      ((hf t ht).sub ((h1 t ht).const_mul _))).mono_right (nhds_le_uniformity _))
  · filter_upwards [hI.mem_nhds ht] with s hs
    exact (h1 s hs).comp (tendsto_id.prodMk tendsto_const_nhds)

variable [CompleteSpace H]

/-- **Limits of solutions over an interval**, if the right sides grow at most quadratically. -/
theorem exists_subseq_tendstoUniformlyOn (hfin : ∀ r : ℝ, ∃ F : Finset ι, ∀ k ∉ F, r ≤ |lam k|)
    {C c c' d' d : ℝ} (hc : c < c') (hcd : c ≤ d) (hd : d' < d) {f g v : ℕ → ℝ → H}
    (hf : ∀ n, Continuous (f n)) (hg : ∀ n, Continuous (g n)) (hv : ∀ n, Continuous (v n))
    (h : ∀ n, IsSolution b lam (f n) (v n))
    (hfg : ∀ n, ∀ t ∈ Icc c d, ‖f n t‖ ≤ C * (1 + ‖v n t‖ ^ 2) + ‖g n t‖)
    (hvC : ∀ n, ∫ t in c..d, ‖v n t‖ ^ 2 ≤ C) (hgC : ∀ n, ∫ t in c..d, ‖g n t‖ ^ 2 ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ w, Continuous w ∧
      TendstoUniformlyOn (fun n => v (φ n)) w atTop (Icc c' d') := by
  obtain ⟨c₁, hc1, hc2⟩ := exists_between hc
  obtain ⟨d₁, hd2, hd1⟩ := exists_between hd
  obtain ⟨M, hM⟩ := exists_norm_le_of_integral_le (b := b) (lam := lam) C hc1 hcd hd1
  have hM' (n : ℕ) := hM _ _ _ (hf n) (hg n) (hv n) (h n) (hfg n) (hvC n) (hgC n)
  -- the solutions are cut off in the time
  let χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - c₁) / (c' - c₁)) *
    Real.smoothTransition ((d₁ - t) / (d₁ - d'))
  have hχ : ContDiff ℝ 1 χ := (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub contDiff_id).div_const _))
  have hχ1 (t : ℝ) : 0 ≤ χ t ∧ χ t ≤ 1 :=
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
        (Real.smoothTransition.le_one _)⟩
  have hχ0 {t : ℝ} (ht : t ∉ Icc c₁ d₁) : χ =ᶠ[𝓝 t] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with s hs
    obtain h1 | h1 := not_and_or.1 hs
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)))
  have hχd (t : ℝ) : HasDerivAt χ (deriv χ t) t := (hχ.differentiable one_ne_zero t).hasDerivAt
  have hχ' : Continuous (deriv χ) := hχ.continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := c₁) (b := d₁)).exists_bound_of_continuousOn
    hχ'.continuousOn
  have hv' (n : ℕ) {t : ℝ} (ht : t ∉ Icc c₁ d₁) : χ t • f n t + deriv χ t • v n t = 0 := by
    rw [(hχ0 ht).eq_of_nhds, (hχ0 ht).deriv_eq]
    simp
  have hb' (n : ℕ) (t : ℝ) : ‖χ t • v n t‖ ≤ |M| := by
    by_cases ht : t ∈ Icc c₁ d₁
    · rw [norm_smul, Real.norm_of_nonneg (hχ1 t).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 t).2).trans
        ((hM' n t ht).trans (le_abs_self M))
    · rw [(hχ0 ht).eq_of_nhds, Pi.zero_apply, zero_smul, norm_zero]
      exact abs_nonneg M
  have hfb (n : ℕ) (T : ℝ) : ∫ t in (-T)..T, ‖χ t • f n t + deriv χ t • v n t‖ ^ 2 ≤
      2 * (C * (1 + M ^ 2) + |B| * |M|) ^ 2 * (d - c) + 2 * C := by
    have hF : Continuous fun t => ‖χ t • f n t + deriv χ t • v n t‖ ^ 2 := by fun_prop
    have hF0 {t : ℝ} (ht : t ∉ Icc c₁ d₁) : ‖χ t • f n t + deriv χ t • v n t‖ ^ 2 = 0 := by
      rw [hv' n ht, norm_zero, zero_pow two_ne_zero]
    have h1 := intervalIntegral.norm_integral_le_integral_norm_uIoc (a := -T) (b := T)
      (f := fun t => ‖χ t • f n t + deriv χ t • v n t‖ ^ 2) (μ := volume)
    simp only [Real.norm_of_nonneg (sq_nonneg _)] at h1
    refine (le_abs_self _).trans (h1.trans ((setIntegral_le_integral
      (hF.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc @hF0))
        (ae_of_all _ fun t => sq_nonneg _)).trans ?_))
    rw [← intervalIntegral.integral_eq_integral_of_support_subset (a := c) (b := d) fun t ht =>
      Icc_subset_Ioc hc1 hd1.le (by_contra fun h => ht (hF0 h))]
    have hi {F : ℝ → ℝ} (hF : Continuous F) : IntervalIntegrable F volume c d :=
      hF.intervalIntegrable c d
    have hC : 0 ≤ C := (intervalIntegral.integral_nonneg hcd fun s _ => sq_nonneg _).trans (hvC n)
    have h4 : ∫ t in c..d, ‖χ t • f n t + deriv χ t • v n t‖ ^ 2 ≤
        ∫ t in c..d, (2 * (C * (1 + M ^ 2) + |B| * |M|) ^ 2 + 2 * ‖g n t‖ ^ 2) := by
      refine intervalIntegral.integral_mono_on hcd (hi hF) (hi (by fun_prop)) fun t ht => ?_
      by_cases ht1 : t ∈ Icc c₁ d₁
      · have h5 := norm_add_le (χ t • f n t) (deriv χ t • v n t)
        have h6 := mul_le_of_le_one_left (norm_nonneg (f n t)) (hχ1 t).2
        have h7 := mul_le_mul ((hB t ht1).trans (le_abs_self B)) ((hM' n t ht1).trans
          (le_abs_self M)) (norm_nonneg _) (abs_nonneg B)
        have h8 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hM' n t ht1) 2) hC
        have h9 := hfg n t ht
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (hχ1 t).1] at h5
        refine (pow_le_pow_left₀ (norm_nonneg _) (h5.trans (add_le_add (h6.trans (h9.trans
          (add_le_add_left (?_ : _ ≤ C * (1 + M ^ 2)) _))) h7)) 2).trans ?_
        · linarith
        · nlinarith [sq_nonneg (C * (1 + M ^ 2) + |B| * |M| - ‖g n t‖)]
      · rw [hF0 ht1]
        positivity
    rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at h4
    linarith [hgC n]
  obtain ⟨φ, hφ, w, hw, hlim⟩ := exists_subseq_tendstoLocallyUniformly (b := b) (lam := lam) hfin
    (f := fun n t => χ t • f n t + deriv χ t • v n t) (v := fun n t => χ t • v n t)
    (fun n => by fun_prop) (fun n => by fun_prop) (fun n => isSolution_smul (h n) hχd)
    (fun T => ⟨|M|, fun n t _ => hb' n t⟩) fun T => ⟨_, fun n => hfb n T⟩
  refine ⟨φ, hφ, w, hw, ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    isCompact_Icc).1 hlim.tendstoLocallyUniformlyOn).congr (.of_forall fun n t ht => ?_)⟩
  have h1 : χ t = 1 := by
    refine (congrArg₂ (· * ·) (Real.smoothTransition.one_of_one_le ?_)
      (Real.smoothTransition.one_of_one_le ?_)).trans (one_mul 1)
    · exact (one_le_div (sub_pos.2 hc2)).2 (by linarith [ht.1])
    · exact (one_le_div (sub_pos.2 hd2)).2 (by linarith [ht.2])
  beta_reduce
  rw [h1, one_smul]

end SemilinearFlow
