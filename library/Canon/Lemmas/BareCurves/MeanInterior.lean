/-
Limits of solutions of linear Cauchy-Riemann equations with coefficients that converge in the mean.
-/
import Canon.Lemmas.FurtherProofs.BorderedCells.Existence.InteriorLimit

/-!
# Interior regularity of limits, with coefficients that converge in the mean

Smooth solutions of `∂ₛu + T ∂ₜu = 0` whose coefficients are near to a complex structure have
derivatives that are bounded in `L⁴`.  If they converge uniformly to a map `g`, and almost solve the
equation for coefficients `A (z, g z)` in the mean of the squares, then this error tends to zero in
`L³` as well, so the derivatives converge in `L³` and the limit is smooth and solves the equation.

## Main result

* `BareCurves.exists_forall_contDiffOn_of_tendsto`
-/

open Filter MeasureTheory Metric Set
open Complex (I)
open FloerAnalysis FloerAnalysis.GLUA FurtherProofs.BorderedCells
open scoped ContDiff ENNReal Topology

noncomputable section

namespace BareCurves

attribute [local instance] isAddHaarMeasure_plane

/-- Hölder's inequality for the exponents two, three and four. -/
theorem eLpNorm_three_pow_le {α F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup F] {f : α → F} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 3 μ ^ 3 ≤ eLpNorm f 2 μ * eLpNorm f 4 μ ^ 2 := by
  have h1 (n : ℕ) (hn : n ≠ 0) : eLpNorm f n μ = (∫⁻ x, ‖f x‖ₑ ^ n ∂μ) ^ (1 / (n : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hn) (by simp)]
    simp
  have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf.enorm
    (hf.enorm.pow_const 2)
  have h3 := h1 3 (by simp)
  have h4 := h1 2 (by simp)
  have h5 := h1 4 (by simp)
  norm_num at h3 h4 h5
  rw [h3, h4, h5, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul]
  norm_num
  simpa [← pow_succ', ← pow_mul] using h2

variable {d : ℕ} {z₀ : ℝ × ℝ} {C C' r δ : ℝ}

/-- **The derivatives are bounded in `L⁴`** on a smaller disc, for solutions that converge
uniformly, with coefficients near to `i`. -/
theorem exists_eventually_eLpNorm_le (hC0' : 0 < C') (hC' : IsAbsorptionConstant 4 d C')
    (hr : 0 < r) (hδ0 : 0 ≤ δ) (hδ' : C' * δ ≤ 1 / 4) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hrV : closedBall z₀ r ⊆ V)
    {w : ℕ → ℝ × ℝ → Fin d → ℂ} {S : ℕ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {w₀ : ℝ × ℝ → Fin d → ℂ} (hw : ∀ n, ContDiffOn ℝ 1 (w n) V)
    (hS : ∀ n, ∀ z ∈ closedBall z₀ r, ∀ x, ‖I • x - S n z x‖ ≤ δ * ‖x‖)
    (heq : ∀ n, ∀ z ∈ closedBall z₀ r,
      fderiv ℝ (w n) z (1, 0) + S n z (fderiv ℝ (w n) z (0, 1)) = 0)
    (hwlim : TendstoUniformlyOn w w₀ atTop (closedBall z₀ r)) : ∃ K : ℝ, ∀ᶠ n in atTop,
      eLpNorm (fun z => fderiv ℝ (w n) z (0, 1)) 4 (volume.restrict (ball z₀ (r / 2))) ≤
        ENNReal.ofReal K := by
  set χ : ContDiffBump z₀ := ⟨r / 2, r, by positivity, by linarith⟩
  have hs : tsupport χ ⊆ closedBall z₀ r := χ.tsupport_eq.le
  obtain ⟨M, hM⟩ := exists_bump_deriv_bound χ δ
  have hM0 : 0 ≤ M := le_trans (by positivity) (hM z₀)
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
    (hwlim.continuousOn (Frequently.of_forall fun n => (hw n).continuousOn.mono hrV))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z₀ (mem_closedBall_self hr.le))
  refine ⟨C' * (eLpNorm ((closedBall z₀ r).indicator fun _ => M * (B + 1)) 4 volume).toReal, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwlim 1 one_pos] with n hn
  have h1 := (eLpNorm_fderiv_cut_le hC' hr hδ0 hδ' χ.contDiff hs hV hrV (hw n) (hS n)
    (memLp_indicator_closedBall 4 z₀ r (M * (B + 1)))
    (fun z => indicator_nonneg (fun _ _ => by positivity) z) fun z hz => ?_).2
  · have h2 : MemLp (fun z => fderiv ℝ (fun y => χ y • w n y) z (0, 1)) 4 volume :=
      (((contDiff_bump_smul χ.contDiff hV (hs.trans hrV) (hw n)).continuous_fderiv
        one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
          ((χ.hasCompactSupport.smul_right (f' := w n)).fderiv_apply (𝕜 := ℝ) _)
    refine (eLpNorm_congr_ae ?_).trans_le ((eLpNorm_restrict_le _ _ _ _).trans
      ((ENNReal.le_ofReal_iff_toReal_le h2.eLpNorm_ne_top (by positivity)).2 h1))
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with z hz
    have h3 : (fun y => χ y • w n y) =ᶠ[𝓝 z] w n := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball hz] with y hy
      rw [hy, Pi.one_apply, one_smul]
    rw [h3.fderiv_eq]
  · rw [heq n z hz, smul_zero, norm_zero, zero_add, indicator_of_mem hz]
    refine mul_le_mul (hM z) ?_ (norm_nonneg _) hM0
    have h1 := hn z hz
    rw [dist_eq_norm, norm_sub_rev] at h1
    linarith [norm_le_norm_add_norm_sub' (w n z) (w₀ z), hB z hz]

/-- **The weak derivatives of the limit.**  Solutions that converge uniformly on a disc, with
coefficients near to `i`, and almost solve an equation in the mean, have a limit with weak
derivatives in `L³` on a smaller disc, which satisfy this equation. -/
theorem exists_hasWeakPartial_of_tendsto_mean (hC0 : 0 < C) (hC : IsAbsorptionConstant 3 d C)
    (hC0' : 0 < C') (hC' : IsAbsorptionConstant 4 d C') (hr : 0 < r) (hδ0 : 0 ≤ δ)
    (hδ : C * δ ≤ 1 / 4) (hδ' : C' * δ ≤ 1 / 4) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hrV : closedBall z₀ r ⊆ V)
    {w : ℕ → ℝ × ℝ → Fin d → ℂ} {S : ℕ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {w₀ : ℝ × ℝ → Fin d → ℂ} {S₀ : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hw : ∀ n, ContDiffOn ℝ 1 (w n) V)
    (hS : ∀ n, ∀ z ∈ closedBall z₀ r, ∀ x, ‖I • x - S n z x‖ ≤ δ * ‖x‖)
    (hS₀ : ∀ z ∈ closedBall z₀ r, ∀ x, ‖I • x - S₀ z x‖ ≤ δ * ‖x‖)
    (hSc : ContinuousOn S₀ (closedBall z₀ r))
    (heq : ∀ n, ∀ z ∈ closedBall z₀ r,
      fderiv ℝ (w n) z (1, 0) + S n z (fderiv ℝ (w n) z (0, 1)) = 0)
    (hwlim : TendstoUniformlyOn w w₀ atTop (closedBall z₀ r))
    (hmean : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (w n) z (1, 0) +
      S₀ z (fderiv ℝ (w n) z (0, 1))) 2 (volume.restrict (closedBall z₀ r))) atTop (𝓝 0)) :
    ∃ a b : ℝ × ℝ → Fin d → ℂ, MemLp a 3 volume ∧ MemLp b 3 volume ∧
      HasWeakPartial (ball z₀ (r / 4)) (1, 0) w₀ a ∧ HasWeakPartial (ball z₀ (r / 4)) (0, 1) w₀ b ∧
      ∀ᵐ z ∂volume.restrict (ball z₀ (r / 4)), a z + S₀ z (b z) = 0 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  set χ₂ : ContDiffBump z₀ := ⟨r / 4, r / 3, by positivity, by linarith⟩
  have hs₂ : tsupport χ₂ ⊆ ball z₀ (r / 2) :=
    χ₂.tsupport_eq.le.trans (closedBall_subset_ball (by show r / 3 < r / 2; linarith))
  have hs₂' : tsupport χ₂ ⊆ closedBall z₀ r :=
    hs₂.trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
  obtain ⟨M₂, hM₂⟩ := exists_bump_deriv_bound χ₂ δ
  have hM₂0 : 0 ≤ M₂ := le_trans (by positivity) (hM₂ z₀)
  have hwc : ContinuousOn w₀ (closedBall z₀ r) :=
    hwlim.continuousOn (Frequently.of_forall fun n => (hw n).continuousOn.mono hrV)
  have hind : ∀ (c : ℝ) (z), 0 ≤ c → 0 ≤ (closedBall z₀ r).indicator (fun _ => c) z :=
    fun c z hc => indicator_nonneg (fun _ _ => hc) z
  obtain ⟨K, hK⟩ := exists_eventually_eLpNorm_le hC0' hC' hr hδ0 hδ' hV hrV hw hS heq hwlim
  -- the error
  set h : ℕ → ℝ × ℝ → Fin d → ℂ := fun n z =>
    χ₂ z • (fderiv ℝ (w n) z (1, 0) + S₀ z (fderiv ℝ (w n) z (0, 1))) with hh
  have hhs (n) : tsupport (h n) ⊆ tsupport χ₂ := tsupport_smul_subset_left _ _
  have hhc (n) : Continuous (h n) := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ₂
    · have h1 : closedBall z₀ r ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds (hs₂ hz))
        (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      have h2 (v : ℝ × ℝ) : ContinuousAt (fun z => fderiv ℝ (w n) z v) z :=
        (((hw n).continuousOn_fderiv_of_isOpen hV le_rfl).continuousAt
          (hV.mem_nhds (hrV (mem_of_mem_nhds h1)))).clm_apply continuousAt_const
      exact χ₂.continuous.continuousAt.smul
        ((h2 _).add ((hSc.continuousAt h1).clm_apply (h2 _)))
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(isClosed_tsupport χ₂).isOpen_compl.mem_nhds hz] with y hy
      simp only [h, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hhm (n) (p : ℝ≥0∞) : MemLp (h n) p volume :=
    (hhc n).memLp_of_hasCompactSupport ((isCompact_closedBall z₀ r).of_isClosed_subset
      (isClosed_tsupport _) ((hhs n).trans hs₂'))
  have hh2 : Tendsto (fun n => (eLpNorm (h n) 2 volume).toReal) atTop (𝓝 0) := by
    refine (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmean (fun _ => zero_le)
        fun n => ?_)
    rw [← eLpNorm_restrict_eq_of_support_subset (s := closedBall z₀ r)
      (subset_tsupport _ |>.trans ((hhs n).trans hs₂'))]
    refine eLpNorm_mono fun z => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg χ₂.nonneg]
    exact mul_le_of_le_one_left (norm_nonneg _) χ₂.le_one
  have hh3 : Tendsto (fun n => (eLpNorm (h n) 3 volume).toReal) atTop (𝓝 0) := by
    have h1 : ∀ᶠ n in atTop, (eLpNorm (h n) 3 volume).toReal ^ 3 ≤ (eLpNorm (h n) 2 volume).toReal *
        (ENNReal.ofReal (2 * δ) * ENNReal.ofReal K).toReal ^ 2 := by
      filter_upwards [hK] with n hn
      have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top (hhm n 2).eLpNorm_ne_top
        (ENNReal.pow_ne_top (hhm n 4).eLpNorm_ne_top)) (eLpNorm_three_pow_le (hhm n 3).1)
      rw [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_pow] at h2
      refine h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg
        (ENNReal.toReal_mono (by finiteness) ?_) 2) ENNReal.toReal_nonneg)
      rw [← eLpNorm_restrict_eq_of_support_subset (subset_tsupport _ |>.trans ((hhs n).trans hs₂))]
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ _).trans (mul_le_mul_right hn _)
      filter_upwards [self_mem_ae_restrict measurableSet_ball] with z hz
      have hz' : z ∈ closedBall z₀ r := ball_subset_closedBall (ball_subset_ball (by linarith) hz)
      have h3 : fderiv ℝ (w n) z (1, 0) + S₀ z (fderiv ℝ (w n) z (0, 1)) =
          (I • fderiv ℝ (w n) z (0, 1) - S n z (fderiv ℝ (w n) z (0, 1))) -
            (I • fderiv ℝ (w n) z (0, 1) - S₀ z (fderiv ℝ (w n) z (0, 1))) := by
        rw [eq_neg_of_add_eq_zero_left (heq n z hz')]
        abel
      rw [hh, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ₂.nonneg, h3]
      refine (mul_le_of_le_one_left (norm_nonneg _) χ₂.le_one).trans ((norm_sub_le _ _).trans ?_)
      linarith [hS n z hz' (fderiv ℝ (w n) z (0, 1)), hS₀ z hz' (fderiv ℝ (w n) z (0, 1))]
    have h2 : Tendsto (fun n => (eLpNorm (h n) 3 volume).toReal ^ 3) atTop (𝓝 0) :=
      squeeze_zero' (.of_forall fun n => by positivity) h1 (by simpa using hh2.mul_const _)
    simpa using (h2.rpow_const (p := 1 / 3) (Or.inr (by norm_num))).congr fun n => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
  -- the derivatives converge in `L³`
  set Q := (eLpNorm ((closedBall z₀ r).indicator fun _ => M₂) 3 volume).toReal
  have hQ0 : 0 ≤ Q := ENNReal.toReal_nonneg
  have hf : ∀ n, ContDiff ℝ 1 fun y => χ₂ y • w n y := fun n =>
    contDiff_bump_smul χ₂.contDiff hV (hs₂'.trans hrV) (hw n)
  have hcau : ∀ e > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, ∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)),
      (eLpNorm ((fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) -
        fun z => fderiv ℝ (fun y => χ₂ y • w m y) z v) 3 volume).toReal ≤ e := by
    intro e he
    set ε := e / (C * (2 + Q) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hεe : C * (2 * ε + ε * Q) ≤ e := by
      have h1 : ε * (C * (2 + Q) + 1) = e := div_mul_cancel₀ _ (by positivity)
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendstoUniformlyOn_iff.1 hwlim (ε / 2)
      (half_pos hε0)).and (hh3.eventually (gt_mem_nhds hε0)))
    refine ⟨N, fun n hn m hm v hv => ?_⟩
    have hd : ∀ z ∈ closedBall z₀ r, ‖w n z - w m z‖ ≤ ε := fun z hz => by
      rw [← dist_eq_norm]
      exact (dist_triangle_left _ _ _).trans (by linarith [(hN n hn).1 z hz, (hN m hm).1 z hz])
    set G : ℝ × ℝ → ℝ := fun z => ‖h n z - h m z‖ + ε * (closedBall z₀ r).indicator (fun _ => M₂) z
    have hG : MemLp G 3 volume :=
      ((hhm n 3).sub (hhm m 3)).norm.add ((memLp_indicator_closedBall 3 z₀ r M₂).const_mul ε)
    have hG0 : ∀ z, 0 ≤ G z := fun z => by
      have := hind M₂ z hM₂0
      positivity
    have hGK : (eLpNorm G 3 volume).toReal ≤ 2 * ε + ε * Q := by
      refine (toReal_eLpNorm_le_add Fact.out ((hhm n 3).sub (hhm m 3))
        ((memLp_indicator_closedBall 3 z₀ r M₂).const_mul ε)
        (.of_forall fun z => (norm_add_le _ _).trans_eq (by rw [norm_norm]; rfl))).trans ?_
      rw [toReal_eLpNorm_const_mul hε0.le]
      refine add_le_add ((toReal_eLpNorm_le_add Fact.out (hhm n 3) (hhm m 3)
        (.of_forall fun z => norm_sub_le _ _)).trans ?_) le_rfl
      linarith [(hN n hn).2, (hN m hm).2]
    have key := eLpNorm_fderiv_cut_le (w := w n - w m) hC hr hδ0 hδ χ₂.contDiff hs₂' hV hrV
      ((hw n).sub (hw m)) hS₀ hG hG0 fun z hz => by
        have hdiff : ∀ k, DifferentiableAt ℝ (w k) z := fun k =>
          ((hw k).differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hrV hz))
        have h1 : ∀ v, fderiv ℝ (w n - w m) z v = fderiv ℝ (w n) z v - fderiv ℝ (w m) z v :=
          fun v => by rw [fderiv_sub (hdiff n) (hdiff m)]; rfl
        refine add_le_add (le_of_eq (congrArg norm ?_)) ?_
        · simp only [h1, map_sub, h, smul_add, smul_sub]
          abel
        · rw [indicator_of_mem hz, mul_comm ε]
          exact mul_le_mul (hM₂ z) (hd z hz) (norm_nonneg _) hM₂0
    have hsub : ∀ v, ((fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) -
        fun z => fderiv ℝ (fun y => χ₂ y • w m y) z v) =
        fun z => fderiv ℝ (fun y => χ₂ y • (w n - w m) y) z v := fun v => funext fun z => by
      have h1 : (fun y => χ₂ y • (w n - w m) y) =
          (fun y => χ₂ y • w n y) - fun y => χ₂ y • w m y := funext fun y => by simp [smul_sub]
      rw [h1, fderiv_sub ((hf n).differentiable one_ne_zero z)
        ((hf m).differentiable one_ne_zero z)]
      rfl
    rw [hsub]
    rcases hv with rfl | rfl
    · exact (key.1.trans (mul_le_mul_of_nonneg_left hGK hC0.le)).trans hεe
    · exact (key.2.trans (mul_le_mul_of_nonneg_left hGK hC0.le)).trans hεe
  have hmem : ∀ n v, MemLp (fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) 3 volume := fun n v =>
    (((hf n).continuous_fderiv one_ne_zero).clm_apply continuous_const).memLp_of_hasCompactSupport
      ((χ₂.hasCompactSupport.smul_right (f' := w n)).fderiv_apply (𝕜 := ℝ) _)
  have hlim : ∀ v ∈ ({(1, 0), (0, 1)} : Set (ℝ × ℝ)), ∃ a, MemLp a 3 volume ∧
      Tendsto (fun n => eLpNorm ((fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) - a) 3 volume)
        atTop (𝓝 0) := fun v hv =>
    exists_tendsto_eLpNorm_of_cauchy (fun n => hmem n v) fun e he =>
      (hcau e he).imp fun N hN n hn m hm => hN n hn m hm v hv
  obtain ⟨a, ha, hla⟩ := hlim (1, 0) (by simp)
  obtain ⟨b, hb, hlb⟩ := hlim (0, 1) (by simp)
  have hout : ∀ z ∉ closedBall z₀ r, χ₂ z = 0 := fun z hz =>
    image_eq_zero_of_notMem_tsupport fun h => hz (hs₂' h)
  have hfl : Tendsto (fun n => eLpNorm ((fun y => χ₂ y • w n y) - fun y => χ₂ y • w₀ y) 3 volume)
      atTop (𝓝 0) := by
    refine tendsto_eLpNorm_of_uniform (isCompact_closedBall z₀ r)
      (.of_forall fun n z hz => by simp [hout z hz]) fun e he => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwlim e he] with n hn z
    by_cases hz : z ∈ closedBall z₀ r
    · rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg χ₂.nonneg]
      refine (mul_le_of_le_one_left (norm_nonneg _) χ₂.le_one).trans ?_
      rw [← dist_eq_norm, dist_comm]
      exact (hn z hz).le
    · simp [hout z hz, he.le]
  have hf₀ : MemLp (fun y => χ₂ y • w₀ y) 3 volume := by
    refine Continuous.memLp_of_hasCompactSupport (continuous_iff_continuousAt.2 fun z => ?_)
      χ₂.hasCompactSupport.smul_right
    by_cases hz : z ∈ tsupport χ₂
    · exact χ₂.continuous.continuousAt.smul (hwc.continuousAt (mem_of_superset
        (isOpen_ball.mem_nhds (hs₂ hz))
          (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))))
    · refine (continuousAt_const (y := 0)).congr ?_
      filter_upwards [(isClosed_tsupport χ₂).isOpen_compl.mem_nhds hz] with y hy
      rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hpart : ∀ {v : ℝ × ℝ} {a : ℝ × ℝ → Fin d → ℂ}, MemLp a 3 volume →
      Tendsto (fun n => eLpNorm ((fun z => fderiv ℝ (fun y => χ₂ y • w n y) z v) - a) 3 volume)
        atTop (𝓝 0) → HasWeakPartial (ball z₀ (r / 4)) v w₀ a := fun {v a} ha hla => by
    have h1 : HasWeakPartial univ v (fun y => χ₂ y • w₀ y) a :=
      HasWeakPartial.of_tendsto (p := 3) (l := atTop)
        (f := fun n y => χ₂ y • w n y) (g := fun n z => fderiv ℝ (fun y => χ₂ y • w n y) z v)
        (fun n => hasWeakPartial_fderiv (hf n).contDiffOn)
        (fun n => ((hf n).continuous.memLp_of_hasCompactSupport
          χ₂.hasCompactSupport.smul_right).restrict _) (fun n => (hmem n v).restrict _)
        (hf₀.restrict _) (ha.restrict _) (by simpa [Measure.restrict_univ] using hfl)
        (by simpa [Measure.restrict_univ] using hla)
    refine (h1.mono (subset_univ _)).congr ?_ .rfl
    filter_upwards [self_mem_ae_restrict measurableSet_ball] with z hz
    rw [χ₂.one_of_mem_closedBall (ball_subset_closedBall hz), one_smul]
  refine ⟨a, b, ha, hb, hpart ha hla, hpart hb hlb, ?_⟩
  have hh0 : Tendsto (fun n => eLpNorm (h n - 0) 3 volume) atTop (𝓝 0) := by
    simpa using (ENNReal.tendsto_toReal_iff (fun n => (hhm n 3).eLpNorm_ne_top)
      ENNReal.zero_ne_top).1 (by simpa using hh3)
  obtain ⟨n₁, hn₁, e₁⟩ := exists_seq_ae_of_tendsto_eLpNorm (by norm_num) (fun n => hmem n (1, 0)) ha
    hla
  obtain ⟨n₂, hn₂, e₂⟩ := exists_seq_ae_of_tendsto_eLpNorm (by norm_num)
    (fun n => hmem (n₁ n) (0, 1)) hb (hlb.comp hn₁.tendsto_atTop)
  obtain ⟨n₃, hn₃, e₃⟩ := exists_seq_ae_of_tendsto_eLpNorm (by norm_num)
    (fun n => hhm (n₁ (n₂ n)) 3) MemLp.zero' (hh0.comp (hn₁.comp hn₂).tendsto_atTop)
  filter_upwards [ae_restrict_of_ae e₁, ae_restrict_of_ae e₂, ae_restrict_of_ae e₃,
    self_mem_ae_restrict measurableSet_ball] with z h1 h2 h3 hz
  have h4 (n) : h n z = fderiv ℝ (fun y => χ₂ y • w n y) z (1, 0) +
      S₀ z (fderiv ℝ (fun y => χ₂ y • w n y) z (0, 1)) := by
    have h5 : (fun y => χ₂ y • w n y) =ᶠ[𝓝 z] w n := by
      filter_upwards [χ₂.eventuallyEq_one_of_mem_ball hz] with y hy
      rw [hy, Pi.one_apply, one_smul]
    rw [h5.fderiv_eq, hh]
    exact (congrArg (· • _) (χ₂.one_of_mem_closedBall (ball_subset_closedBall hz))).trans
      (one_smul ℝ _)
  refine tendsto_nhds_unique (((h1.comp (hn₂.comp hn₃).tendsto_atTop).add
    (((S₀ z).continuous.tendsto _).comp (h2.comp hn₃.tendsto_atTop))).congr fun n => ?_) h3
  exact (h4 _).symm

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Smoothness of the limit.**  Solutions `u n` of linear Cauchy-Riemann equations converge
uniformly to `g`, and their coefficients `T n` are near to a complex structure.  Up to `η n` they
are equal to coefficients `T' n` that converge uniformly to `A (z, g z)`, and the energies weighted
with the squares of `η n` tend to zero.  Then `g` is smooth near the centre of the disc and solves
the quasilinear equation. -/
theorem exists_forall_contDiffOn_of_tendsto (d : ℕ) : ∃ δ > 0, ∀ (e : E ≃L[ℝ] (Fin d → ℂ))
    {z₀ : ℝ × ℝ} {r : ℝ} {U : Set (ℝ × ℝ)} {O : Set ((ℝ × ℝ) × E)} {A : (ℝ × ℝ) × E → E →L[ℝ] E}
    {u : ℕ → ℝ × ℝ → E} {T T' : ℕ → ℝ × ℝ → E →L[ℝ] E} {g : ℝ × ℝ → E} {η : ℕ → ℝ × ℝ → ℝ},
    0 < r → IsOpen U → closedBall z₀ r ⊆ U → IsOpen O → ContDiffOn ℝ ∞ A O →
    (∀ x ∈ O, ∀ v, A x (A x v) = -v) → (∀ n, ContDiffOn ℝ 1 (u n) U) →
    (∀ n, ∀ z ∈ closedBall z₀ r, fderiv ℝ (u n) z (1, 0) + T n z (fderiv ℝ (u n) z (0, 1)) = 0) →
    (∀ z ∈ closedBall z₀ r, (z, g z) ∈ O) → TendstoUniformlyOn u g atTop (closedBall z₀ r) →
    (∀ n, ∀ z ∈ closedBall z₀ r, ∀ x, ‖I • x - e (T n z (e.symm x))‖ ≤ δ * ‖x‖) →
    (∀ z ∈ closedBall z₀ r, ∀ x, ‖I • x - e (A (z, g z) (e.symm x))‖ ≤ δ * ‖x‖) →
    TendstoUniformlyOn T' (fun z => A (z, g z)) atTop (closedBall z₀ r) →
    (∀ n, ContinuousOn (η n) (closedBall z₀ r)) →
    (∀ n, ∀ z ∈ closedBall z₀ r, ‖T n z - T' n z‖ ≤ η n z) →
    Tendsto (fun n => eLpNorm (fun z => η n z * ‖fderiv ℝ (u n) z (0, 1)‖) 2
      (volume.restrict (closedBall z₀ r))) atTop (𝓝 0) →
    ∃ r' > 0, ContDiffOn ℝ ∞ g (ball z₀ r') ∧
      ∀ z ∈ ball z₀ r', fderiv ℝ g z (1, 0) + A (z, g z) (fderiv ℝ g z (0, 1)) = 0 := by
  obtain ⟨C, hC0, hC⟩ := exists_absorbed_bound (p := 3) (by norm_num) (by norm_num) d
  obtain ⟨C', hC0', hC'⟩ := exists_absorbed_bound (p := 4) (by norm_num) (by norm_num) d
  refine ⟨1 / (4 * (C + C')), by positivity, fun e {z₀ r U O A u T T' g η} hr hU hrU hO hA hA2 hu
    heq hmem hlim hT hA' hT' hη hTη hmean => ?_⟩
  set δ := 1 / (4 * (C + C'))
  have hδ0 : 0 ≤ δ := by positivity
  have hδ : C * δ ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hδ' : C' * δ ≤ 1 / 4 := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set es : (Fin d → ℂ) →L[ℝ] E := (e.symm : (Fin d → ℂ) →L[ℝ] E) with hes
  set ec : E →L[ℝ] (Fin d → ℂ) := (e : E →L[ℝ] (Fin d → ℂ)) with hec
  have hr3 : closedBall z₀ (r / 3) ⊆ closedBall z₀ r :=
    closedBall_subset_closedBall (by linarith)
  have hg : ContinuousOn g (closedBall z₀ r) :=
    hlim.continuousOn (Frequently.of_forall fun n => (hu n).continuousOn.mono hrU)
  have hAg : ContinuousOn (fun z => A (z, g z)) (closedBall z₀ r) :=
    hA.continuousOn.comp (continuousOn_id.prodMk hg) hmem
  have hd (n z) (hz : z ∈ closedBall z₀ r) (v : ℝ × ℝ) :
      fderiv ℝ (ec ∘ u n) z v = ec (fderiv ℝ (u n) z v) := by
    rw [(ec.hasFDerivAt.comp z (((hu n).differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hrU hz))).hasFDerivAt).fderiv]
    rfl
  let S (n : ℕ) (z : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ec ∘L T n z ∘L es
  let S₀ (z : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := ec ∘L A (z, g z) ∘L es
  have hSc : ContinuousOn S₀ (closedBall z₀ r) :=
    continuousOn_const.clm_comp (hAg.clm_comp continuousOn_const)
  have hS (B : E →L[ℝ] E) (x : E) : (ec ∘L B ∘L es) (ec x) = ec (B x) := by
    simp [hes, hec]
  have hw (n) : ContDiffOn ℝ 1 (ec ∘ u n) U := ec.contDiff.comp_contDiffOn (hu n)
  have heq' : ∀ n, ∀ z ∈ closedBall z₀ r, fderiv ℝ (ec ∘ u n) z (1, 0) +
      S n z (fderiv ℝ (ec ∘ u n) z (0, 1)) = 0 := fun n z hz => by
    rw [hd n z hz, hd n z hz, hS, ← map_add, heq n z hz, map_zero]
  have hwlim := ec.uniformContinuous.comp_tendstoUniformlyOn hlim
  obtain ⟨K, hK⟩ := exists_eventually_eLpNorm_le hC0' hC' hr hδ0 hδ' hU hrU hw (S := S) hT heq'
    hwlim
  -- the error in the mean
  have herr : Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (ec ∘ u n) z (1, 0) +
      S₀ z (fderiv ℝ (ec ∘ u n) z (0, 1))) 2 (volume.restrict (closedBall z₀ (r / 3)))) atTop
        (𝓝 0) := by
    have hr2 : closedBall z₀ (r / 3) ⊆ ball z₀ (r / 2) := closedBall_subset_ball (by linarith)
    have hm (n) : AEStronglyMeasurable (fun z => fderiv ℝ (u n) z (0, 1))
        (volume.restrict (closedBall z₀ (r / 3))) :=
      ((((hu n).continuousOn_fderiv_of_isOpen hU le_rfl).mono (hr3.trans hrU)).clm_apply
        continuousOn_const).aestronglyMeasurable measurableSet_closedBall
    -- the energies are bounded
    obtain ⟨K', hK'0, hK'⟩ : ∃ K' : ℝ≥0∞, K' ≠ ⊤ ∧ ∀ᶠ n in atTop,
        eLpNorm (fun z => fderiv ℝ (u n) z (0, 1)) 2 (volume.restrict (closedBall z₀ (r / 3))) ≤
          K' := by
      refine ⟨ENNReal.ofReal ‖es‖ * (ENNReal.ofReal K *
        volume.restrict (closedBall z₀ (r / 3)) univ ^ (1 / (2 : ℝ≥0∞).toReal -
          1 / (4 : ℝ≥0∞).toReal)), ?_, ?_⟩
      · rw [Measure.restrict_apply_univ]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne))
      filter_upwards [hK] with n hn
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun z => fderiv ℝ (ec ∘ u n) z (0, 1))
        (c := ‖es‖) ?_ _).trans (mul_le_mul_right ((eLpNorm_le_eLpNorm_mul_rpow_measure_univ
          (q := 4) (by norm_num) ?_).trans (mul_le_mul_left
            ((eLpNorm_mono_measure _ (Measure.restrict_mono hr2 le_rfl)).trans hn) _)) _)
      · filter_upwards [self_mem_ae_restrict measurableSet_closedBall] with z hz
        rw [hd n z (hr3 hz)]
        refine le_of_eq_of_le (congrArg norm ?_) (es.le_opNorm _)
        simp [hes, hec]
      · exact ((((hw n).continuousOn_fderiv_of_isOpen hU le_rfl).mono (hr3.trans hrU)).clm_apply
          continuousOn_const).aestronglyMeasurable measurableSet_closedBall
    have h1 (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, eLpNorm (fun z =>
        fderiv ℝ (ec ∘ u n) z (1, 0) + S₀ z (fderiv ℝ (ec ∘ u n) z (0, 1))) 2
          (volume.restrict (closedBall z₀ (r / 3))) ≤ ENNReal.ofReal ‖ec‖ *
            (eLpNorm (fun z => η n z * ‖fderiv ℝ (u n) z (0, 1)‖) 2
              (volume.restrict (closedBall z₀ r)) + ENNReal.ofReal ε * K') := by
      filter_upwards [hK', Metric.tendstoUniformlyOn_iff.1 hT' ε hε] with n hn hnT
      refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (g := fun z => η n z *
        ‖fderiv ℝ (u n) z (0, 1)‖ + ε * ‖fderiv ℝ (u n) z (0, 1)‖) (c := ‖ec‖) ?_ _).trans
          (mul_le_mul_right ((eLpNorm_add_le (((hη n).mono hr3).aestronglyMeasurable
            measurableSet_closedBall |>.mul (hm n).norm) ((hm n).norm.const_mul _)
              (by norm_num)).trans (add_le_add (eLpNorm_mono_measure _
                (Measure.restrict_mono hr3 le_rfl)) ?_)) _)
      · filter_upwards [self_mem_ae_restrict measurableSet_closedBall] with z hz
        have h2 : fderiv ℝ (ec ∘ u n) z (1, 0) + S₀ z (fderiv ℝ (ec ∘ u n) z (0, 1)) =
            ec ((A (z, g z) - T n z) (fderiv ℝ (u n) z (0, 1))) := by
          rw [hd n z (hr3 hz), hd n z (hr3 hz), hS,
            eq_neg_of_add_eq_zero_left (heq n z (hr3 hz)), ← map_add, sub_apply]
          congr 1
          abel
        have h3 : ‖A (z, g z) - T n z‖ ≤ η n z + ε := by
          have h4 := norm_sub_le_norm_sub_add_norm_sub (A (z, g z)) (T' n z) (T n z)
          rw [norm_sub_rev (T' n z)] at h4
          have h5 := hnT z (hr3 hz)
          rw [dist_eq_norm] at h5
          linarith [hTη n z (hr3 hz)]
        rw [h2, ← add_mul]
        exact (ec.le_opNorm _).trans (mul_le_mul_of_nonneg_left (((ContinuousLinearMap.le_opNorm
          _ _).trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))).trans (le_abs_self _))
            (norm_nonneg _))
      · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := ε)
          (g := fun z => fderiv ℝ (u n) z (0, 1)) (.of_forall fun z => ?_) _).trans
            (mul_le_mul_right hn _)
        rw [norm_mul, norm_norm, Real.norm_of_nonneg hε.le]
    refine ENNReal.tendsto_nhds_zero.2 fun κ hκ => ?_
    have h2 : Tendsto (fun q : ℕ × ℝ => ENNReal.ofReal ‖ec‖ * (eLpNorm (fun z => η q.1 z *
        ‖fderiv ℝ (u q.1) z (0, 1)‖) 2 (volume.restrict (closedBall z₀ r)) +
          ENNReal.ofReal q.2 * K')) (atTop ×ˢ 𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
        simpa using (ENNReal.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ‖ec‖) ((hmean.comp
        tendsto_fst).add (ENNReal.Tendsto.mul_const (h3.comp tendsto_snd) (Or.inr hK'0)))
          (Or.inr ENNReal.ofReal_ne_top)
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (ENNReal.tendsto_nhds_zero.1 h2 κ hκ)
    obtain ⟨ε, hε, hε0⟩ := (hq.and self_mem_nhdsWithin).exists
    filter_upwards [h1 ε hε0, hp] with n hn hn' using hn.trans (hpq hn' hε)
  obtain ⟨a, b, ha, hb, hwa, hwb, hab⟩ := exists_hasWeakPartial_of_tendsto_mean hC0 hC hC0' hC'
    (by positivity : 0 < r / 3) hδ0 hδ hδ' hU (hr3.trans hrU) hw (S := S) (S₀ := S₀)
    (fun n z hz => hT n z (hr3 hz)) (fun z hz => hA' z (hr3 hz)) (hSc.mono hr3)
    (fun n z hz => heq' n z (hr3 hz)) (hwlim.mono hr3) herr
  have hb4 : ball z₀ (r / 3 / 4) ⊆ closedBall z₀ r :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hg' : (fun z => es ((ec ∘ g) z)) = g := funext fun z => by simp [hes, hec]
  refine ⟨r / 3 / 4, by positivity, contDiffOn_of_weak_quasilinear (p := 3) (by norm_num)
    (by norm_num) isOpen_ball hO hA (B := fun _ => 0) contDiffOn_const hA2 (hg.mono hb4)
    (fun z hz => hmem z (hb4 hz)) (gs := fun z => es (a z)) (gt := fun z => es (b z))
    (fun K _ _ => es.comp_memLp' (ha.restrict K)) (fun K _ _ => es.comp_memLp' (hb.restrict K))
    (hg' ▸ hwa.clm_comp es) (hg' ▸ hwb.clm_comp es) ?_⟩
  filter_upwards [hab] with z hz
  apply e.injective
  rw [map_add, map_zero, ← hz]
  simp [hes, hec, S₀]

end BareCurves
