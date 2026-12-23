/-
Limits of solutions of a linear equation with small errors.
-/
import Canon.Lemmas.Analysis.WeakDbar
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Modulus
import Canon.Lemmas.Topology.EquicontinuousSubsequence

/-!
# Limits of nearly holomorphic functions

Functions on the unit disc which are bounded together with `∂̄` are equicontinuous on smaller discs.
So a subsequence converges, and if the functions solve a linear equation `∂̄f = N f` up to errors
which tend weakly to zero, the limit is a smooth solution.

## Main results

* `SeibergWitten.VortexPosition.exists_norm_sub_le_sqrt`: equicontinuity.
* `SeibergWitten.VortexPosition.exists_subseq_wirtingerBar_eq`: the limits.
-/

open Complex Filter MeasureTheory Metric Set
open FloerAnalysis SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ContDiff Topology

noncomputable section

namespace SeibergWitten.VortexPosition

/-- **Nearly holomorphic functions are equicontinuous** on smaller discs. -/
theorem exists_norm_sub_le_sqrt {r : ℝ} (hr : r < 1) (K : ℝ) : ∃ C, ∀ f : ℂ → ℂ,
    ContDiffOn ℝ 1 f (ball 0 1) → (∀ ζ ∈ ball (0 : ℂ) 1, ‖f ζ‖ ≤ K ∧ ‖wirtingerBar f ζ‖ ≤ K) →
      ∀ w ∈ closedBall (0 : ℂ) r, ∀ w' ∈ closedBall (0 : ℂ) r, ‖f w - f w'‖ ≤ C * √‖w - w'‖ := by
  obtain ⟨L, hL, h⟩ := FarFloer.Taubes.exists_norm_sub_le_sqrt 1
  have hr₁ : 0 < max r (1 / 2) := lt_max_of_lt_right (by norm_num)
  have hr₂ : max r (1 / 2) < 1 := max_lt hr (by norm_num)
  let β : ContDiffBump (0 : ℂ) := ⟨max r (1 / 2), (max r (1 / 2) + 1) / 2, hr₁, by linarith⟩
  let χ : ℂ → ℂ := fun ζ => (β ζ : ℂ)
  have hχ : ContDiff ℝ ∞ χ := ofRealCLM.contDiff.comp β.contDiff
  have hχc : HasCompactSupport χ :=
    β.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) ofReal_zero
  have hχs : tsupport χ ⊆ ball 0 1 := (closure_mono fun ζ (h : (β ζ : ℂ) ≠ 0) =>
    show β ζ ≠ 0 from fun h0 => h (by rw [h0, ofReal_zero])).trans
      (β.tsupport_eq.trans_subset (closedBall_subset_ball (by change _ / 2 < _; linarith)))
  obtain ⟨M, hM⟩ := (contDiff_wirtinger hχ).2.continuous.bounded_above_of_compact_support
    (hasCompactSupport_wirtinger hχc).2
  refine ⟨L * (2 * (M * K + K)), fun f hf hfK w hw w' hw' => ?_⟩
  have hK : 0 ≤ K := (norm_nonneg _).trans (hfK 0 (mem_ball_self one_pos)).1
  have hs : tsupport (fun ζ => χ ζ * f ζ) ⊆ ball 0 1 := tsupport_mul_subset_left.trans hχs
  have hfd : ∀ ζ ∈ ball (0 : ℂ) 1, ContDiffAt ℝ 1 f ζ := fun ζ hζ =>
    hf.contDiffAt (isOpen_ball.mem_nhds hζ)
  have h1 := h (fun ζ => χ ζ * f ζ) (2 * (M * K + K))
    (contMDiff_iff_contDiff.1 (contMDiff_of_tsupport fun ζ hζ =>
      ((hχ.of_le (by simp)).contDiffAt.mul (hfd ζ (hs hζ))).contMDiffAt))
    (hs.trans ball_subset_closedBall) fun ζ => ?_
  · have hχ1 : ∀ ζ ∈ closedBall (0 : ℂ) r, χ ζ = 1 := fun ζ hζ => by
      simp [χ, β.one_of_mem_closedBall (closedBall_subset_closedBall (le_max_left r (1 / 2)) hζ)]
    simpa [hχ1 w hw, hχ1 w' hw'] using h1 w (closedBall_subset_closedBall hr.le hw) w'
      (closedBall_subset_closedBall hr.le hw')
  · have e1 : fderiv ℝ (fun ζ => χ ζ * f ζ) ζ 1 + I * fderiv ℝ (fun ζ => χ ζ * f ζ) ζ I =
        2 * wirtingerBar (fun ζ => χ ζ * f ζ) ζ := (mul_div_cancel₀ _ two_ne_zero).symm
    rw [e1, norm_mul, norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    by_cases hζ : ζ ∈ ball (0 : ℂ) 1
    · rw [(wirtinger_mul (hχ.differentiable (by simp) ζ)
        ((hfd ζ hζ).differentiableAt one_ne_zero)).2]
      refine norm_add_le_of_le ((norm_mul _ _).trans_le (mul_le_mul (hM ζ) (hfK ζ hζ).1
        (norm_nonneg _) hM0)) ((norm_mul _ _).trans_le ((mul_le_of_le_one_left (norm_nonneg _)
          ?_).trans (hfK ζ hζ).2))
      rw [norm_real, Real.norm_of_nonneg β.nonneg]
      exact β.le_one
    · rw [(wirtinger_of_notMem_tsupport fun h => hζ (hs h)).2, norm_zero]
      positivity

/-- **Limits of nearly holomorphic functions** solve the limit equation. -/
theorem exists_subseq_wirtingerBar_eq {K : ℝ} {f : ℕ → ℂ → ℂ} {N : ℂ → ℂ →L[ℝ] ℂ}
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) (ball 0 1))
    (h : ∀ n, ∀ ζ ∈ ball (0 : ℂ) 1, ‖f n ζ‖ ≤ K ∧ ‖wirtingerBar (f n) ζ‖ ≤ K)
    (hN : ContDiffOn ℝ ∞ N (ball 0 1))
    (hw : ∀ k : ℂ → ℂ, ContDiff ℝ ∞ k → HasCompactSupport k → tsupport k ⊆ ball 0 1 →
      Tendsto (fun n => ∫ ζ, (wirtingerBar k ζ * f n ζ + k ζ * N ζ (f n ζ))) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (g : ℂ → ℂ), StrictMono s ∧ ContDiffOn ℝ ∞ g (ball 0 1) ∧
      (∀ r < 1, TendstoUniformlyOn (fun n => f (s n)) g atTop (closedBall 0 r)) ∧
        ∀ ζ ∈ ball (0 : ℂ) 1, wirtingerBar g ζ = N ζ (g ζ) := by
  have hZ : IsOpen (ball (0 : ℂ) 1) := isOpen_ball
  have heq : Equicontinuous fun n (ζ : ball (0 : ℂ) 1) => f n ζ := fun z => by
    have hz := mem_ball_zero_iff.1 z.2
    obtain ⟨r, hzr, hr⟩ := exists_between hz
    obtain ⟨C, hC⟩ := exists_norm_sub_le_sqrt hr K
    refine Metric.equicontinuousAt_of_continuity_modulus
      (fun ζ : ball (0 : ℂ) 1 => C * √‖(z : ℂ) - ζ‖) ?_ _ ?_
    · exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
    · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
        (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hzr))] with ζ hζ n
      rw [dist_eq_norm]
      exact hC (f n) (hf n) (h n) z (mem_closedBall_zero_iff.2 hzr.le) ζ hζ
  have := hZ.locallyCompactSpace
  obtain ⟨s, hs, g₀, hg₀, hlim⟩ := heq.exists_subseq_tendstoLocallyUniformly fun z =>
    ⟨closedBall 0 K, isCompact_closedBall 0 K, fun n => mem_closedBall_zero_iff.2 (h n z z.2).1⟩
  let g : ℂ → ℂ := Function.extend Subtype.val g₀ 0
  have hg : g ∘ Subtype.val = g₀ := funext fun z => Subtype.val_injective.extend_apply g₀ 0 z
  have hgc : ContinuousOn g (ball 0 1) := continuousOn_iff_continuous_domRestrict.2
    (show Continuous (g ∘ Subtype.val) from hg ▸ hg₀)
  have hlim' : TendstoLocallyUniformlyOn (fun n => f (s n)) g atTop (ball 0 1) :=
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.2 (hg ▸ hlim)
  have hB : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ => N q.1 q.2) (ball 0 1 ×ˢ univ) :=
    (hN.comp contDiffOn_fst fun q hq => hq.1).clm_apply contDiffOn_snd
  obtain ⟨h1, h2⟩ := contDiffOn_of_weak_wirtingerBar_eq hZ hgc hB
    fun k hk hkc hks => by
      have hk' := (contDiff_wirtinger hk).2.continuous
      have hks' := (tsupport_wirtinger_subset k).2.trans hks
      have h0 : ∀ ζ ∉ ball (0 : ℂ) 1, k ζ = 0 ∧ wirtingerBar k ζ = 0 := fun ζ hζ =>
        ⟨image_eq_zero_of_notMem_tsupport fun h => hζ (hks h),
          image_eq_zero_of_notMem_tsupport fun h => hζ (hks' h)⟩
      obtain ⟨M, hM⟩ := hkc.isCompact.exists_bound_of_continuousOn (hN.continuousOn.mono hks)
      refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence
        (F := fun n ζ => wirtingerBar k ζ * f (s n) ζ + k ζ * N ζ (f (s n) ζ))
        (fun ζ => ‖wirtingerBar k ζ‖ * K + ‖k ζ‖ * (M * K)) (fun n => ?_) ?_ (fun n => ?_) ?_)
        ((hw k hk hkc hks).comp hs.tendsto_atTop)
      · exact ((continuous_mul_of_tsupport hZ hk' hks' (hf _).continuousOn).add
          (continuous_mul_of_tsupport hZ hk.continuous hks
            (hN.continuousOn.clm_apply (hf _).continuousOn))).aestronglyMeasurable
      · exact ((hk'.integrable_of_hasCompactSupport
          (hasCompactSupport_wirtinger hkc).2).norm.mul_const K).add
            ((hk.continuous.integrable_of_hasCompactSupport hkc).norm.mul_const _)
      · refine .of_forall fun ζ => ?_
        by_cases hζ : ζ ∈ tsupport k
        · obtain ⟨hfK, -⟩ := h (s n) ζ (hks hζ)
          exact norm_add_le_of_le (norm_mul_le_of_le le_rfl hfK) (norm_mul_le_of_le le_rfl
            (((N ζ).le_opNorm _).trans (mul_le_mul (hM ζ hζ) hfK (norm_nonneg _)
              ((norm_nonneg _).trans (hM ζ hζ)))))
        · simp [image_eq_zero_of_notMem_tsupport hζ, (wirtinger_of_notMem_tsupport hζ).2]
      · refine .of_forall fun ζ => ?_
        by_cases hζ : ζ ∈ ball (0 : ℂ) 1
        · have h3 := hlim'.tendsto_at hζ
          exact (h3.const_mul _).add ((((N ζ).continuous.tendsto _).comp h3).const_mul _)
        · simp [h0 ζ hζ]
  exact ⟨s, g, hs, h1, fun r hr => (tendstoLocallyUniformlyOn_iff_forall_isCompact hZ).1 hlim' _
    (closedBall_subset_ball hr) (isCompact_closedBall 0 r), h2⟩

end SeibergWitten.VortexPosition
