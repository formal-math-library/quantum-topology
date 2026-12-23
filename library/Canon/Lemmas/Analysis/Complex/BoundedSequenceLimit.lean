/-
Limits of bounded sequences of holomorphic functions.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Bounded sequences of holomorphic functions

A bounded sequence of holomorphic functions on a disc is, by the Cauchy estimate for the
derivative, equicontinuous on smaller discs, so it has a subsequence converging uniformly there to
a holomorphic function.

## Main results

* `Complex.exists_subseq_tendstoUniformlyOn_closedBall`: the selection theorem on a disc.
-/

open Filter Topology Metric Set

namespace Complex

/-- A sequence of functions holomorphic and bounded by `C` on a disc has a subsequence that
converges uniformly on each prescribed smaller closed disc to a function holomorphic inside. -/
theorem exists_subseq_tendstoUniformlyOn_closedBall {f : ℕ → ℂ → ℂ} {c : ℂ} {r r' C : ℝ}
    (hr : r' < r) (hf : ∀ n, DifferentiableOn ℂ (f n) (ball c r))
    (hC : ∀ n, ∀ z ∈ ball c r, ‖f n z‖ ≤ C) :
    ∃ (ns : ℕ → ℕ) (F : ℂ → ℂ), StrictMono ns ∧ DifferentiableOn ℂ F (ball c r') ∧
      TendstoUniformlyOn (fun k => f (ns k)) F atTop (closedBall c r') := by
  rcases lt_or_ge r' 0 with hneg | hpos
  · refine ⟨id, fun _ => 0, strictMono_id, differentiableOn_const 0, ?_⟩
    rw [closedBall_eq_empty.2 hneg]
    exact tendstoUniformlyOn_empty
  set s := (r' + r) / 2 with hs
  have hsr : s < r := by linarith
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 c (mem_ball_self (by linarith)))
  -- the derivatives are bounded on the smaller disc
  have hderiv : ∀ n, ∀ z ∈ closedBall c r', ‖deriv (f n) z‖ ≤ C / (s - r') := by
    intro n z hz
    have hsub : closedBall z (s - r') ⊆ ball c r := fun w hw => by
      rw [mem_closedBall] at hz hw
      rw [mem_ball]
      linarith [dist_triangle w z c]
    exact norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith)
      (((hf n).mono hsub).diffContOnCl_ball subset_rfl)
      fun w hw => hC n w (hsub (sphere_subset_closedBall hw))
  have hlip : ∀ n, LipschitzOnWith (C / (s - r')).toNNReal (f n) (closedBall c r') := fun n =>
    (convex_closedBall c r').lipschitzOnWith_of_nnnorm_deriv_le
      (fun z hz => (hf n).differentiableAt (isOpen_ball.mem_nhds (closedBall_subset_ball hr hz)))
      fun z hz => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (div_nonneg hC0 (by linarith))]
        exact hderiv n z hz
  -- select
  have : CompactSpace (closedBall c r') := isCompact_iff_compactSpace.1 (isCompact_closedBall c r')
  let g : ℕ → BoundedContinuousFunction (closedBall c r') ℂ := fun n =>
    BoundedContinuousFunction.mkOfCompact ⟨fun z => f n z, ((hlip n).continuousOn).domRestrict⟩
  have hA : IsCompact (closure (range g)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 C) (isCompact_closedBall _ _) _
      (fun h z ⟨n, hn⟩ => ?_) ?_
    · rw [← hn, mem_closedBall_zero_iff]
      exact hC n z (closedBall_subset_ball hr z.2)
    · refine Metric.equicontinuous_of_continuity_modulus
        (fun t => (C / (s - r')).toNNReal * t) ?_ _ fun z w h => ?_
      · simpa using (continuous_const_mul ((C / (s - r')).toNNReal : ℝ)).tendsto 0
      · obtain ⟨n, hn⟩ := h.2
        rw [← hn]
        exact (hlip n).dist_le_mul z z.2 w w.2
  obtain ⟨G, -, ns, hns, hlim⟩ := hA.tendsto_subseq fun n => subset_closure (mem_range_self n)
  let F : ℂ → ℂ := Function.extend ((↑) : closedBall c r' → ℂ) G 0
  have hF : ∀ z : closedBall c r', F z = G z := fun z => Subtype.val_injective.extend_apply _ _ z
  have hu : TendstoUniformlyOn (fun k => f (ns k)) F atTop (closedBall c r') := by
    rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe,
      show F ∘ ((↑) : closedBall c r' → ℂ) = G from funext hF]
    exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1 hlim
  exact ⟨ns, F, hns, ((hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).differentiableOn
    (.of_forall fun k => (hf (ns k)).mono (ball_subset_ball hr.le)) isOpen_ball, hu⟩

end Complex
