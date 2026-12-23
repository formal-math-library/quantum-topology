/-
Subsequences of functions which are Lipschitz on balls.
-/
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Subsequences of functions which are Lipschitz on balls

A sequence of functions which on each ball is, from some index on, bounded and Lipschitz with one
constant has a subsequence which converges uniformly on all balls.

## Main result

* `exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith`
-/

open Filter Metric Set
open scoped NNReal Topology

/-- **A sequence of functions which are bounded and Lipschitz on each ball** from some index on has
a subsequence which converges uniformly on all balls. -/
theorem exists_subseq_tendstoUniformlyOn_of_lipschitzOnWith {E F : Type*}
    [SeminormedAddCommGroup E] [ProperSpace E] [SeminormedAddCommGroup F] [ProperSpace F]
    {f : ℕ → E → F} (hf : ∀ K : ℝ, ∃ C : ℝ≥0, ∀ᶠ n in atTop,
      (∀ x ∈ closedBall 0 K, ‖f n x‖ ≤ C) ∧ LipschitzOnWith C (f n) (closedBall 0 K)) :
    ∃ (s : ℕ → ℕ) (g : E → F), StrictMono s ∧
      ∀ K, TendstoUniformlyOn (fun n => f (s n)) g atTop (closedBall 0 K) := by
  let u : Ultrafilter ℕ := hyperfilter ℕ
  have hu : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  choose C hC using hf
  -- the limit
  have h1 (x : E) : ∃ y, Tendsto (fun n => f n x) u (𝓝 y) := by
    have h : closedBall 0 (C ‖x‖ : ℝ) ∈ u.map fun n => f n x :=
      ((hC ‖x‖).filter_mono hu).mono fun n hn =>
        mem_closedBall_zero_iff.2 (hn.1 x (mem_closedBall_zero_iff.2 le_rfl))
    obtain ⟨y, -, hy⟩ := (isCompact_closedBall (0 : F) (C ‖x‖)).ultrafilter_le_nhds' _ h
    exact ⟨y, hy⟩
  choose g hg using h1
  have h2 (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ n in (u : Filter ℕ), ∀ x ∈ closedBall 0 K, dist (g x) (f n x) < ε := by
    have hgK : ∀ x ∈ closedBall 0 K, ∀ y ∈ closedBall 0 K, dist (g x) (g y) ≤ C K * dist x y :=
      fun x hx y hy => le_of_tendsto ((hg x).dist (hg y)) <| by
        filter_upwards [(hC K).filter_mono hu] with n hn using hn.2.dist_le_mul x hx y hy
    obtain ⟨t, hts, ht, htK⟩ := (isCompact_closedBall (0 : E) K).finite_cover_balls
      (show 0 < ε / (3 * (C K + 1)) by positivity)
    filter_upwards [(hC K).filter_mono hu, (ht.eventually_all).2 fun y _ =>
      Metric.tendsto_nhds.1 (hg y) (ε / 3) (by positivity)] with n hn hn' x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (htK hx)
    have h3 : C K * dist x y ≤ ε / 3 := by
      have h := (lt_div_iff₀ (by positivity)).1 (mem_ball.1 hxy)
      nlinarith [dist_nonneg (x := x) (y := y)]
    have h4 := hgK x hx y (hts hy)
    have h5 := hn.2.dist_le_mul y (hts hy) x hx
    have h6 := hn' y hy
    rw [dist_comm] at h6
    rw [dist_comm y x] at h5
    linarith [dist_triangle4 (g x) (g y) (f n y) (f n x)]
  obtain ⟨s, hs, hsg⟩ := extraction_forall_of_frequently fun m : ℕ =>
    ((h2 m (show (0 : ℝ) < 1 / (m + 1) by positivity)).frequently.filter_mono hu)
  refine ⟨s, g, hs, fun K => Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop K] with m hm hmK x hx
  exact (hsg m x (closedBall_subset_closedBall hmK hx)).trans hm
