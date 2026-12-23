/-
Continuous periodic functions are bounded, bounded away from zero if they do not vanish, and
uniformly continuous.
-/
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform bounds for continuous periodic functions

A continuous function on the real line with a period `L > 0`, with values in a normed group, is
bounded; if it vanishes nowhere its norm has a positive lower bound; and it is uniformly
continuous.

* `Function.Periodic.exists_forall_norm_le`: boundedness.
* `Function.Periodic.exists_pos_forall_le_norm`: the positive lower bound.
* `Function.Periodic.exists_pos_forall_abs_sub_le_imp`: uniform continuity.
-/

/-- A continuous periodic function on the real line is bounded. -/
theorem Function.Periodic.exists_forall_norm_le {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    {L : ℝ} (hper : Function.Periodic f L) (hL : 0 < L) (hf : Continuous f) :
    ∃ M : ℝ, ∀ t, ‖f t‖ ≤ M := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.1 (hper.isBounded_of_continuous hL.ne' hf)
  exact ⟨M, fun t => hM _ (Set.mem_range_self t)⟩

/-- The norm of a continuous periodic function on the real line that vanishes nowhere has a
positive lower bound. -/
theorem Function.Periodic.exists_pos_forall_le_norm {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {L : ℝ} (hper : Function.Periodic f L) (hL : 0 < L) (hf : Continuous f)
    (hne : ∀ t, f t ≠ 0) : ∃ m : ℝ, 0 < m ∧ ∀ t, m ≤ ‖f t‖ := by
  obtain ⟨y, ⟨t₀, rfl⟩, hy⟩ := (hper.compact_of_continuous hL.ne' hf).exists_isMinOn
    (Set.range_nonempty f) continuous_norm.continuousOn
  exact ⟨‖f t₀‖, norm_pos_iff.2 (hne t₀), fun t => isMinOn_iff.1 hy _ (Set.mem_range_self t)⟩

/-- A continuous periodic function on the real line is uniformly continuous: for every `η > 0`
there is `w > 0` such that `‖f s - f t‖ ≤ η` whenever `|s - t| ≤ w`. -/
theorem Function.Periodic.exists_pos_forall_abs_sub_le_imp {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} {L : ℝ} (hper : Function.Periodic f L) (hL : 0 < L) (hf : Continuous f) {η : ℝ}
    (hη : 0 < η) : ∃ w : ℝ, 0 < w ∧ ∀ s t, |s - t| ≤ w → ‖f s - f t‖ ≤ η := by
  -- uniform continuity on three periods
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1
    ((isCompact_Icc (a := -L) (b := 2 * L)).uniformContinuousOn_of_continuous hf.continuousOn)
    η hη
  refine ⟨min δ L, lt_min hδ hL, fun s t hst => ?_⟩
  -- shift both points by the same number of periods, so that the first lands in `[0, L)`
  have h0 := Int.sub_floor_div_mul_nonneg s hL
  have h1 := Int.sub_floor_div_mul_lt s hL
  have hsub : s - ⌊s / L⌋ * L - (t - ⌊s / L⌋ * L) = s - t := by ring
  have habs := abs_le.1 (hst.trans (min_le_right δ L))
  have hdist : dist (s - ⌊s / L⌋ * L) (t - ⌊s / L⌋ * L) ≤ δ := by
    rw [Real.dist_eq, hsub]
    exact hst.trans (min_le_left δ L)
  have key := h (s - ⌊s / L⌋ * L) ⟨by linarith, by linarith⟩ (t - ⌊s / L⌋ * L)
    ⟨by linarith [habs.1, habs.2], by linarith [habs.1, habs.2]⟩ hdist
  rwa [hper.sub_int_mul_eq, hper.sub_int_mul_eq, dist_eq_norm] at key
