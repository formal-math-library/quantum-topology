import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Holomorphic functions with a branch point on the unit circle

The square root of `1 - z / v`, for a point `v` of the unit circle, is continuous on the closed unit
disk, holomorphic inside, and smooth at every point of the circle except `v`. It shows what
smoothness up to the boundary asks of a holomorphic disk or polygon.

## Main results

* `ComplementaryLemmas.HolomorphicPolygon.exists_branchPoint`: the function.
-/

namespace ComplementaryLemmas.HolomorphicPolygon

open Asymptotics Complex Filter Metric Set Topology

open scoped ComplexConjugate ContDiff

variable {v z : ℂ}

/-- At a point `z` of the closed disk other than `v` the number `1 - z / v` has positive real
part. -/
theorem re_one_sub_mul_conj_pos (hv : ‖v‖ = 1) (hz : ‖z‖ ≤ 1) (hne : z ≠ v) :
    0 < (1 - z * conj v).re := by
  have h1 : ‖z * conj v‖ ≤ 1 := by rwa [norm_mul, norm_conj, hv, mul_one]
  rw [sub_re, one_re, sub_pos]
  refine lt_of_le_of_ne ((re_le_norm _).trans h1) fun h => hne ?_
  have h2 : z * conj v = 1 := by
    have h3 : ‖z * conj v‖ = (z * conj v).re :=
      le_antisymm (h1.trans h.ge) (re_le_norm _)
    rw [← re_add_im (z * conj v), (abs_re_eq_norm.1 (by rw [h3, h, abs_one])), h]
    simp
  calc z = z * (conj v * v) := by rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, hv]; simp
    _ = v := by rw [← mul_assoc, h2, one_mul]

/-- **A branch point on the circle.** For every point `v` of the unit circle there is a function
that is continuous on the closed disk, holomorphic inside and smooth on the closed disk without `v`,
but no function with the same values on the closed disk is differentiable at `v`. -/
theorem exists_branchPoint (hv : ‖v‖ = 1) :
    ∃ f : ℂ → ℂ, ContinuousOn f (closedBall 0 1) ∧ DifferentiableOn ℂ f (ball 0 1) ∧
      ContDiffOn ℝ ∞ f (closedBall 0 1 \ {v}) ∧
      ∀ g : ℂ → ℂ, EqOn g f (closedBall 0 1) →
        ¬ DifferentiableWithinAt ℝ g (closedBall 0 1) v := by
  have hvv : v * conj v = 1 := by rw [mul_conj, normSq_eq_norm_sq, hv]; simp
  have ha (z : ℂ) (hz : ‖z‖ ≤ 1) (hne : z ≠ v) :
      AnalyticAt ℂ (fun z => (1 - z * conj v) ^ (1 / 2 : ℂ)) z :=
    (by fun_prop : AnalyticAt ℂ (fun z => 1 - z * conj v) z).cpow analyticAt_const
      (Or.inl (re_one_sub_mul_conj_pos hv hz hne))
  refine ⟨fun z => (1 - z * conj v) ^ (1 / 2 : ℂ), fun z hz => ?_, fun z hz => ?_, fun z hz => ?_,
    fun g hg h => ?_⟩
  · refine ContinuousAt.continuousWithinAt (ContinuousAt.comp (g := fun w : ℂ => w ^ (1 / 2 : ℂ))
      (continuousAt_cpow_const_of_re_pos (Or.inl ?_) (by norm_num)) (by fun_prop))
    rcases eq_or_ne z v with rfl | hne
    · rw [hvv, sub_self, zero_re]
    · exact (re_one_sub_mul_conj_pos hv (mem_closedBall_zero_iff.1 hz) hne).le
  · have hz1 := mem_ball_zero_iff.1 hz
    exact (ha z hz1.le (by rintro rfl; exact hz1.ne hv)).differentiableAt.differentiableWithinAt
  · exact ((ha z (mem_closedBall_zero_iff.1 hz.1) hz.2).contDiffAt.restrict_scalars
      ℝ).contDiffWithinAt
  · have hv1 : v ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hv.le
    have ht : Tendsto (fun t : ℝ => (1 - t : ℝ) • v) (𝓝[>] 0) (𝓝[closedBall 0 1] v) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun t : ℝ => (1 - t : ℝ) • v) (𝓝 0) (𝓝 ((1 - 0 : ℝ) • v)) :=
          Continuous.tendsto (by fun_prop) 0
        rw [sub_zero, one_smul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
        rw [mem_closedBall_zero_iff, norm_smul, hv, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (by linarith [ht.2])]
        linarith [ht.1]
    have hO := h.isBigO_sub.comp_tendsto ht
    obtain ⟨C, hC⟩ := hO.bound
    have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ C * √t := by
      filter_upwards [hC, Ioo_mem_nhdsGT (zero_lt_one' ℝ), ht.eventually self_mem_nhdsWithin]
        with t h1 h2 h3
      have h4 : g ((1 - t : ℝ) • v) = (t : ℂ) ^ (1 / 2 : ℂ) := by
        rw [hg h3]
        simp only
        rw [real_smul, mul_assoc, hvv, mul_one, ofReal_sub, ofReal_one, sub_sub_cancel]
      have h5 : g v = 0 := by
        rw [hg hv1]
        simp [hvv]
      have h6 : ‖g ((1 - t : ℝ) • v) - g v‖ ≤ C * ‖(1 - t : ℝ) • v - v‖ := h1
      have h7 : (1 - t : ℝ) • v - v = (-t : ℝ) • v := by module
      rw [h4, h5, sub_zero, norm_cpow_eq_rpow_re_of_pos h2.1, h7, norm_smul, hv, mul_one, norm_neg,
        Real.norm_of_nonneg h2.1.le, show (1 / 2 : ℂ).re = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow] at h6
      have h8 : √t * √t = t := Real.mul_self_sqrt h2.1.le
      have h9 : 0 < √t := Real.sqrt_pos.2 h2.1
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_right h h9]
    have h0 : Tendsto (fun t : ℝ => C * √t) (𝓝[>] 0) (𝓝 (C * √0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto h0 hs
    simp at this
    linarith

end ComplementaryLemmas.HolomorphicPolygon
