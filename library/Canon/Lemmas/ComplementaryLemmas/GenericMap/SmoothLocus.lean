/-
No regular level set of a smooth function contains a cusp.
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functions that are constant along a cusp

If a smooth function is constant on the path `p + s³ • v + s² • u`, `s > 0`, then its derivative at
`p` vanishes on `u` and on `v`. So no regular level set of a smooth function contains such a path.
-/

open Asymptotics Filter
open scoped Topology

namespace ComplementaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ} {p : E}

/-- The linear approximation of a `C²` function has an error of second order. -/
theorem isBigO_sub_fderiv (hh : ContDiffAt ℝ 2 h p) :
    (fun q => h q - h p - fderiv ℝ h p (q - p)) =O[𝓝 p] fun q => ‖q - p‖ ^ 2 := by
  obtain ⟨C, hC⟩ := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).isBigO_sub.bound
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hC.and ((hh.of_le (m := 1) (by norm_num)).eventually (by simp)))
  refine IsBigO.of_bound |C| (Metric.eventually_nhds_iff_ball.2 ⟨δ, hδ, fun q hq => ?_⟩)
  have hs {z : E} (hz : z ∈ Metric.closedBall p ‖q - p‖) : z ∈ Metric.ball p δ :=
    Metric.closedBall_subset_ball (dist_eq_norm q p ▸ hq) hz
  refine ((convex_closedBall p ‖q - p‖).norm_image_sub_le_of_norm_fderiv_le'
    (C := |C| * ‖q - p‖) (fun z hz => (hb z (hs hz)).2.differentiableAt (by norm_num))
    (fun z hz => ((hb z (hs hz)).1.trans (mul_le_mul (le_abs_self C) ?_ (norm_nonneg _)
      (abs_nonneg C)))) (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [dist_eq_norm])).trans_eq ?_
  · rw [← dist_eq_norm]
    exact hz
  · rw [norm_pow, norm_norm]
    ring

/-- The derivative of a function that is constant along a cusp vanishes on its plane. -/
theorem fderiv_eq_zero_of_cusp {u v : E} (hh : ContDiffAt ℝ 2 h p)
    (he : ∀ᶠ s in 𝓝[>] (0 : ℝ), h (p + (s ^ 3 • v + s ^ 2 • u)) = h p) :
    fderiv ℝ h p u = 0 ∧ fderiv ℝ h p v = 0 := by
  have hs (n : ℕ) : Tendsto (fun s : ℝ => s ^ (n + 1)) (𝓝[>] 0) (𝓝 0) :=
    ((continuous_pow (n + 1)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hx : (fun s : ℝ => s ^ 3 • v + s ^ 2 • u) =O[𝓝[>] 0] fun s => s ^ 2 := by
    refine IsBigO.of_bound (‖v‖ + ‖u‖) ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_pow, norm_pow, Real.norm_of_nonneg hs.1.le, add_mul,
      mul_comm ‖u‖, mul_comm ‖v‖]
    gcongr ?_ * ‖v‖ + _
    exact pow_le_pow_of_le_one hs.1.le hs.2.le (by norm_num)
  have hp : Tendsto (fun s : ℝ => p + (s ^ 3 • v + s ^ 2 • u)) (𝓝[>] 0) (𝓝 p) := by
    simpa using (hx.trans_tendsto (hs 1)).const_add p
  have h4 : (fun s : ℝ => s ^ 3 * fderiv ℝ h p v + s ^ 2 * fderiv ℝ h p u) =O[𝓝[>] 0]
      fun s => s ^ 4 := by
    have h5 := ((isBigO_sub_fderiv hh).comp_tendsto hp).trans
      ((hx.norm_left.pow 2).congr_left fun s => by simp)
    refine h5.neg_left.congr' (he.mono fun s hs => ?_) (Eventually.of_forall fun s => by ring)
    simp [hs]
  have hu : fderiv ℝ h p u = 0 := by
    have h5 : (fun s : ℝ => s ^ 1 * fderiv ℝ h p v + fderiv ℝ h p u) =O[𝓝[>] 0] fun s => s ^ 2 := by
      refine ((isBigO_refl (fun s : ℝ => (s ^ 2)⁻¹) _).mul h4).congr' ?_ ?_ <;>
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        field_simp
    simpa using tendsto_nhds_unique (((hs 0).mul_const _).add_const _) (h5.trans_tendsto (hs 1))
  have hv : (fun _ : ℝ => fderiv ℝ h p v) =O[𝓝[>] 0] fun s => s ^ 1 := by
    simp only [hu, mul_zero, add_zero] at h4
    refine ((isBigO_refl (fun s : ℝ => (s ^ 3)⁻¹) _).mul h4).congr' ?_ ?_ <;>
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      field_simp
  exact ⟨hu, tendsto_nhds_unique tendsto_const_nhds (hv.trans_tendsto (hs 0))⟩

end ComplementaryLemmas
