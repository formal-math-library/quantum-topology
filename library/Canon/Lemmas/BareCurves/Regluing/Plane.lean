/-
Lemmas only: diffeomorphisms of the plane with a given Laurent tail.
-/
import Canon.Lemmas.BareCurves.Regluing.Basic
import Canon.Lemmas.Knot.SmoothIsotopyExtension

/-!
# Diffeomorphisms of the plane with a given Laurent tail

## Main result

* `BareCurves.eventually_exists_diffeomorph_plane`: a small Laurent tail, cut off near the origin,
  is the difference of a diffeomorphism of the plane and the identity.
-/

open Manifold Metric Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- The derivative of the cut-off function is bounded. -/
theorem exists_norm_fderiv_tailCutoff_le : ∃ M, ∀ z, ‖fderiv ℝ tailCutoff z‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (contDiff_tailCutoff.continuous_fderiv (by simp)).continuousOn
  refine ⟨M, fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ 1
  · exact hM z (mem_closedBall_zero_iff.2 hz)
  · have h : tailCutoff =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hz)] with w hw
      exact tailCutoff_of_ge (by linarith [show 1 < ‖w‖ from hw])
    rw [h.fderiv_eq, fderiv_const_apply, norm_zero]
    exact (norm_nonneg _).trans (hM 0 (by simp))

/-- **A diffeomorphism of the plane** that is the identity near the origin and has a given small
Laurent tail. -/
theorem eventually_exists_diffeomorph_plane (C : ℝ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ k : ℂ → ℂ,
    DifferentiableOn ℂ k (ball 0 1) → (∀ u, ‖u‖ ≤ 1 / 2 → ‖k u‖ ≤ C * r) →
      ∃ H : ℂ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ, ∀ z, H z = z + tailCutoff z • k (r / z) := by
  obtain ⟨M, hM⟩ := exists_norm_fderiv_tailCutoff_le
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (M * C + 16 * C) * r < 1 / 2 := by
    refine nhdsWithin_le_nhds ?_
    have h2 : ContinuousAt (fun r : ℝ => (M * C + 16 * C) * r) 0 := by fun_prop
    exact h2.eventually_lt continuousAt_const (by norm_num)
  filter_upwards [h1, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 16 by norm_num)] with r hr hr' k hk hkC
  set K : ℂ → ℂ := fun z => k (r / z)
  have hn {z : ℂ} (hz : 1 / 8 ≤ ‖z‖) : ‖(r : ℂ) / z‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr'.1.le, div_le_iff₀ (by linarith)]
    linarith [hr'.2]
  have hKd {z : ℂ} (hz : 1 / 8 ≤ ‖z‖) : DifferentiableAt ℂ K z := by
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (r : ℂ) / z) z :=
      (differentiableAt_const _).div differentiableAt_id (norm_pos_iff.1 (by linarith))
    exact (hk.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      ((hn hz).trans_lt one_half_lt_one)))).comp z h2
  have hK {z : ℂ} (hz : 1 / 8 ≤ ‖z‖) : ‖K z‖ ≤ C * r := hkC _ (hn hz)
  have h0 {z : ℂ} (hz : ‖z‖ < 1 / 4) : (fun z => tailCutoff z • K z) =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    rw [tailCutoff_of_le (by linarith [show ‖w‖ < 1 / 4 from hw]), zero_smul]
  have hE : ContDiff ℝ ∞ fun z => tailCutoff z • K z := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge ‖z‖ (1 / 4) with hz | hz
    · exact contDiffAt_const.congr_of_eventuallyEq (h0 hz)
    · have h2 : IsOpen {z : ℂ | 1 / 8 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      have h3 : DifferentiableOn ℂ K {z : ℂ | 1 / 8 < ‖z‖} := fun z hz =>
        (hKd (le_of_lt hz)).differentiableWithinAt
      exact contDiff_tailCutoff.contDiffAt.smul (((h3.contDiffOn h2).contDiffAt
        (h2.mem_nhds (by simpa using by linarith))).restrict_scalars ℝ)
  have hL : LipschitzWith (1 / 2) fun z => tailCutoff z • K z := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (hE.differentiable (by simp)) fun z => ?_
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rcases lt_or_ge ‖z‖ (1 / 4) with hz | hz
    · rw [(h0 hz).fderiv_eq, fderiv_const_apply, norm_zero]
      norm_num
    · have hz' : 1 / 8 ≤ ‖z‖ := by linarith
      have h2 := (contDiff_tailCutoff.differentiable (by simp) z).hasFDerivAt.smul
        ((hKd hz').hasFDerivAt.restrictScalars ℝ)
      have h3 : ‖deriv K z‖ ≤ C * r / (1 / 16) := by
        have h4 {w : ℂ} (hw : w ∈ closedBall z (1 / 16)) : 1 / 8 ≤ ‖w‖ := by
          have := norm_sub_norm_le z w
          rw [norm_sub_rev, ← dist_eq_norm] at this
          linarith [mem_closedBall.1 hw]
        refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) ?_ fun w hw =>
          hK (h4 (sphere_subset_closedBall hw))
        exact DifferentiableOn.diffContOnCl_ball (U := closedBall z (1 / 16)) (fun w hw =>
          (hKd (h4 hw)).differentiableWithinAt) subset_rfl
      have h4 : fderiv ℝ (fun z => tailCutoff z • K z) z = _ := h2.fderiv
      have h5 : ‖tailCutoff z • (fderiv ℂ K z).restrictScalars ℝ‖ ≤ 1 * (C * r / (1 / 16)) := by
        rw [norm_smul, ContinuousLinearMap.norm_restrictScalars, ← norm_deriv_eq_norm_fderiv]
        exact mul_le_mul (norm_tailCutoff_le z) h3 (norm_nonneg _) zero_le_one
      have h6 : ‖(fderiv ℝ tailCutoff z).smulRight (K z)‖ ≤ M * (C * r) := by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        exact mul_le_mul (hM z) (hK hz') (norm_nonneg _) ((norm_nonneg _).trans (hM z))
      rw [h4]
      refine (norm_add_le _ _).trans ((add_le_add h5 h6).trans (le_trans (le_of_eq ?_) hr.le))
      ring
  exact ⟨SmoothPerturbation.diffeomorph _ hL (by norm_num) hE, fun z => rfl⟩

end BareCurves
