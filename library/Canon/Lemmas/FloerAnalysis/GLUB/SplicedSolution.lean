import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The solution near a spliced configuration

The equation of gluing, completed by the normalisations of the centres, is a map `N` between
Banach spaces whose linearisation at zero is invertible with inverse bounded by `M` and whose
distance from it is Lipschitz of constant `c`, with `M * c ≤ 1 / 2`.  It has then exactly one
small zero, of size at most `2 M ‖N 0‖`.

## Main statements

* `FloerAnalysis.GLUB.norm_sub_le_of_approximatesLinearOn`: the a priori bound.
* `FloerAnalysis.GLUB.existsUnique_zero`: the small zero.
* `FloerAnalysis.GLUB.norm_le_of_absorption`: a zero with quadratically small remainder is small.
-/

open Metric Set
open scoped NNReal

namespace FloerAnalysis.GLUB

variable {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Where `N` differs from the invertible `e` by a map of Lipschitz constant `c`, with
`M * c ≤ 1 / 2`, distances are bounded by `2 M` times the distances of the values. -/
theorem norm_sub_le_of_approximatesLinearOn {N : W → E} {e : W ≃L[ℝ] E} {s : Set W} {c : ℝ≥0}
    {M : ℝ} (hN : ApproximatesLinearOn N (e : W →L[ℝ] E) s c)
    (hM : ‖(e.symm : E →L[ℝ] W)‖ ≤ M) (hMc : M * c ≤ 1 / 2) {x y : W} (hx : x ∈ s) (hy : y ∈ s) :
    ‖x - y‖ ≤ 2 * M * ‖N x - N y‖ := by
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ hM (e (x - y))
  have h2 : ‖N x - N y - e (x - y)‖ ≤ c * ‖x - y‖ := hN x hx y hy
  have h3 := norm_sub_norm_le (e (x - y)) (N x - N y)
  rw [norm_sub_rev (e (x - y))] at h3
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1
  nlinarith [norm_nonneg (x - y), (norm_nonneg _).trans hM]

/-- A map close to an invertible operator on the ball of radius `r` and with
`2 M ‖N 0‖ ≤ r` has exactly one zero in that ball, and it has norm at most `2 M ‖N 0‖`. -/
theorem existsUnique_zero [CompleteSpace W] {N : W → E} {e : W ≃L[ℝ] E} {r : ℝ} {c : ℝ≥0}
    {M : ℝ} (hN : ApproximatesLinearOn N (e : W →L[ℝ] E) (closedBall 0 r) c)
    (hM : ‖(e.symm : E →L[ℝ] W)‖ ≤ M) (hMc : M * c ≤ 1 / 2) (h0 : 2 * M * ‖N 0‖ ≤ r) :
    ∃ η : W, ‖η‖ ≤ 2 * M * ‖N 0‖ ∧ N η = 0 ∧ ∀ ξ : W, ‖ξ‖ ≤ r → N ξ = 0 → ξ = η := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have hr : 0 ≤ r := le_trans (by positivity) h0
  rcases hM0.eq_or_lt with hMz | hMpos
  · have : Subsingleton W := ⟨fun x y => by
      have h := ContinuousLinearMap.le_of_opNorm_le _ hM (e (x - y))
      rw [← hMz, zero_mul, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.symm_apply_apply] at h
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h)⟩
    have : Subsingleton E := e.symm.injective.subsingleton
    exact ⟨0, by simp [Subsingleton.elim (N 0) 0], Subsingleton.elim _ _,
      fun ξ _ _ => Subsingleton.elim _ _⟩
  let f' : (e : W →L[ℝ] E).NonlinearRightInverse :=
    { toFun := e.symm
      nnnorm := ⟨M, hM0⟩
      bound' := fun y => ContinuousLinearMap.le_of_opNorm_le _ hM y
      right_inv' := e.apply_symm_apply }
  set ρ := 2 * M * ‖N 0‖ with hρ
  have hρr : closedBall (0 : W) ρ ⊆ closedBall 0 r := closedBall_subset_closedBall h0
  obtain ⟨η, hη, hNη⟩ := hN.surjOn_closedBall_of_nonlinearRightInverse f'
    (b := 0) (by positivity : (0 : ℝ) ≤ ρ) hρr (show (0 : E) ∈ closedBall (N 0)
      (((f'.nnnorm : ℝ)⁻¹ - c) * ρ) by
      simp only [mem_closedBall, dist_zero_left, f']
      have : (c : ℝ) ≤ M⁻¹ / 2 := by
        rw [le_div_iff₀ two_pos, ← one_div, le_div_iff₀ hMpos]; linarith
      calc ‖N 0‖ = M⁻¹ / 2 * ρ := by rw [hρ]; field_simp
        _ ≤ (M⁻¹ - c) * ρ := mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨η, by simpa using hη, hNη, fun ξ hξ hNξ => ?_⟩
  have := norm_sub_le_of_approximatesLinearOn hN hM hMc (x := ξ) (y := η) (by simpa using hξ)
    (hρr hη)
  simpa [hNη, hNξ, sub_eq_zero] using this

/-- Absorption: a zero whose nonlinear remainder is at most `δ` times its norm, with
`M * δ ≤ 1 / 2`, has norm at most `2 M ‖N 0‖`, however large it was supposed to be. -/
theorem norm_le_of_absorption {N : W → E} {e : W ≃L[ℝ] E} {M δ : ℝ} {η : W}
    (hM : ‖(e.symm : E →L[ℝ] W)‖ ≤ M) (hη : N η = 0)
    (hR : ‖N η - N 0 - e η‖ ≤ δ * ‖η‖) (hMδ : M * δ ≤ 1 / 2) :
    ‖η‖ ≤ 2 * M * ‖N 0‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans hM
  have h1 := ContinuousLinearMap.le_of_opNorm_le _ hM (e η)
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1
  rw [hη, zero_sub] at hR
  have h2 := norm_sub_norm_le (e η) (-N 0)
  rw [norm_sub_rev, norm_neg] at h2
  nlinarith [norm_nonneg η]

end FloerAnalysis.GLUB
