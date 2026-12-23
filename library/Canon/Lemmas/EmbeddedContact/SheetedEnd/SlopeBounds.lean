/-
Estimates of the slopes of holomorphic curves near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.Ends.LoopNorm
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Slopes
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Estimates of the slopes

Close to the cylinder over a closed orbit the slopes of complex graphs are bounded by their
derivatives in the direction of the angle, and the densities of energy and action from below.

## Main results

* `EmbeddedContact.Ends.IsFibredTube.exists_slope_bounds`: the estimates.
-/

open Complex
open scoped ContDiff RealInnerProductSpace

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- **Estimates of the slopes** close to the cylinder over the orbit. -/
theorem IsFibredTube.exists_slope_bounds (hK : IsFibredTube K) : ∃ C > 0, ∀ δ > 0, ∃ ε > 0,
    ∀ (θ : ℝ) (z : ℂ) (L : ℝ × ℝ →L[ℝ] ℂ), ‖z‖ ≤ ε → IsComplexSlope K (θ, z) L →
      ‖L‖ ≤ C * (‖L (0, 1)‖ + ‖z‖) ∧
      ‖L (0, 1)‖ ^ 2 / 2 - C * ‖z‖ ^ 2 ≤ ⟪L (1, 0), -I * L (0, 1)⟫ ∧
      ‖-I * L (0, 1) - normalTerm K θ z‖ ^ 2 / 2 - δ * ‖z‖ ^ 2 ≤
        ⟪L (1, 0), -I * L (0, 1) - normalTerm K θ z⟫ := by
  obtain ⟨C, hC⟩ := hK.exists_norm_slope_le
  obtain ⟨M, hM⟩ := exists_norm_le_of_periodic hK.isSymmetricLoop.contDiff.continuous
    hK.isSymmetricLoop.periodic
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨(2 * M + 4) ^ 2, by positivity, fun δ hδ => ?_⟩
  set η := min (1 / 16) (min δ 1 / (5 * M + 2)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : η ≤ 1 / 16 := min_le_left _ _
  have hη2 : η * (5 * M + 2) ≤ min δ 1 := by
    rw [← le_div_iff₀ (by positivity)]
    exact min_le_right _ _
  refine ⟨min 1 (η / (|C| + 1)), by positivity, fun θ z L hz hL => ?_⟩
  have h1 : ‖L (1, 0) + I * L (0, 1) + normalTerm K θ z‖ ≤ η * (‖z‖ + ‖L‖) := by
    refine (hC θ z L (hz.trans (min_le_left _ _)) hL).trans ?_
    have h2 : (|C| + 1) * ‖z‖ ≤ η := by
      rw [← le_div_iff₀' (by positivity)]
      exact hz.trans (min_le_right _ _)
    refine mul_le_mul_of_nonneg_right (le_trans ?_ h2) (by positivity)
    exact mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (norm_nonneg z)
  have h2 : ‖L‖ ≤ ‖L (1, 0)‖ + ‖L (0, 1)‖ := by
    refine L.opNorm_le_bound (by positivity) fun v => ?_
    have h3 : v = v.1 • ((1, 0) : ℝ × ℝ) + v.2 • (0, 1) := by ext <;> simp
    calc ‖L v‖ = ‖v.1 • L (1, 0) + v.2 • L (0, 1)‖ := by
          rw [← map_smul, ← map_smul, ← map_add, ← h3]
      _ ≤ ‖v.1‖ * ‖L (1, 0)‖ + ‖v.2‖ * ‖L (0, 1)‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_smul, norm_smul])
      _ ≤ ‖v‖ * ‖L (1, 0)‖ + ‖v‖ * ‖L (0, 1)‖ := by
          gcongr
          exacts [norm_fst_le v, norm_snd_le v]
      _ = _ := by ring
  have h3 : ‖normalTerm K θ z‖ ≤ M * ‖z‖ := ContinuousLinearMap.le_of_opNorm_le _ (hM θ) z
  set p := L (1, 0)
  set q := L (0, 1)
  set S := normalTerm K θ z
  obtain ⟨r, hr⟩ : ∃ r, r = p + I * q + S := ⟨_, rfl⟩
  rw [← hr] at h1
  have hp : p = r + (-I * q - S) := by rw [hr]; ring
  have hq : ‖-I * q‖ = ‖q‖ := by simp
  have h4 : ‖p‖ ≤ ‖r‖ + (‖q‖ + M * ‖z‖) := by
    rw [hp]
    refine (norm_add_le _ _).trans (add_le_add_right ((norm_sub_le _ _).trans ?_) _)
    rw [hq]
    gcongr
  have h5 : ‖L‖ ≤ 3 * ‖q‖ + (2 * M + 1) * ‖z‖ := by
    have := mul_le_mul_of_nonneg_right hη1 (add_nonneg (norm_nonneg z) (norm_nonneg L))
    nlinarith [norm_nonneg z, norm_nonneg L, norm_nonneg q, mul_nonneg hM0 (norm_nonneg z)]
  have h6 : ‖r‖ ≤ η * (3 * ‖q‖ + (2 * M + 2) * ‖z‖) :=
    h1.trans (mul_le_mul_of_nonneg_left (by linarith) hη0.le)
  have hz0 := norm_nonneg z
  have hq0 := norm_nonneg q
  refine ⟨h5.trans ?_, ?_, ?_⟩
  · nlinarith [mul_nonneg hM0 hq0, mul_nonneg hM0 hz0, mul_nonneg (mul_nonneg hM0 hM0) hq0,
      mul_nonneg (mul_nonneg hM0 hM0) hz0]
  · have h7 : ⟪p, -I * q⟫ = ⟪r, -I * q⟫ + ‖q‖ ^ 2 - ⟪S, -I * q⟫ := by
      rw [hp, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq, hq]
      ring
    have h8 := (abs_le.1 (abs_real_inner_le_norm r (-I * q))).1
    have h9 := (abs_le.1 (abs_real_inner_le_norm S (-I * q))).2
    rw [hq] at h8 h9
    have h10 : ‖r‖ ≤ 1 / 16 * (3 * ‖q‖ + (2 * M + 2) * ‖z‖) := h6.trans (by gcongr)
    have h11 : (‖r‖ + ‖S‖) * ‖q‖ ≤ (3 / 16 * ‖q‖ + (2 * M + 4) * ‖z‖) * ‖q‖ :=
      mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hM0 hz0]) hq0
    linarith [sq_nonneg ((2 * M + 4) * ‖z‖ - ‖q‖ / 2), sq_nonneg ‖q‖]
  · have h7 : ⟪p, -I * q - S⟫ = ⟪r, -I * q - S⟫ + ‖-I * q - S‖ ^ 2 := by
      rw [hp, inner_add_left, real_inner_self_eq_norm_sq]
    have h8 := (abs_le.1 (abs_real_inner_le_norm r (-I * q - S))).1
    have h9 : ‖q‖ ≤ ‖-I * q - S‖ + M * ‖z‖ := by
      rw [← hq]
      linarith [norm_sub_norm_le (-I * q) S]
    set a := ‖-I * q - S‖
    have ha0 : 0 ≤ a := norm_nonneg _
    have h10 : ‖r‖ ≤ 3 / 16 * a + min δ 1 * ‖z‖ := by
      calc ‖r‖ ≤ η * (3 * a + (5 * M + 2) * ‖z‖) :=
            h6.trans (mul_le_mul_of_nonneg_left (by linarith) hη0.le)
        _ = 3 * η * a + η * (5 * M + 2) * ‖z‖ := by ring
        _ ≤ 3 / 16 * a + min δ 1 * ‖z‖ := by
            gcongr
            linarith
    have h11 : min δ 1 ^ 2 ≤ δ := by
      have h12 : 0 ≤ min δ 1 := by positivity
      nlinarith [min_le_left δ 1, min_le_right δ 1]
    have h12 := mul_le_mul_of_nonneg_right h10 ha0
    have h13 := mul_le_mul_of_nonneg_right h11 (sq_nonneg ‖z‖)
    linarith [sq_nonneg (min δ 1 * ‖z‖ - a / 2), sq_nonneg a]

end EmbeddedContact.Ends
