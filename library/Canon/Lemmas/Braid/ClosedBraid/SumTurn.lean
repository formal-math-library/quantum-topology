import Canon.Lemmas.Braid.ClosedBraid.SumLoop
import Canon.Lemmas.Analysis.SmoothTransition

/-!
# The half turn of the last letter of the model loop

The angle `Braid.sumTurn θ = π · S (S (3 θ / π - 5))`, with `S` the smooth transition, is less
than `π / 2` before the angle `11 π / 6` of the loop, equal to `π / 2` there, where it has the
derivative `12`, and greater than `π / 2` after it.
-/

namespace Braid

/-- The argument of the smooth transitions is `1 / 2` at the middle of the crossing. -/
theorem sumTurn_arg : 3 * (11 * Real.pi / 6) / Real.pi - 5 = 1 / 2 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

theorem cos_sumTurn_pos {θ : ℝ} (h : θ < 11 * Real.pi / 6) : 0 < Real.cos (sumTurn θ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 3 * θ / Real.pi - 5 < 1 / 2 := by
    rw [← sumTurn_arg]
    gcongr
  have h2 : Real.smoothTransition (Real.smoothTransition (3 * θ / Real.pi - 5)) < 1 / 2 :=
    Real.smoothTransition_lt_half (Real.smoothTransition_lt_half h1)
  have h3 := Real.smoothTransition.nonneg (Real.smoothTransition (3 * θ / Real.pi - 5))
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
  · have : 0 ≤ sumTurn θ := mul_nonneg hpi.le h3
    linarith
  · unfold sumTurn
    nlinarith

theorem cos_sumTurn_neg {θ : ℝ} (h : 11 * Real.pi / 6 < θ) : Real.cos (sumTurn θ) < 0 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 1 / 2 < 3 * θ / Real.pi - 5 := by
    rw [← sumTurn_arg]
    gcongr
  have h2 : 1 / 2 < Real.smoothTransition (Real.smoothTransition (3 * θ / Real.pi - 5)) :=
    Real.half_lt_smoothTransition (Real.half_lt_smoothTransition h1)
  have h3 := Real.smoothTransition.le_one (Real.smoothTransition (3 * θ / Real.pi - 5))
  refine Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_
  · unfold sumTurn
    nlinarith
  · unfold sumTurn
    nlinarith

theorem sumTurn_crossing : sumTurn (11 * Real.pi / 6) = Real.pi / 2 := by
  rw [sumTurn, sumTurn_arg, Real.smoothTransition_half, Real.smoothTransition_half]
  ring

theorem hasDerivAt_sumTurn : HasDerivAt sumTurn 12 (11 * Real.pi / 6) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h0 : HasDerivAt (fun θ : ℝ => 3 * θ / Real.pi - 5) (3 / Real.pi) (11 * Real.pi / 6) := by
    have := (((hasDerivAt_id (11 * Real.pi / 6)).const_mul (3 : ℝ)).div_const Real.pi).sub_const 5
    simpa using this
  have h1 : HasDerivAt (fun θ : ℝ => Real.smoothTransition (3 * θ / Real.pi - 5))
      (2 * (3 / Real.pi)) (11 * Real.pi / 6) := by
    have hS : HasDerivAt Real.smoothTransition 2 (3 * (11 * Real.pi / 6) / Real.pi - 5) := by
      rw [sumTurn_arg]
      exact Real.smoothTransition_hasDerivAt_half
    exact hS.comp (11 * Real.pi / 6) h0
  have h2 : HasDerivAt
      (fun θ : ℝ => Real.smoothTransition (Real.smoothTransition (3 * θ / Real.pi - 5)))
      (2 * (2 * (3 / Real.pi))) (11 * Real.pi / 6) := by
    have hS : HasDerivAt Real.smoothTransition 2
        (Real.smoothTransition (3 * (11 * Real.pi / 6) / Real.pi - 5)) := by
      rw [sumTurn_arg, Real.smoothTransition_half]
      exact Real.smoothTransition_hasDerivAt_half
    exact hS.comp (11 * Real.pi / 6) h1
  have h3 := h2.const_mul Real.pi
  have e : Real.pi * (2 * (2 * (3 / Real.pi))) = 12 := by
    field_simp
    ring
  rw [e] at h3
  exact h3

end Braid
