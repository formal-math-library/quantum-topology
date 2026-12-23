import Canon.Lemmas.ComplementaryLemmas.FigureEight.TermSum
import Canon.Lemmas.ColoredJones.FigureEightExplicit

/-!
# The terms of Habiro's sum for the figure-eight knot near the complete structure

Facts that relate the asymptotic expansion of Habiro's sum for small `u` to the coloured Jones
polynomials of the figure-eight knot at `q = exp ((u + 2πi) / N)` and to its A-polynomial.

## Main results

* `ComplementaryLemmas.FigureEight.tendsto_div_of_tendsto`: the quotients of consecutive terms of a
  sequence that grows exponentially.
* `ComplementaryLemmas.FigureEight.exp_pow_mul_prod_eq_term`: the terms of Habiro's sum.
* `ComplementaryLemmas.FigureEight.eventually_exp_growthSlope`: the derivative of the potential and the
  equation of the A-polynomial.
-/

open Complex Filter Topology
open scoped Real

namespace ComplementaryLemmas.FigureEight

/-- The quotients of consecutive terms of a sequence that grows as `√N exp (N L)`. -/
theorem tendsto_div_of_tendsto {z : ℕ → ℂ} {L γ : ℂ} (hγ : γ ≠ 0)
    (h : Tendsto (fun N : ℕ => z N / ((√N : ℝ) * exp (N * L))) atTop (𝓝 γ)) :
    Tendsto (fun N : ℕ => z (N + 1) / z N) atTop (𝓝 (exp L)) := by
  have hne : ∀ᶠ N in atTop, z N ≠ 0 := (h.eventually_ne hγ).mono fun N hN h0 => hN (by simp [h0])
  have h1 : Tendsto (fun N : ℕ => ((√(1 + 1 / N) : ℝ) : ℂ)) atTop (𝓝 1) := by
    have h2 : Tendsto (fun N : ℕ => √(1 + 1 / N)) atTop (𝓝 √(1 + 0)) :=
      (Real.continuous_sqrt.tendsto _).comp
        (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat)
    rw [add_zero, Real.sqrt_one] at h2
    exact_mod_cast (continuous_ofReal.tendsto 1).comp h2
  have h3 := (((h.comp (tendsto_add_atTop_nat 1)).div h hγ).mul h1).mul_const (exp L)
  rw [div_self hγ, one_mul, one_mul] at h3
  refine h3.congr' ?_
  filter_upwards [hne, eventually_gt_atTop 0] with N hN hN0
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN0
  have h4 : √((N + 1 : ℕ) : ℝ) = √N * √(1 + 1 / N) := by
    rw [← Real.sqrt_mul hN'.le]
    congr 1
    push_cast
    field_simp
  have h5 : exp ((N + 1 : ℕ) * L) = exp (N * L) * exp L := by
    rw [← exp_add]
    congr 1
    push_cast
    ring
  have h6 : ((√(N : ℝ) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 hN').ne'
  have h7 : ((√(1 + 1 / N : ℝ) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (Real.sqrt_pos.2 (by positivity)).ne'
  have h8 := exp_ne_zero (N * L)
  have h9 := exp_ne_zero L
  simp only [Function.comp_apply, Pi.div_apply, h4, h5, ofReal_mul]
  generalize ((√(1 + 1 / N : ℝ) : ℝ) : ℂ) = a at h7 ⊢
  generalize ((√(N : ℝ) : ℝ) : ℂ) = b at h6 ⊢
  field_simp

/-- The terms of Habiro's sum in the form of the coloured Jones polynomials. -/
theorem exp_pow_mul_prod_eq_term (u : ℂ) {N : ℕ} (hN : N ≠ 0) (j : ℕ) :
    exp (angle u / N) ^ (j * N) * ∏ k ∈ Finset.Icc 1 j, (1 - exp (angle u / N) ^ (-(N : ℤ) - k)) *
      (1 - exp (angle u / N) ^ (-(N : ℤ) + k)) = term u N j := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h1 : exp (angle u / N) ^ (j * N) = ∏ _k ∈ Finset.Icc 1 j, exp (angle u / N) ^ N := by
    rw [Finset.prod_const, Nat.card_Icc, add_tsub_cancel_right, ← pow_mul, mul_comm]
  rw [h1, ← Finset.prod_mul_distrib, ColoredJones.prod_Icc_one_eq_prod_range, term]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 : (N : ℂ) * (angle u / N) = angle u := by field_simp
  have h3 : ((i + 1 : ℕ) : ℂ) * (angle u / N) = angle u * ((i + 1 : ℕ) / N) := by field_simp
  rw [ColoredJones.exp_pow_mul_figureEight_factor, h2, h3, exp_neg (angle u), exp_angle, ← exp_neg,
    factor]

/-- The derivative of the potential solves the equation of the A-polynomial of the figure-eight
knot. -/
theorem eventually_exp_growthSlope : ∀ᶠ u in 𝓝 (0 : ℂ),
    exp (growthSlope u) + exp (-growthSlope u) = (2 * cosh u) ^ 2 - 2 * cosh u - 4 := by
  filter_upwards [eventually_critical, eventually_one_sub_sq_ne_zero] with u ⟨h1, h2, _⟩ h3
  have r1 : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have r2 : exp (saddleAngle u) * exp (-saddleAngle u) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have r3 := exp_saddleAngle_add h3
  have e1 : exp (-(u + saddleAngle u)) = exp (-u) * exp (-saddleAngle u) := by
    rw [← exp_add]
    ring_nf
  have e2 : exp (-(u - saddleAngle u)) = exp (-u) * exp (saddleAngle u) := by
    rw [← exp_add]
    ring_nf
  have s1 := exp_log (slitPlane_ne_zero h1)
  have s2 := exp_log (slitPlane_ne_zero h2)
  rw [e1] at s1
  rw [e2] at s2
  have r4 : (1 - exp (-u) * exp (-saddleAngle u)) * ((1 - exp (-u) * exp (saddleAngle u)) * exp u) =
      1 := by
    linear_combination -(exp u * exp (-u)) * r3 + exp u * exp (-u) ^ 2 * r2 + (1 - exp u) * r1
  have t1 : exp (growthSlope u) = exp (saddleAngle u) * (1 - exp (-u) * exp (-saddleAngle u)) *
      ((1 - exp (-u) * exp (-saddleAngle u)) * exp u) := by
    rw [growthSlope, exp_sub, exp_add, e1, e2, s1, s2, div_eq_mul_inv]
    congr 1
    exact inv_eq_of_mul_eq_one_right (by linear_combination r4)
  have t2 : exp (-growthSlope u) = exp (-saddleAngle u) * (1 - exp (-u) * exp (saddleAngle u)) *
      ((1 - exp (-u) * exp (saddleAngle u)) * exp u) := by
    rw [exp_neg, t1]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination ((1 - exp (-u) * exp (-saddleAngle u)) *
      ((1 - exp (-u) * exp (saddleAngle u)) * exp u)) ^ 2 * r2 +
      ((1 - exp (-u) * exp (-saddleAngle u)) * ((1 - exp (-u) * exp (saddleAngle u)) * exp u) +
        1) * r4
  rw [t1, t2, two_cosh]
  linear_combination (exp u + exp (-u)) * r3 +
    (exp (-u) * (exp (saddleAngle u) + exp (-saddleAngle u)) - 4) *
      (exp (saddleAngle u) * exp (-saddleAngle u)) * r1 +
      (exp (-u) * (exp (saddleAngle u) + exp (-saddleAngle u)) - 4) * r2

end ComplementaryLemmas.FigureEight
