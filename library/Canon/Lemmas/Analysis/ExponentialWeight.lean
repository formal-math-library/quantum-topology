/-
Integrals with an exponential weight.
-/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integrals with an exponential weight

A function whose integrals over intervals of length one are bounded has bounded integrals with a
weight that tends to zero exponentially at both ends.

## Main result

* `intervalIntegral.integral_exp_neg_mul_le`
-/

open MeasureTheory Real Set

/-- **Integrals with an exponential weight** are bounded if those over intervals of length one are.
-/
theorem intervalIntegral.integral_exp_neg_mul_le {f : ℝ → ℝ} (hf : Continuous f)
    (h0 : ∀ t, 0 ≤ f t) {C δ : ℝ} (hδ : 0 < δ) (h : ∀ s, ∫ t in s..(s + 1), f t ≤ C) (S : ℝ) :
    ∫ t in (-S)..S, exp (-(δ * |t|)) * f t ≤ 2 * (C / (1 - exp (-δ))) := by
  have hC : 0 ≤ C := (intervalIntegral.integral_nonneg (by linarith) fun t _ => h0 t).trans (h 0)
  have hr : exp (-δ) < 1 := by simpa using hδ
  -- the intervals after the time zero
  have h1 {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t)
      (h : ∀ s, ∫ t in s..(s + 1), g t ≤ C) (n : ℕ) :
      ∫ t in (0 : ℝ)..n, exp (-(δ * t)) * g t ≤ C / (1 - exp (-δ)) := by
    have hc : Continuous fun t => exp (-(δ * t)) * g t := by fun_prop
    have h2 : ∫ t in (0 : ℝ)..n, exp (-(δ * t)) * g t ≤
        C * ∑ i ∈ Finset.range n, exp (-δ) ^ i := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 n)
          (hc.intervalIntegrable _ _), Finset.sum_range_succ, mul_add]
        refine add_le_add ih ?_
        push_cast
        refine (intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
          ((hg.const_mul (exp (-δ) ^ n)).intervalIntegrable _ _) fun t ht => ?_).trans ?_
        · refine mul_le_mul_of_nonneg_right ?_ (h0 t)
          rw [← exp_nat_mul, exp_le_exp]
          nlinarith [ht.1]
        · rw [intervalIntegral.integral_const_mul, mul_comm C]
          exact mul_le_mul_of_nonneg_left (h n) (by positivity)
    refine h2.trans ?_
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ hC
    exact (Summable.sum_le_tsum _ (fun i _ => by positivity)
      (summable_geometric_of_lt_one (exp_pos _).le hr)).trans_eq
        (tsum_geometric_of_lt_one (exp_pos _).le hr)
  have hc : Continuous fun t => exp (-(δ * |t|)) * f t := by fun_prop
  have hc0 (t : ℝ) : 0 ≤ exp (-(δ * |t|)) * f t := mul_nonneg (exp_pos _).le (h0 t)
  rcases le_total 0 S with hS | hS
  · obtain ⟨n, hn⟩ := exists_nat_ge S
    refine (intervalIntegral.integral_mono_interval (c := -n) (d := n) (by linarith)
      (by linarith) hn (ae_of_all _ hc0) (hc.intervalIntegrable _ _)).trans ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-n) 0)
      (hc.intervalIntegrable _ _), two_mul]
    refine add_le_add ?_ ?_
    · have h2 := h1 (hf.comp continuous_neg) (fun t => h0 (-t)) (fun s => ?_) n
      · refine le_trans (le_of_eq ?_) h2
        have h3 := intervalIntegral.integral_comp_neg (a := 0) (b := n)
          fun t => exp (-(δ * |t|)) * f t
        rw [neg_zero] at h3
        rw [← h3]
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le n.cast_nonneg] at ht
        simp [abs_of_nonneg ht.1]
      · have h3 := intervalIntegral.integral_comp_neg (a := s) (b := s + 1) f
        refine h3.trans_le ?_
        convert! h (-(s + 1)) using 2
        ring
    · refine le_trans (le_of_eq ?_) (h1 hf h0 h n)
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le n.cast_nonneg] at ht
      simp [abs_of_nonneg ht.1]
  · rw [intervalIntegral.integral_symm]
    refine (neg_nonpos.2 (intervalIntegral.integral_nonneg (by linarith) fun t _ => hc0 t)).trans ?_
    have := sub_pos.2 hr
    positivity
