import Canon.ChernSimons.UnitaryMatrixModel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Products over pairs that depend only on the difference

A product over the pairs `i < j < N` of `f (j - i)` is `∏ d, f d ^ (N - d)`; in particular this
rewrites the partition function `S₀₀` of `U(N)` at integer level as a product over root heights.
-/

open scoped Real

namespace ChernSimons

/-- A product over pairs of indices of a function of their difference, by the value of the
difference. -/
theorem prod_pairs_eq_prod_pow {M : Type*} [CommMonoid M] (f : ℝ → M) (N : ℕ) :
    (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, f ((j : ℝ) - (i : ℝ))) =
      ∏ j ∈ Finset.Icc 1 (N - 1), f (j : ℝ) ^ (N - j) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have h : ∏ j ∈ Finset.Icc 1 n, f (j : ℝ) ^ (n - j) =
        ∏ j ∈ Finset.Icc 1 (n - 1), f (j : ℝ) ^ (n - j) := by
      rcases n with _ | m
      · simp
      · simp [Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)]
    rw [Fin.prod_univ_succ, Fin.prod_Ioi_zero]
    simp only [Fin.prod_Ioi_succ, Fin.val_succ, Fin.val_zero, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub, ih, Nat.add_sub_cancel]
    have h' : ∏ i ∈ Finset.range n, f ((i : ℝ) + 1) = ∏ j ∈ Finset.Icc 1 n, f (j : ℝ) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
      exact Finset.prod_congr rfl fun j _ => by push_cast; rw [add_comm]
    rw [← h, Fin.prod_univ_eq_prod_range (fun j : ℕ => f ((j : ℝ) + 1)) n, h',
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [← pow_succ', Nat.succ_sub (Finset.mem_Icc.1 hj).2]

/-- The factors `2 sin (π (j - i) / (k + N))` are not negative. -/
theorem pairProduct_nonneg (N k : ℕ) :
    0 ≤ ((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) * ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
      2 * Real.sin (π * ((j : ℝ) - (i : ℝ)) / ((k + N : ℕ) : ℝ)) := by
  refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj => ?_)
  have hij : (i : ℕ) < j := Fin.lt_def.1 (Finset.mem_Ioi.1 hj)
  have hjN := j.isLt
  have hK : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
  have h1 : (i : ℝ) ≤ j := by exact_mod_cast hij.le
  have h2 : (j : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : (j : ℕ) ≤ k + N)
  have h3 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  refine mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
    (div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hK.le) ?_)
  rw [div_le_iff₀ hK]
  exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le

/-- The modulus of the partition function is the real entry `S₀₀`. -/
theorem norm_unitaryPartitionFunctionS3 (N k : ℕ) :
    ‖unitaryPartitionFunctionS3 N k‖ = ((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) *
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i,
        2 * Real.sin (π * ((j : ℝ) - (i : ℝ)) / ((k + N : ℕ) : ℝ)) := by
  rw [unitaryPartitionFunctionS3, norm_mul,
    show ‖Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4)‖ = 1 by simp [Complex.norm_exp, sq],
    one_mul, Complex.norm_real, Real.norm_of_nonneg (pairProduct_nonneg N k)]

/-- The partition function is its modulus turned by the framing phase `exp (iπN²/4)`. -/
theorem unitaryPartitionFunctionS3_eq_phase_mul_norm (N k : ℕ) :
    unitaryPartitionFunctionS3 N k =
      Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4) * (‖unitaryPartitionFunctionS3 N k‖ : ℂ) := by
  rw [norm_unitaryPartitionFunctionS3, unitaryPartitionFunctionS3]

/-- The modulus `S₀₀` of the partition function of `U(N)` at level `k` as a product over root
heights. -/
theorem norm_unitaryPartitionFunctionS3_eq_prod_pow (N k : ℕ) :
    ‖unitaryPartitionFunctionS3 N k‖ = ((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) *
      ∏ j ∈ Finset.Icc 1 (N - 1), (2 * Real.sin (π * j / ((k + N : ℕ) : ℝ))) ^ (N - j) := by
  rw [norm_unitaryPartitionFunctionS3,
    prod_pairs_eq_prod_pow (fun x => 2 * Real.sin (π * x / ((k + N : ℕ) : ℝ))) N]

/-- **The partition function of the 3-sphere as a product over root heights.** -/
theorem unitaryPartitionFunctionS3_eq_prod_pow (N k : ℕ) :
    unitaryPartitionFunctionS3 N k = Complex.exp (Complex.I * π * (N : ℂ) ^ 2 / 4) *
      ((((k + N : ℕ) : ℝ) ^ (-(N : ℝ) / 2) * ∏ j ∈ Finset.Icc 1 (N - 1),
        (2 * Real.sin (π * j / ((k + N : ℕ) : ℝ))) ^ (N - j) : ℝ) : ℂ) := by
  rw [unitaryPartitionFunctionS3_eq_phase_mul_norm, norm_unitaryPartitionFunctionS3_eq_prod_pow]

end ChernSimons
