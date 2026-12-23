/-
Entire functions given by exponentially bounded sequences of Taylor coefficients.
-/
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# The exponential sum of a sequence

A sequence `F` of complex numbers is exponentially bounded if `R ^ n ‖F n‖ = O(n!)` for every `R`.
Its exponential sum `∑ n, z ^ n F n / n!` is then entire, with derivative the exponential sum of
the shifted sequence, the binomial product of two sequences has the product of the sums as its
sum, and translation of the argument is given by the iterated shifts.
-/

noncomputable section

open Finset Nat

namespace ExpSeries

/-- `R ^ n ‖F n‖ = O(n!)` for every `R`. -/
def IsExpBounded (F : ℕ → ℂ) : Prop :=
  ∀ R : ℝ, 0 ≤ R → ∃ M : ℝ, ∀ n, R ^ n * ‖F n‖ ≤ M * n !

/-- The exponential sum of a sequence. -/
def expSum (F : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' n, z ^ n / (n ! : ℂ) * F n

variable {F G : ℕ → ℂ}

/-- The terms of the exponential sum are absolutely summable, uniformly on discs. -/
theorem IsExpBounded.summable_bound (hF : IsExpBounded F) {R : ℝ} (hR : 0 ≤ R) :
    Summable fun n => R ^ n / (n ! : ℝ) * ‖F n‖ := by
  obtain ⟨M, hM⟩ := hF (2 * (R + 1)) (by positivity)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_two).mul_left M)
  have h1 := hM n
  rw [mul_pow, mul_assoc] at h1
  have h2 : (2 : ℝ) ^ n * (R ^ n * ‖F n‖) ≤ M * n ! :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hR (by linarith) n) (norm_nonneg _)) (by positivity)).trans h1
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), div_pow, one_pow, mul_one_div,
    div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The terms of the exponential sum are absolutely summable. -/
theorem IsExpBounded.summable_norm (hF : IsExpBounded F) (z : ℂ) :
    Summable fun n => ‖z ^ n / (n ! : ℂ) * F n‖ := by
  refine (hF.summable_bound (norm_nonneg z)).congr fun n => ?_
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]

/-- The exponential sum converges. -/
theorem IsExpBounded.hasSum (hF : IsExpBounded F) (z : ℂ) :
    HasSum (fun n => z ^ n / (n ! : ℂ) * F n) (expSum F z) :=
  (hF.summable_norm z).of_norm.hasSum

/-- The value at zero is the first term. -/
theorem expSum_zero : expSum F 0 = F 0 := by
  rw [expSum, tsum_eq_single 0 fun n hn => by simp [zero_pow hn]]
  simp

/-- The shifted sequence is exponentially bounded. -/
theorem IsExpBounded.shift (hF : IsExpBounded F) : IsExpBounded fun n => F (n + 1) := by
  intro R hR
  obtain ⟨M, hM⟩ := hF (2 * (R + 1)) (by positivity)
  refine ⟨M, fun n => ?_⟩
  have h1 := hM (n + 1)
  have hM0 : 0 ≤ M := by simpa using (mul_nonneg (by positivity) (norm_nonneg (F 0))).trans (hM 0)
  have h2 : ((n + 1)! : ℝ) ≤ 2 ^ (n + 1) * n ! := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  rw [mul_pow, mul_assoc] at h1
  have h3 : (2 : ℝ) ^ (n + 1) * (R ^ n * ‖F (n + 1)‖) ≤ 2 ^ (n + 1) * (M * n !) := by
    refine ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (by positivity)).trans h1).trans ?_
    · exact (pow_le_pow_left₀ hR (by linarith) n).trans (pow_le_pow_right₀ (by linarith) n.le_succ)
    · calc M * ((n + 1)! : ℝ) ≤ M * (2 ^ (n + 1) * n !) := mul_le_mul_of_nonneg_left h2 hM0
        _ = 2 ^ (n + 1) * (M * n !) := by ring
  exact le_of_mul_le_mul_left h3 (by positivity)

/-- The iterated shifts are exponentially bounded. -/
theorem IsExpBounded.shift_iterate (hF : IsExpBounded F) (m : ℕ) :
    IsExpBounded fun n => F (n + m) := by
  induction m with
  | zero => simpa using hF
  | succ m ih => simpa [add_assoc, add_comm 1 m] using ih.shift

/-- The derivative of the exponential sum is the sum of the shifted sequence. -/
theorem IsExpBounded.hasDerivAt (hF : IsExpBounded F) (z : ℂ) :
    HasDerivAt (expSum F) (expSum (fun n => F (n + 1)) z) z := by
  set R : ℝ := ‖z‖ + 1
  have hR : 0 ≤ R := by positivity
  let g' : ℕ → ℂ → ℂ := fun n y => (n : ℂ) * y ^ (n - 1) / (n ! : ℂ) * F n
  let u : ℕ → ℝ := fun n => (n : ℝ) * R ^ (n - 1) / (n ! : ℝ) * ‖F n‖
  have hsucc : ∀ n, ((n + 1)! : ℝ) = (n + 1) * n ! := fun n => by
    rw [Nat.factorial_succ]; push_cast; ring
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    refine (hF.shift.summable_bound hR).congr fun n => ?_
    simp only [u, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, hsucc]
    field_simp
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun n y => y ^ n / (n ! : ℂ) * F n) (g' := g')
    hu Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected
    (fun n y _ => ((hasDerivAt_pow n y).div_const _).mul_const _) (fun n y hy => ?_)
    (y₀ := z) (by simp [R]) (hF.hasSum z).summable (y := z) (by simp [R])
  · have e : ∑' n, g' n z = expSum (fun n => F (n + 1)) z := by
      rw [Summable.tsum_eq_zero_add]
      · simp only [g', Nat.cast_zero, zero_mul, zero_div, zero_add, Nat.add_sub_cancel, expSum]
        refine tsum_congr fun n => ?_
        rw [Nat.factorial_succ]
        push_cast
        have : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
        field_simp
      · refine Summable.of_norm_bounded hu fun n => ?_
        simp only [g', u, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
        gcongr
        simp [R]
    rw [e] at h
    exact h
  · rw [Metric.mem_ball, dist_zero_right] at hy
    simp only [g', u, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    gcongr

/-- The exponential sum is entire. -/
theorem IsExpBounded.differentiable (hF : IsExpBounded F) : Differentiable ℂ (expSum F) :=
  fun z => (hF.hasDerivAt z).differentiableAt

/-- The iterated derivatives of the exponential sum. -/
theorem IsExpBounded.iteratedDeriv_eq (hF : IsExpBounded F) (m : ℕ) :
    iteratedDeriv m (expSum F) = expSum fun n => F (n + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    rw [((hF.shift_iterate m).hasDerivAt z).deriv]
    simp [add_assoc, add_comm 1 m]

/-- **Translation of the argument.** -/
theorem IsExpBounded.expSum_add (hF : IsExpBounded F) (z w : ℂ) :
    expSum F (z + w) = ∑' m, w ^ m / (m ! : ℂ) * expSum (fun n => F (n + m)) z := by
  rw [← Complex.taylorSeries_eq_of_entire' (c := z) (z := z + w) hF.differentiable]
  refine tsum_congr fun m => ?_
  rw [hF.iteratedDeriv_eq, add_sub_cancel_left]
  ring

/-- The binomial product of two sequences. -/
def binomialMul (F G : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (F k * G (n - k))

/-- **The series of the binomial product sums to the product of the sums.** -/
theorem IsExpBounded.hasSum_mul (hF : IsExpBounded F) (hG : IsExpBounded G) (z : ℂ) :
    HasSum (fun n => z ^ n / (n ! : ℂ) * binomialMul F G n) (expSum F z * expSum G z) := by
  refine (hasSum_sum_range_mul_of_summable_norm (hF.summable_norm z) (hG.summable_norm z)).congr_fun
    fun n => ?_
  rw [binomialMul, mul_sum]
  refine sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  have h1 : z ^ n = z ^ k * z ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hkn]
  have h2 : (n ! : ℂ) = n.choose k * k ! * (n - k)! := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hkn).symm
  have h3 : (n.choose k : ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkn).ne'
  have h4 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h5 : ((n - k)! : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
  rw [h1, h2]
  field_simp

end ExpSeries

end
