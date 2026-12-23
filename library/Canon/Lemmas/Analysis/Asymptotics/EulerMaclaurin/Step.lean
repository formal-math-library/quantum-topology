import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.CauSeq.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# One step of the Euler–Maclaurin formula

For a tower `g 0, g 1, …` of functions, each the derivative of the one before, and a step `h`, the
combination `E x = ∑_{j < K} β_j h ^ j g j x` satisfies `E (x + h) - E x = h g 1 (x + h) + O(h ^ K)`
when the coefficients `β_j` are those of `z exp z / (exp z - 1)`.  Summed over equal steps this
compares a Riemann sum of `g 1` with the increment of `E`, with no periodic Bernoulli functions.

## Main results

* `EulerMaclaurin.abs_sub_taylor_le`: Taylor's bound along a tower of derivatives.
* `EulerMaclaurin.abs_sum_step_sub_le`: the Euler–Maclaurin comparison over equal steps.
-/

noncomputable section

namespace EulerMaclaurin

open Finset Set
open scoped Nat

/-- Taylor's bound along a tower of derivatives on an interval: the error of the Taylor sum of
length `M` is at most the bound of the `M`-th function times the `M`-th power of the increment. -/
theorem abs_sub_taylor_le {g : ℕ → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ j, ∀ x ∈ Icc a b, HasDerivAt (g j) (g (j + 1) x) x) {x : ℝ} (hx : x ∈ Icc a b) :
    ∀ (M j : ℕ) (C : ℝ), (∀ y ∈ Icc a b, |g (j + M) y| ≤ C) → ∀ v : ℝ, x + v ∈ Icc a b →
      |g j (x + v) - ∑ i ∈ range M, v ^ i / i ! * g (j + i) x| ≤ C * |v| ^ M := by
  intro M
  induction M with
  | zero => intro j C hC v hv; simpa using hC _ hv
  | succ M ih =>
    intro j C hC v hv
    set R : ℝ → ℝ := fun w => g j (x + w) - ∑ i ∈ range (M + 1), w ^ i / i ! * g (j + i) x
      with hR
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC x hx)
    have hmem : ∀ w ∈ uIcc 0 v, x + w ∈ Icc a b ∧ |w| ≤ |v| := by
      intro w hw
      rcases Set.mem_uIcc.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨⟨by linarith [hx.1], by linarith [hv.2]⟩, ?_⟩
        rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
      · refine ⟨⟨by linarith [hv.1], by linarith [hx.2]⟩, ?_⟩
        rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
    have hd : ∀ w ∈ uIcc 0 v, HasDerivWithinAt R
        (g (j + 1) (x + w) - ∑ i ∈ range M, w ^ i / i ! * g (j + 1 + i) x) (uIcc 0 v) w := by
      intro w hw
      have h1 : HasDerivAt (fun u => g j (x + u)) (g (j + 1) (x + w)) w :=
        (hg j _ (hmem w hw).1).comp_const_add x w
      have h2 : HasDerivAt (fun u => ∑ i ∈ range (M + 1), u ^ i / i ! * g (j + i) x)
          (∑ i ∈ range M, w ^ i / i ! * g (j + 1 + i) x) w := by
        have h := HasDerivAt.fun_sum (u := range (M + 1)) (x := w) fun i _ =>
          ((hasDerivAt_pow i w).div_const (i ! : ℝ)).mul_const (g (j + i) x)
        convert! h using 1
        rw [sum_range_succ' (fun i => (i : ℝ) * w ^ (i - 1) / i ! * g (j + i) x) M]
        simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        refine sum_congr rfl fun i _ => ?_
        rw [Nat.factorial_succ, Nat.add_sub_cancel, show j + (i + 1) = j + 1 + i by omega]
        push_cast
        field_simp
      exact (h1.sub h2).hasDerivWithinAt
    have h0 : R 0 = 0 := by
      simp [hR, sum_range_succ' (fun i => (0 : ℝ) ^ i / i ! * g (j + i) x) M]
    have hb : ∀ w ∈ uIcc 0 v,
        ‖g (j + 1) (x + w) - ∑ i ∈ range M, w ^ i / i ! * g (j + 1 + i) x‖ ≤ C * |v| ^ M := by
      intro w hw
      refine (ih (j + 1) C (fun y hy => ?_) w (hmem w hw).1).trans ?_
      · simpa [add_assoc, add_comm 1 M] using hC y hy
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hmem w hw).2 M) hC0
    have hfin := (convex_uIcc 0 v).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [h0, sub_zero, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs] at hfin
    calc _ ≤ C * |v| ^ M * |v| := hfin
      _ = C * |v| ^ (M + 1) := by ring

/-- The coefficients of `z exp z / (exp z - 1)`. -/
def coeff : ℕ → ℝ
  | n => 1 / (n ! : ℝ) - ∑ j : Fin n, coeff j / ((n + 1 - (j : ℕ)) ! : ℝ)
decreasing_by exact j.isLt

/-- The recursion of the coefficients. -/
theorem coeff_add_sum (n : ℕ) :
    coeff n + ∑ j ∈ range n, coeff j / ((n + 1 - j) ! : ℝ) = 1 / n ! := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => coeff j / ((n + 1 - j) ! : ℝ))]
  conv_lhs => rw [coeff]
  ring

/-- The coefficient of index zero is `1`. -/
theorem coeff_zero : coeff 0 = 1 := by simpa using coeff_add_sum 0

/-- The combination `∑_{j < K} β_j h ^ j g j x`. -/
def primitiveSum (g : ℕ → ℝ → ℝ) (K : ℕ) (h x : ℝ) : ℝ :=
  ∑ j ∈ range K, coeff j * h ^ j * g j x

/-- The two Taylor polynomials in one step of the formula agree. -/
theorem sum_coeff_mul_taylor (G : ℕ → ℝ) (h : ℝ) (K : ℕ) :
    ∑ j ∈ range K, coeff j * h ^ j * ((∑ i ∈ range (K - j), h ^ i / i ! * G (j + i)) - G j) =
      h * ∑ i ∈ range (K - 1), h ^ i / i ! * G (i + 1) := by
  set a : ℕ → ℕ → ℝ := fun j i =>
    coeff j * h ^ (j + i) * (if i = 0 then 0 else 1 / (i ! : ℝ)) * G (j + i) with ha
  have h1 : ∀ j ∈ range K,
      coeff j * h ^ j * ((∑ i ∈ range (K - j), h ^ i / i ! * G (j + i)) - G j) =
        ∑ i ∈ range (K - j), a j i := by
    intro j hj
    obtain ⟨m, hm⟩ : ∃ m, K - j = m + 1 := ⟨K - j - 1, by have := mem_range.1 hj; omega⟩
    rw [hm, sum_range_succ' _ m, sum_range_succ' _ m]
    simp only [ha, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, add_zero,
      if_true, add_sub_cancel_right, Nat.add_one_ne_zero, if_false, mul_sum]
    rw [mul_zero, zero_mul, add_zero]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add]
    ring
  rw [sum_congr rfl h1, ← sum_range_diag_flip K a]
  cases K with
  | zero => simp
  | succ K =>
    rw [sum_range_succ' _ K, Nat.add_sub_cancel, mul_sum]
    have h0 : ∑ k ∈ range (0 + 1), a k (0 - k) = 0 := by simp [ha]
    rw [h0, add_zero]
    refine sum_congr rfl fun n _ => ?_
    rw [sum_range_succ _ (n + 1)]
    simp only [ha, Nat.sub_self, if_true, mul_zero, zero_mul, add_zero]
    have h2 : ∀ k ∈ range (n + 1), coeff k * h ^ (k + (n + 1 - k)) *
        (if n + 1 - k = 0 then 0 else 1 / ((n + 1 - k) ! : ℝ)) * G (k + (n + 1 - k)) =
          h ^ (n + 1) * G (n + 1) * (coeff k / ((n + 1 - k) ! : ℝ)) := by
      intro k hk
      have hk' := mem_range.1 hk
      rw [if_neg (by omega), show k + (n + 1 - k) = n + 1 by omega]
      ring
    rw [sum_congr rfl h2, ← mul_sum, sum_range_succ, Nat.add_sub_cancel_left, Nat.factorial_one,
      Nat.cast_one, div_one]
    linear_combination h ^ (n + 1) * G (n + 1) * coeff_add_sum n

/-- One step of the Euler–Maclaurin formula. -/
theorem abs_step_sub_le {g : ℕ → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ j, ∀ x ∈ Icc a b, HasDerivAt (g j) (g (j + 1) x) x) {K : ℕ} (hK : 1 ≤ K) {C : ℝ}
    (hC : ∀ y ∈ Icc a b, |g K y| ≤ C) {h : ℝ} (hh : 0 ≤ h) {x : ℝ} (hx : x ∈ Icc a b)
    (hx' : x + h ∈ Icc a b) :
    |primitiveSum g K h (x + h) - primitiveSum g K h x - h * g 1 (x + h)| ≤
      (1 + ∑ j ∈ range K, |coeff j|) * C * h ^ K := by
  have key : primitiveSum g K h (x + h) - primitiveSum g K h x - h * g 1 (x + h) =
      (∑ j ∈ range K, coeff j * h ^ j *
        (g j (x + h) - ∑ i ∈ range (K - j), h ^ i / i ! * g (j + i) x)) -
      h * (g 1 (x + h) - ∑ i ∈ range (K - 1), h ^ i / i ! * g (1 + i) x) := by
    have := sum_coeff_mul_taylor (fun n => g n x) h K
    simp only [primitiveSum, mul_sub, sum_sub_distrib, add_comm 1] at this ⊢
    linarith
  rw [key]
  refine (abs_sub _ _).trans ?_
  rw [add_mul, add_mul, one_mul, add_comm (C * h ^ K), sum_mul, sum_mul]
  refine add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)) ?_
  · rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hh, mul_assoc |coeff j|, mul_assoc |coeff j|]
    have hj' := mem_range.1 hj
    have ht := abs_sub_taylor_le hg hx (K - j) j C
      (by rw [show j + (K - j) = K by omega]; exact hC) h hx'
    rw [abs_of_nonneg hh] at ht
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc _ ≤ h ^ j * (C * h ^ (K - j)) := mul_le_mul_of_nonneg_left ht (pow_nonneg hh j)
      _ = C * h ^ (j + (K - j)) := by ring
      _ = C * h ^ K := by rw [Nat.add_sub_cancel' hj'.le]
  · rw [abs_mul, abs_of_nonneg hh]
    have ht := abs_sub_taylor_le hg hx (K - 1) 1 C
      (by rw [show 1 + (K - 1) = K by omega]; exact hC) h hx'
    rw [abs_of_nonneg hh] at ht
    calc _ ≤ h * (C * h ^ (K - 1)) := mul_le_mul_of_nonneg_left ht hh
      _ = C * h ^ (K - 1 + 1) := by ring
      _ = C * h ^ K := by rw [Nat.sub_add_cancel hK]

/-- The Euler–Maclaurin comparison over `n` equal steps. -/
theorem abs_sum_step_sub_le {g : ℕ → ℝ → ℝ} {a b : ℝ}
    (hg : ∀ j, ∀ x ∈ Icc a b, HasDerivAt (g j) (g (j + 1) x) x) {K : ℕ} (hK : 1 ≤ K) {C : ℝ}
    (hC : ∀ y ∈ Icc a b, |g K y| ≤ C) {h : ℝ} (hh : 0 ≤ h) {x : ℝ} (hx : x ∈ Icc a b) {n : ℕ}
    (hn : x + n * h ∈ Icc a b) :
    |primitiveSum g K h (x + n * h) - primitiveSum g K h x -
        h * ∑ k ∈ range n, g 1 (x + (k + 1) * h)| ≤
      n * ((1 + ∑ j ∈ range K, |coeff j|) * C * h ^ K) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast at hn ⊢
    have hnh : 0 ≤ (n : ℝ) * h := by positivity
    have hm : x + n * h ∈ Icc a b :=
      ⟨by linarith [hx.1], by linarith [hn.2]⟩
    have h2 := abs_step_sub_le hg hK hC hh hm (by rw [add_assoc]; convert hn using 2; ring)
    have h1 := ih hm
    rw [sum_range_succ, show x + ((n : ℝ) + 1) * h = x + n * h + h by ring, add_mul (n : ℝ)]
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end EulerMaclaurin
