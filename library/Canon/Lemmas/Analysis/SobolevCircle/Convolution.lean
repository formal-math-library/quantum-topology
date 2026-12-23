/-
The product estimate for weighted square-summable sequences on the integers.
-/
import Canon.Lemmas.Analysis.SobolevCircle.Weight
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Ring

/-!
# Convolution of weighted sequences

For `s > 1/2` and `|t| ≤ s` the convolution of a sequence with finite energy of order `s` and one
with finite energy of order `t` has finite energy of order `t`.  The sequences take values in
`[0, ∞]`, so no summability is assumed.

## Main results

* `SobolevCircle.tsum_weight_neg_ne_top`: the weights of order `-s` are summable.
* `SobolevCircle.sq_tsum_le`: a sequence of finite energy of order `s` is summable.
* `SobolevCircle.exists_tsum_weight_mul_conv_sq_le`: the product estimate.
-/

open scoped ENNReal NNReal

noncomputable section

namespace SobolevCircle

/-- **Cauchy–Schwarz** for sums in `[0, ∞]`, squared. -/
theorem sq_tsum_mul_le {ι : Type*} (f g : ι → ℝ≥0∞) :
    (∑' i, f i * g i) ^ 2 ≤ (∑' i, f i ^ 2) * ∑' i, g i ^ 2 := by
  have key : ∀ a b : ℝ≥0∞, 2 * (a * b) ≤ a ^ 2 + b ^ 2 := by
    intro a b
    wlog hab : a ≤ b generalizing a b
    · have h := this b a (le_of_not_ge hab)
      rwa [mul_comm b, add_comm] at h
    obtain ⟨d, rfl⟩ := exists_add_of_le hab
    calc 2 * (a * (a + d)) ≤ 2 * (a * (a + d)) + d ^ 2 := le_self_add
      _ = a ^ 2 + (a + d) ^ 2 := by ring
  refine (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  calc 2 * (∑' i, f i * g i) ^ 2
      = ∑' i, ∑' j, 2 * ((f i * g j) * (f j * g i)) := by
        rw [sq, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun j => by ring
    _ ≤ ∑' i, ∑' j, ((f i * g j) ^ 2 + (f j * g i) ^ 2) :=
        ENNReal.tsum_le_tsum fun i => ENNReal.tsum_le_tsum fun j => key _ _
    _ = 2 * ((∑' i, f i ^ 2) * ∑' i, g i ^ 2) := by
        simp only [ENNReal.tsum_add, mul_pow, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,
          two_mul]

/-- The weights of order `-s` are summable for `s > 1/2`. -/
theorem tsum_weight_neg_ne_top {s : ℝ} (hs : 1 / 2 < s) :
    ∑' n : ℤ, ENNReal.ofReal (weight (-s) n) ≠ ∞ := by
  have h : Summable fun n : ℤ => weight (-s) n := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_abs_int_rpow (b := 2 * s) (by linarith)) ?_
    filter_upwards [Set.Finite.compl_mem_cofinite (Set.finite_singleton (0 : ℤ))] with n hn
    have hn' : 0 < |(n : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hn)
    rw [Real.norm_of_nonneg (weight_pos _ _).le, weight,
      show -(2 * s) = 2 * -s by ring, Real.rpow_mul hn'.le, Real.rpow_two, sq_abs]
    exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn))
      (by linarith) (by linarith)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => (weight_pos _ n).le) h]
  exact ENNReal.ofReal_ne_top

/-- A sequence of finite energy of order `s > 1/2` is summable. -/
theorem sq_tsum_le (s : ℝ) (a : ℤ → ℝ≥0∞) :
    (∑' n, a n) ^ 2 ≤ (∑' n, ENNReal.ofReal (weight (-s) n)) *
      ∑' n, ENNReal.ofReal (weight s n) * a n ^ 2 := by
  have h : ∀ (t : ℝ) (n : ℤ),
      ENNReal.ofReal (weight t n) = ENNReal.ofReal (weight (t / 2) n) ^ 2 := fun t n => by
    rw [← ENNReal.ofReal_pow (weight_pos _ _).le, sq, ← weight_add, add_halves]
  calc (∑' n, a n) ^ 2
      = (∑' n, ENNReal.ofReal (weight (-s / 2) n) *
          (ENNReal.ofReal (weight (s / 2) n) * a n)) ^ 2 := by
        refine congrArg (· ^ 2) (tsum_congr fun n => ?_)
        rw [← mul_assoc, ← ENNReal.ofReal_mul (weight_pos _ _).le, ← weight_add,
          show -s / 2 + s / 2 = 0 by ring, weight_zero, ENNReal.ofReal_one, one_mul]
    _ ≤ _ := by
        refine (sq_tsum_mul_le _ _).trans (le_of_eq ?_)
        simp only [mul_pow, ← h]

/-- The inequality between weights behind the product estimate: if each of `y` and `z` is at most
four times the larger of the other two numbers, then `z ^ t` is at most `4 ^ s x ^ s y ^ t` times
`x ^ (-s) + y ^ (-s) + z ^ (-s)`. -/
theorem rpow_le_mul_sum_rpow_neg {x y z s t : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : |t| ≤ s) (hzxy : z ≤ 4 * max x y) (hyxz : y ≤ 4 * max x z) :
    z ^ t ≤ 4 ^ s * (x ^ s * y ^ t * (x ^ (-s) + y ^ (-s) + z ^ (-s))) := by
  have hs : 0 ≤ s := (abs_nonneg t).trans ht
  obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
  have p : ∀ (r : ℝ) {w : ℝ}, 0 < w → 0 < w ^ r := fun r w hw => Real.rpow_pos_of_pos hw r
  have e : ∀ {w : ℝ} (a b : ℝ), 0 < w → w ^ a * w ^ b = w ^ (a + b) := fun a b hw =>
    (Real.rpow_add hw a b).symm
  rcases le_total 0 t with h0 | h0
  · have h4 : (4 : ℝ) ^ t ≤ 4 ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) ht₂
    have hm := Real.rpow_le_rpow hz.le hzxy h0
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx.le)] at hm
    refine hm.trans (mul_le_mul h4 ?_ (p t (lt_max_of_lt_left hx)).le (p s (by norm_num)).le)
    rw [mul_add, mul_add]
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      have : y ^ t ≤ x ^ s * y ^ t * x ^ (-s) := by
        rw [mul_right_comm, e _ _ hx, add_neg_cancel, Real.rpow_zero, one_mul]
      nlinarith [mul_pos (mul_pos (p s hx) (p t hy)) (p (-s) hy),
        mul_pos (mul_pos (p s hx) (p t hy)) (p (-s) hz)]
    · rw [max_eq_left h]
      have : x ^ t ≤ x ^ s * y ^ t * y ^ (-s) := by
        rw [mul_assoc, e _ _ hy, show t + -s = -(s - t) by ring, Real.rpow_neg hy.le,
          ← div_eq_mul_inv, le_div_iff₀ (p _ hy)]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le h (by linarith))
          (p t hx).le).trans (le_of_eq ?_)
        rw [e _ _ hx, add_sub_cancel]
      nlinarith [mul_pos (mul_pos (p s hx) (p t hy)) (p (-s) hx),
        mul_pos (mul_pos (p s hx) (p t hy)) (p (-s) hz)]
  · obtain ⟨r, rfl⟩ : ∃ r, t = -r := ⟨-t, (neg_neg t).symm⟩
    have hr : 0 ≤ r := by linarith
    have h4 : (4 : ℝ) ^ r ≤ 4 ^ s := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hm := Real.rpow_le_rpow hy.le hyxz hr
    rw [Real.mul_rpow (by norm_num) (le_max_of_le_left hx.le)] at hm
    -- clear the negative powers
    suffices h : y ^ r ≤ 4 ^ s * (z ^ r * (x ^ s * x ^ (-s) + x ^ s * y ^ (-s) +
        x ^ s * z ^ (-s))) by
      rw [Real.rpow_neg hz.le r, Real.rpow_neg hy.le r, inv_le_iff_one_le_mul₀ (p r hz)]
      calc (1 : ℝ) = y ^ r * (y ^ r)⁻¹ := (mul_inv_cancel₀ (p r hy).ne').symm
        _ ≤ 4 ^ s * (z ^ r * (x ^ s * x ^ (-s) + x ^ s * y ^ (-s) + x ^ s * z ^ (-s))) *
            (y ^ r)⁻¹ := mul_le_mul_of_nonneg_right h (inv_pos.2 (p r hy)).le
        _ = _ := by ring
    refine hm.trans (mul_le_mul h4 ?_ (p r (lt_max_of_lt_left hx)).le (p s (by norm_num)).le)
    rw [e _ _ hx, add_neg_cancel, Real.rpow_zero]
    rcases le_total x z with h | h
    · rw [max_eq_right h]
      exact le_mul_of_one_le_right (p r hz).le
        (by nlinarith [mul_pos (p s hx) (p (-s) hy), mul_pos (p s hx) (p (-s) hz)])
    · rw [max_eq_left h]
      have : x ^ r ≤ z ^ r * (x ^ s * z ^ (-s)) := by
        rw [mul_left_comm, e _ _ hz, show r + -s = -(s - r) by ring, Real.rpow_neg hz.le,
          ← div_eq_mul_inv, le_div_iff₀ (p _ hz)]
        refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hz.le h (by linarith))
          (p r hx).le).trans (le_of_eq ?_)
        rw [e _ _ hx, add_sub_cancel]
      nlinarith [mul_pos (p r hz) (mul_pos (p s hx) (p (-s) hy)), p r hz]

/-- The weights of `k`, `m` and `k + m` satisfy the inequality behind the product estimate. -/
theorem weight_add_le {s t : ℝ} (ht : |t| ≤ s) (k m : ℤ) :
    weight t (k + m) ≤
      4 ^ s * (weight s k * weight t m *
        (weight (-s) k + weight (-s) m + weight (-s) (k + m))) := by
  refine rpow_le_mul_sum_rpow_neg (by positivity) (by positivity) (by positivity) ht ?_ ?_
  · rcases le_total (1 + (k : ℝ) ^ 2) (1 + (m : ℝ) ^ 2) with h | h
    · rw [max_eq_right h, Int.cast_add]
      nlinarith [sq_nonneg ((k : ℝ) - m)]
    · rw [max_eq_left h, Int.cast_add]
      nlinarith [sq_nonneg ((k : ℝ) - m)]
  · rcases le_total (1 + (k : ℝ) ^ 2) (1 + ((k + m : ℤ) : ℝ) ^ 2) with h | h
    · rw [max_eq_right h]
      rw [Int.cast_add] at h ⊢
      nlinarith [sq_nonneg (2 * (k : ℝ) + m)]
    · rw [max_eq_left h]
      rw [Int.cast_add] at h
      nlinarith [sq_nonneg (2 * (k : ℝ) + m)]

/-- **The product estimate.** For `s > 1/2` and `|t| ≤ s` the energy of order `t` of a convolution
is at most a constant times the energy of order `s` of one factor and that of order `t` of the
other. -/
theorem exists_tsum_weight_mul_conv_sq_le {s t : ℝ} (hs : 1 / 2 < s) (ht : |t| ≤ s) :
    ∃ C : ℝ≥0, ∀ a b : ℤ → ℝ≥0∞,
      ∑' n, ENNReal.ofReal (weight t n) * (∑' k, a k * b (n - k)) ^ 2 ≤
        C * (∑' n, ENNReal.ofReal (weight s n) * a n ^ 2) *
          ∑' n, ENNReal.ofReal (weight t n) * b n ^ 2 := by
  set S := ∑' n : ℤ, ENNReal.ofReal (weight (-s) n) with hS
  set D := ENNReal.ofReal (4 ^ (s / 2)) ^ 2 * (9 * S) with hD
  have hDtop : D ≠ ∞ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (tsum_weight_neg_ne_top hs))
  refine ⟨D.toNNReal, fun a b => ?_⟩
  rw [ENNReal.coe_toNNReal hDtop]
  set A : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (weight (s / 2) k) * a k with hA
  set B : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (weight (t / 2) k) * b k with hB
  set c : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (weight (-(s / 2)) k) with hc
  have hsq : ∀ (r : ℝ) (n : ℤ),
      ENNReal.ofReal (weight (r / 2) n) ^ 2 = ENNReal.ofReal (weight r n) := fun r n => by
    rw [← ENNReal.ofReal_pow (weight_pos _ _).le, sq, ← weight_add, add_halves]
  have hcS : ∑' k, c k ^ 2 = S := by
    refine tsum_congr fun k => ?_
    rw [hc]
    dsimp only
    rw [← neg_div, hsq]
  have hpt : ∀ n k, ENNReal.ofReal (weight (t / 2) n) * (a k * b (n - k)) ≤
      ENNReal.ofReal (4 ^ (s / 2)) *
        (A k * B (n - k) * c k + A k * B (n - k) * c (n - k) + A k * B (n - k) * c n) := by
    intro n k
    have h := weight_add_le (s := s / 2) (t := t / 2)
      (by rw [abs_div, abs_two]; linarith) k (n - k)
    rw [add_sub_cancel] at h
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal h) le_rfl).trans (le_of_eq ?_)
    have w := fun r j => (weight_pos r j).le
    simp only [A, B, c]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (mul_nonneg (w _ _) (w _ _)),
      ENNReal.ofReal_mul (w _ _), ENNReal.ofReal_add (add_nonneg (w _ _) (w _ _)) (w _ _),
      ENNReal.ofReal_add (w _ _) (w _ _)]
    ring
  have h3 : ∀ x y z : ℝ≥0∞, (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := fun x y z => by
    have h := sq_tsum_mul_le ![x, y, z] ![1, 1, 1]
    simp only [tsum_fintype, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_one, one_pow] at h
    refine h.trans (le_of_eq ?_)
    ring
  set P := fun n : ℤ => ∑' k, (A k * B (n - k)) ^ 2 with hP
  have hPsum : ∑' n, P n = (∑' k, A k ^ 2) * ∑' k, B k ^ 2 := by
    rw [hP, ENNReal.tsum_comm, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun k => ?_
    simp only [mul_pow, ENNReal.tsum_mul_left]
    exact congrArg (A k ^ 2 * ·) ((Equiv.subRight k).tsum_eq fun m => B m ^ 2)
  have hshift : ∀ n, (∑' k, B (n - k) ^ 2) = ∑' k, B k ^ 2 := fun n =>
    (Equiv.subLeft n).tsum_eq fun m => B m ^ 2
  have h1 : ∀ n, (∑' k, A k * B (n - k) * c k) ^ 2 ≤ P n * S := fun n => by
    rw [← hcS]
    exact sq_tsum_mul_le _ _
  have h2 : ∀ n, (∑' k, A k * B (n - k) * c (n - k)) ^ 2 ≤ P n * S := fun n => by
    refine (sq_tsum_mul_le _ _).trans (le_of_eq (congrArg (P n * ·) ?_))
    rw [← hcS]
    exact (Equiv.subLeft n).tsum_eq fun m => c m ^ 2
  have h4 : ∀ n, (∑' k, A k * B (n - k) * c n) ^ 2 ≤
      ((∑' k, A k ^ 2) * ∑' k, B k ^ 2) * c n ^ 2 := fun n => by
    rw [ENNReal.tsum_mul_right, mul_pow, ← hshift n]
    exact mul_le_mul' (sq_tsum_mul_le _ _) le_rfl
  calc ∑' n, ENNReal.ofReal (weight t n) * (∑' k, a k * b (n - k)) ^ 2
      = ∑' n, (∑' k, ENNReal.ofReal (weight (t / 2) n) * (a k * b (n - k))) ^ 2 := by
        refine tsum_congr fun n => ?_
        rw [ENNReal.tsum_mul_left, mul_pow, hsq]
    _ ≤ ∑' n, ENNReal.ofReal (4 ^ (s / 2)) ^ 2 * (3 * (P n * S + P n * S +
          ((∑' k, A k ^ 2) * ∑' k, B k ^ 2) * c n ^ 2)) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        refine (pow_le_pow_left' (ENNReal.tsum_le_tsum (hpt n)) 2).trans ?_
        rw [ENNReal.tsum_mul_left, mul_pow, ENNReal.tsum_add, ENNReal.tsum_add]
        exact mul_le_mul' le_rfl ((h3 _ _ _).trans
          (mul_le_mul' le_rfl (add_le_add (add_le_add (h1 n) (h2 n)) (h4 n))))
    _ = D * ((∑' k, A k ^ 2) * ∑' k, B k ^ 2) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add,
          ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, hPsum, hcS, hD]
        ring
    _ = _ := by simp only [A, B, mul_pow, hsq, mul_assoc]

end SobolevCircle
