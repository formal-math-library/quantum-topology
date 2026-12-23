/-
Gaussian sums over a shifted lattice, uniformly in the step and in the shift.
-/
import Canon.Lemmas.Analysis.Asymptotics.GaussianWindow.Sum
import Mathlib.Data.Int.Interval

/-!
# Gaussian sums over a shifted lattice

For a small step `η > 0` and an arbitrary real shift `s` the sample points `η (j - s)`, `j` an
integer, make a lattice of step `η`.  On the window `η t ^ 4 ≤ 1` the sum of an expansion, weighted
by a Gaussian, is a polynomial in `η ^ 2` up to an error that does not depend on the shift.

## Main definitions

* `GaussianWindow.shiftedWindow`: the integers whose sample points are in the window.
* `GaussianWindow.shiftedSum`: the weighted sum over the window.

## Main results

* `GaussianWindow.exists_shiftedSum_expansion`: the expansion of the sum.
* `GaussianWindow.exists_abs_shiftedSum_sub_sqrt_le`: its leading term.
-/

noncomputable section

namespace GaussianWindow

open Finset Polynomial MeasureTheory

variable {a : ℝ}

/-- The sample point `η (j - s)`. -/
def shiftedPoint (η s : ℝ) (j : ℤ) : ℝ := η * ((j : ℝ) - s)

/-- An interval of integers that contains the window about `s`. -/
def shiftedRange (η s : ℝ) : Finset ℤ := Finset.Icc ⌊s - (η ^ 2)⁻¹⌋ ⌈s + (η ^ 2)⁻¹⌉

/-- The integers `j` whose sample points `t` satisfy `η t ^ 4 ≤ 1`. -/
def shiftedWindow (η s : ℝ) : Finset ℤ :=
  (shiftedRange η s).filter fun j => η * shiftedPoint η s j ^ 4 ≤ 1

/-- The sum `η ∑ exp (-a t ^ 2) G η t` over the sample points in the window. -/
def shiftedSum (a : ℝ) (G : ℝ → ℝ → ℝ) (η s : ℝ) : ℝ :=
  η * ∑ j ∈ shiftedWindow η s, Real.exp (-a * shiftedPoint η s j ^ 2) * G η (shiftedPoint η s j)

/-- For a step of at most one the window consists of all the integers with `η t ^ 4 ≤ 1`. -/
theorem mem_shiftedWindow {η s : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) {j : ℤ} :
    j ∈ shiftedWindow η s ↔ η * shiftedPoint η s j ^ 4 ≤ 1 := by
  refine ⟨fun h => (mem_filter.1 h).2, fun h => mem_filter.2 ⟨?_, h⟩⟩
  have hd : |(j : ℝ) - s| ≤ (η ^ 2)⁻¹ := by
    by_contra! hc
    have h2 : 1 / η < η * |(j : ℝ) - s| := by
      calc 1 / η = η * (η ^ 2)⁻¹ := by field_simp
        _ < _ := mul_lt_mul_of_pos_left hc h0
    have h3 : (1 / η) ^ 4 < shiftedPoint η s j ^ 4 := by
      rw [shiftedPoint, ← Even.pow_abs ⟨2, rfl⟩ (η * ((j : ℝ) - s)), abs_mul, abs_of_pos h0]
      exact pow_lt_pow_left₀ h2 (by positivity) (by norm_num)
    have h4 : 1 ≤ η * (1 / η) ^ 4 := by
      rw [div_pow, one_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_of_le_one h0.le h1 (by norm_num)
    nlinarith [mul_lt_mul_of_pos_left h3 h0]
  obtain ⟨h2, h3⟩ := abs_le.1 hd
  refine Finset.mem_Icc.2 ⟨?_, ?_⟩
  · exact Int.floor_le_iff.2 (by linarith)
  · exact Int.le_ceil_iff.2 (by linarith)

/-- The interval around the window has at most `5 / η ^ 2` integers. -/
theorem card_shiftedRange_le {η s : ℝ} (h0 : 0 < η) (h1 : η ≤ 1) :
    ((shiftedRange η s).card : ℝ) ≤ 5 * (η ^ 2)⁻¹ := by
  have hi : 1 ≤ (η ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ h0.le h1)
  have hle : ⌊s - (η ^ 2)⁻¹⌋ ≤ ⌈s + (η ^ 2)⁻¹⌉ + 1 := by
    have : (⌊s - (η ^ 2)⁻¹⌋ : ℝ) ≤ ((⌈s + (η ^ 2)⁻¹⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le (s - (η ^ 2)⁻¹), Int.le_ceil (s + (η ^ 2)⁻¹)]
    exact_mod_cast this
  have hc : ((shiftedRange η s).card : ℝ) =
      (⌈s + (η ^ 2)⁻¹⌉ : ℝ) + 1 - ⌊s - (η ^ 2)⁻¹⌋ := by
    exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) (Int.card_Icc_of_le _ _ hle)
  rw [hc]
  linarith [Int.lt_floor_add_one (s - (η ^ 2)⁻¹), Int.ceil_lt_add_one (s + (η ^ 2)⁻¹)]

/-- The sums over long intervals of the lattice differ from the integral by `O(η ^ K)`. -/
theorem exists_abs_shiftedRange_sub_integral_le (ha : 0 < a) (Q : ℝ[X]) (K : ℕ) :
    ∃ C, ∀ η s : ℝ, 0 < η → η ≤ 1 →
      |η * ∑ j ∈ shiftedRange η s, weight a Q (shiftedPoint η s j) - ∫ t, weight a Q t| ≤
        C * η ^ K := by
  obtain ⟨A, hA, htail⟩ := exists_tail_le ha Q K
  have hdec : ∀ j, ∃ C, 0 ≤ C ∧ ∀ t, |tower a Q (j + 1) t| * (1 + |t|) ^ K ≤ C := fun j =>
    exists_weight_decay ha (derivPoly a Q j) K
  choose B hB hBt using hdec
  have hE : ∀ y, |tower a Q (K + 2) y| ≤ B (K + 1) := fun y =>
    le_trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (one_le_one_add_abs y)))
      (hBt (K + 1) y)
  refine ⟨5 * ((1 + ∑ j ∈ range (K + 2), |EulerMaclaurin.coeff j|) * B (K + 1)) + A +
    2 * (∑ j ∈ range (K + 1), |EulerMaclaurin.coeff (j + 1)| * B j), fun η s hη hη1 => ?_⟩
  set l := ⌊s - (η ^ 2)⁻¹⌋ with hl
  set u := ⌈s + (η ^ 2)⁻¹⌉ with hu
  set n := (u + 1 - l).toNat with hn
  set x := η * ((l : ℝ) - 1 - s) with hx
  set v := x + n * η with hv
  have hi : 1 / η = η * (η ^ 2)⁻¹ := by field_simp
  have hlu : l ≤ u + 1 := by
    have : (l : ℝ) ≤ ((u + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.floor_le (s - (η ^ 2)⁻¹), Int.le_ceil (s + (η ^ 2)⁻¹),
        inv_nonneg.2 (sq_nonneg η)]
    exact_mod_cast this
  have hnR : (n : ℝ) = (u : ℝ) + 1 - l := by
    exact_mod_cast congrArg (fun m : ℤ => (m : ℝ))
      (Int.toNat_of_nonneg (show 0 ≤ u + 1 - l by omega))
  have hn5 : (n : ℝ) ≤ 5 * (η ^ 2)⁻¹ := by
    refine le_trans (le_of_eq ?_) (card_shiftedRange_le (s := s) hη hη1)
    rw [shiftedRange, Int.card_Icc, hn]
  have hxT : x ≤ -(1 / η) := by
    rw [hx, hi, ← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [Int.floor_le (s - (η ^ 2)⁻¹)]) hη.le
  have hvT : 1 / η ≤ v := by
    rw [hv, hx, hnR, hi, show η * ((l : ℝ) - 1 - s) + ((u : ℝ) + 1 - l) * η = η * ((u : ℝ) - s)
      by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [Int.le_ceil (s + (η ^ 2)⁻¹)]) hη.le
  have hT0 : 0 < 1 / η := one_div_pos.2 hη
  have hxv : x ≤ v := by linarith
  have hsum : ∑ j ∈ shiftedRange η s, weight a Q (shiftedPoint η s j) =
      ∑ k ∈ range n, tower a Q 1 (x + ((k : ℝ) + 1) * η) := by
    rw [shiftedRange, Int.Icc_eq_finset_map, Finset.sum_map]
    refine sum_congr rfl fun k _ => ?_
    show weight a Q _ = weight a Q _
    congr 1
    simp [shiftedPoint, hx, hl]
    ring
  have hem := EulerMaclaurin.abs_sum_step_sub_le (a := x) (b := v)
    (fun j y _ => hasDerivAt_tower a Q j y) (show 1 ≤ K + 2 by omega) (fun y _ => hE y)
    hη.le ⟨le_rfl, hxv⟩ (n := n) ⟨hxv, le_rfl⟩
  rw [← hv, ← hsum] at hem
  have hb : ∀ y, 1 / η ≤ |y| → ∀ j, |tower a Q (j + 1) y| ≤ B j * η ^ K := by
    intro y hy j
    have h := le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hT0.le (show 1 / η ≤ 1 + |y| by linarith) K) (abs_nonneg _)) (hBt j y)
    rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)] at h
    exact h
  have hbd : ∀ j ∈ range (K + 1), |EulerMaclaurin.coeff (j + 1) * η ^ (j + 1) *
      (tower a Q (j + 1) v - tower a Q (j + 1) x)| ≤
        2 * (|EulerMaclaurin.coeff (j + 1)| * B j) * η ^ K := by
    intro j _
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hη]
    have h1 := hb v (le_abs.2 (Or.inl hvT)) j
    have h2 := hb x (le_abs.2 (Or.inr (by linarith))) j
    calc _ ≤ |EulerMaclaurin.coeff (j + 1)| * 1 * (2 * (B j * η ^ K)) := by
          gcongr
          · exact pow_le_one₀ hη.le hη1
          · exact (abs_sub _ _).trans (by linarith)
      _ = _ := by ring
  have hdiff : EulerMaclaurin.primitiveSum (tower a Q) (K + 2) η v -
      EulerMaclaurin.primitiveSum (tower a Q) (K + 2) η x =
      (∫ t in x..v, weight a Q t) + ∑ j ∈ range (K + 1), EulerMaclaurin.coeff (j + 1) *
        η ^ (j + 1) * (tower a Q (j + 1) v - tower a Q (j + 1) x) := by
    simp only [EulerMaclaurin.primitiveSum]
    rw [← sum_sub_distrib, sum_range_succ', add_comm]
    congr 1
    · simp only [tower, EulerMaclaurin.coeff_zero, pow_zero, one_mul]
      rw [intervalIntegral.integral_interval_sub_left] <;>
        exact (continuous_weight a Q).intervalIntegrable _ _
    · exact sum_congr rfl fun j _ => by ring
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hbd)
  rw [← sum_mul, ← mul_sum] at hs
  have ht := htail (1 / η) x v hT0 hxT hvT
  rw [div_pow, one_pow, div_div_eq_mul_div, div_one] at ht
  have hem' : |(∫ t in x..v, weight a Q t) + (∑ j ∈ range (K + 1), EulerMaclaurin.coeff (j + 1) *
      η ^ (j + 1) * (tower a Q (j + 1) v - tower a Q (j + 1) x)) -
      η * ∑ j ∈ shiftedRange η s, weight a Q (shiftedPoint η s j)| ≤
      5 * ((1 + ∑ j ∈ range (K + 2), |EulerMaclaurin.coeff j|) * B (K + 1)) * η ^ K := by
    rw [← hdiff]
    refine hem.trans ?_
    calc _ ≤ 5 * (η ^ 2)⁻¹ * ((1 + ∑ j ∈ range (K + 2), |EulerMaclaurin.coeff j|) * B (K + 1) *
          η ^ (K + 2)) := mul_le_mul_of_nonneg_right hn5 (by have := hB (K + 1); positivity)
      _ = _ := by field_simp; ring
  rw [abs_le] at hem' hs ht ⊢
  rw [add_mul, add_mul]
  constructor <;> linarith

/-- Outside the window the weighted sum is `O(η ^ K)`. -/
theorem exists_shiftedRange_outside_le (ha : 0 < a) (Q : ℝ[X]) (K : ℕ) :
    ∃ C, ∀ η s : ℝ, 0 < η → η ≤ 1 → |η * ∑ j ∈ (shiftedRange η s).filter
      (fun j => ¬η * shiftedPoint η s j ^ 4 ≤ 1), weight a Q (shiftedPoint η s j)| ≤ C * η ^ K := by
  obtain ⟨C, hC, h⟩ := exists_weight_decay ha Q (4 * (K + 1))
  refine ⟨5 * C, fun η s hη hη1 => ?_⟩
  rw [abs_mul, abs_of_pos hη]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_card_nsmul _ _ (C * η ^ (K + 1)) fun j hj => ?_)) hη.le).trans ?_
  · set t := shiftedPoint η s j
    have ht : 1 < η * t ^ 4 := not_le.1 (mem_filter.1 hj).2
    have h1 : 1 ≤ η * (1 + |t|) ^ 4 := ht.le.trans (mul_le_mul_of_nonneg_left (by
      rw [← Even.pow_abs ⟨2, rfl⟩ t]
      exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 4) hη.le)
    calc |weight a Q t| ≤ |weight a Q t| * (η * (1 + |t|) ^ 4) ^ (K + 1) :=
          le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h1)
      _ = (|weight a Q t| * (1 + |t|) ^ (4 * (K + 1))) * η ^ (K + 1) := by
          rw [pow_mul, mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (h t) (by positivity)
  · rw [nsmul_eq_mul]
    calc _ ≤ η * (5 * (η ^ 2)⁻¹ * (C * η ^ (K + 1))) := by
          gcongr
          exact le_trans (by exact_mod_cast card_filter_le _ _) (card_shiftedRange_le hη hη1)
      _ = 5 * C * η ^ K := by field_simp; ring

/-- The window sum of a polynomial differs from its integral by `O(η ^ K)`. -/
theorem exists_shiftedSum_eval (ha : 0 < a) (Q : ℝ[X]) (K : ℕ) :
    ∃ C, ∀ η s : ℝ, 0 < η → η ≤ 1 →
      |shiftedSum a (fun _ t => Q.eval t) η s - ∫ t, weight a Q t| ≤ C * η ^ K := by
  obtain ⟨C₁, h₁⟩ := exists_abs_shiftedRange_sub_integral_le ha Q K
  obtain ⟨C₂, h₂⟩ := exists_shiftedRange_outside_le ha Q K
  refine ⟨C₁ + C₂, fun η s hη hη1 => ?_⟩
  have h3 := h₁ η s hη hη1
  have h4 := h₂ η s hη hη1
  rw [← sum_filter_add_sum_filter_not (shiftedRange η s)
    (fun j => η * shiftedPoint η s j ^ 4 ≤ 1), mul_add] at h3
  have e : shiftedSum a (fun _ t => Q.eval t) η s =
      η * ∑ j ∈ shiftedWindow η s, weight a Q (shiftedPoint η s j) := by
    rw [shiftedSum]
    exact congrArg _ (sum_congr rfl fun j _ => mul_comm _ _)
  rw [e, shiftedWindow]
  rw [abs_le] at h3 h4 ⊢
  rw [add_mul]
  constructor <;> linarith

/-- The window sum of a bounded function is of the order of its bound. -/
theorem exists_abs_shiftedSum_le (ha : 0 < a) {K : ℕ} {G : ℝ → ℝ → ℝ} (hG : IsBound K G) :
    ∃ C η₁ : ℝ, 0 < η₁ ∧ ∀ η s : ℝ, 0 < η → η < η₁ → |shiftedSum a G η s| ≤ C * η ^ K := by
  obtain ⟨C, D, η₀, hC, hη₀, hη₀1, hb⟩ := hG
  set P : ℝ[X] := (2 * (1 + X ^ 2)) ^ D with hP
  obtain ⟨A, hA⟩ := exists_shiftedSum_eval ha P 0
  refine ⟨C * (A + ∫ t, weight a P t), η₀, hη₀, fun η s hη hη0 => ?_⟩
  have hη1 : η ≤ 1 := hη0.le.trans hη₀1
  have hN := hA η s hη hη1
  simp only [pow_zero, mul_one] at hN
  calc |shiftedSum a G η s|
      ≤ C * η ^ K * shiftedSum a (fun _ t => P.eval t) η s := by
        rw [shiftedSum, shiftedSum, abs_mul, abs_of_pos hη, mul_left_comm]
        refine mul_le_mul_of_nonneg_left ?_ hη.le
        rw [mul_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
        rw [abs_mul, abs_of_pos (Real.exp_pos _), mul_left_comm]
        refine mul_le_mul_of_nonneg_left ((hb _ _ hη hη0 (mem_filter.1 hj).2).trans ?_)
          (Real.exp_nonneg _)
        simp only [hP, eval_pow, eval_mul, eval_add, eval_one, eval_X, eval_ofNat]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ D) (by positivity)
        nlinarith [sq_nonneg (|shiftedPoint η s j| - 1), sq_abs (shiftedPoint η s j),
          abs_nonneg (shiftedPoint η s j)]
    _ ≤ C * η ^ K * (A + ∫ t, weight a P t) := by
        gcongr
        linarith [(abs_le.1 hN).2]
    _ = _ := by ring

/-- The window sum is additive. -/
theorem shiftedSum_add (G H : ℝ → ℝ → ℝ) (η s : ℝ) :
    shiftedSum a (fun η t => G η t + H η t) η s = shiftedSum a G η s + shiftedSum a H η s := by
  simp only [shiftedSum, mul_add, sum_add_distrib]

/-- The leading term of a window sum, uniformly in the shift. -/
theorem exists_abs_shiftedSum_sub_sqrt_le (ha : 0 < a) {G : ℝ → ℝ → ℝ} {b : ℝ}
    (hG : IsBound 1 fun η t => G η t - b) :
    ∃ C η₁ : ℝ, 0 < η₁ ∧ ∀ η s : ℝ, 0 < η → η < η₁ →
      |shiftedSum a G η s - b * Real.sqrt (Real.pi / a)| ≤ C * η := by
  obtain ⟨C, η₁, hη₁, hC⟩ := exists_abs_shiftedSum_le ha hG
  obtain ⟨A, hA⟩ := exists_shiftedSum_eval ha (Polynomial.C b) 1
  refine ⟨C + A, min η₁ 1, lt_min hη₁ one_pos, fun η s hη hη' => ?_⟩
  have h1 := hC η s hη (hη'.trans_le (min_le_left _ _))
  have h2 := hA η s hη (hη'.le.trans (min_le_right _ _))
  have hI : ∫ t, weight a (Polynomial.C b) t = b * Real.sqrt (Real.pi / a) := by
    simp only [weight, eval_C]
    rw [integral_const_mul, integral_gaussian]
  have e : shiftedSum a G η s = shiftedSum a (fun η t => G η t - b) η s +
      shiftedSum a (fun _ t => (Polynomial.C b).eval t) η s := by
    rw [← shiftedSum_add]
    simp
  rw [e, ← hI]
  rw [pow_one] at h1 h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

/-- The window sum of an expansion of order `2K + 1` is a polynomial in `η ^ 2` up to
`O(η ^ (2K))`, uniformly in the shift. -/
theorem exists_shiftedSum_expansion (ha : 0 < a) {K : ℕ} {G : ℝ → ℝ → ℝ}
    (hG : HasExpansion (2 * K + 1) G) :
    ∃ (c : ℕ → ℝ) (C η₁ : ℝ), 0 < η₁ ∧ ∀ η s : ℝ, 0 < η → η < η₁ →
      |shiftedSum a G η s - ∑ i ∈ range K, c i * (η ^ 2) ^ i| ≤ C * (η ^ 2) ^ K := by
  obtain ⟨Q, hQ, hR⟩ := hG
  obtain ⟨CR, η₁, hη₁, hCR⟩ := exists_abs_shiftedSum_le ha hR
  choose A hA using fun i => exists_shiftedSum_eval ha (Q i) (2 * K)
  refine ⟨fun i => ∫ t, weight a (Q (2 * i)) t,
    |CR| + (∑ i ∈ range (2 * K + 1), |A i|) + |∫ t, weight a (Q (2 * K)) t|, min η₁ 1,
    lt_min hη₁ one_pos, fun η s hη hη' => ?_⟩
  have hη1 : η ≤ 1 := hη'.le.trans (min_le_right _ _)
  have h1 := hCR η s hη (hη'.trans_le (min_le_left _ _))
  simp only [← pow_mul]
  have e : shiftedSum a G η s = shiftedSum a (fun η t =>
      G η t - ∑ i ∈ range (2 * K + 1), η ^ i * (Q i).eval t) η s +
        ∑ i ∈ range (2 * K + 1), η ^ i * shiftedSum a (fun _ t => (Q i).eval t) η s := by
    simp only [shiftedSum, mul_sub, sum_sub_distrib]
    rw [sum_congr rfl fun j (_ : j ∈ _) => mul_sum (range (2 * K + 1))
      (fun i => η ^ i * (Q i).eval (shiftedPoint η s j))
      (Real.exp (-a * shiftedPoint η s j ^ 2)), sum_comm, mul_sum (range (2 * K + 1))]
    rw [sum_congr rfl fun i (_ : i ∈ range (2 * K + 1)) =>
      show η ^ i * (η * ∑ j ∈ shiftedWindow η s,
          Real.exp (-a * shiftedPoint η s j ^ 2) * (Q i).eval (shiftedPoint η s j)) =
        η * ∑ j ∈ shiftedWindow η s,
          Real.exp (-a * shiftedPoint η s j ^ 2) * (η ^ i * (Q i).eval (shiftedPoint η s j)) by
        simp only [mul_sum]; exact sum_congr rfl fun j _ => by ring]
    ring
  have heven : ∀ L, ∑ i ∈ range (2 * L), η ^ i * ∫ t, weight a (Q i) t =
      ∑ i ∈ range L, (∫ t, weight a (Q (2 * i)) t) * η ^ (2 * i) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [show 2 * (L + 1) = 2 * L + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
        sum_range_succ (fun i => (∫ t, weight a (Q (2 * i)) t) * η ^ (2 * i)),
        integral_weight_eq_zero (Q := Q (2 * L + 1)) (fun t => by
          rw [hQ, pow_succ, pow_mul]; norm_num)]
      ring
  have h3 : |(∑ i ∈ range (2 * K + 1), η ^ i * shiftedSum a (fun _ t => (Q i).eval t) η s) -
      ∑ i ∈ range (2 * K + 1), η ^ i * ∫ t, weight a (Q i) t| ≤
        (∑ i ∈ range (2 * K + 1), |A i|) * η ^ (2 * K) := by
    rw [← sum_sub_distrib, sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub, abs_mul, abs_pow, abs_of_pos hη]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hη.le hη1)).trans
      ((hA i η s hη hη1).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
  have h4 : ∑ i ∈ range (2 * K + 1), η ^ i * ∫ t, weight a (Q i) t =
      (∑ i ∈ range K, (∫ t, weight a (Q (2 * i)) t) * η ^ (2 * i)) +
        η ^ (2 * K) * ∫ t, weight a (Q (2 * K)) t := by
    rw [sum_range_succ, heven]
  rw [e]
  rw [h4, abs_le] at h3
  have hK0 : 0 ≤ η ^ (2 * K) := by positivity
  have h5 : |η ^ (2 * K) * ∫ t, weight a (Q (2 * K)) t| ≤
      |∫ t, weight a (Q (2 * K)) t| * η ^ (2 * K) := by
    rw [abs_mul, abs_of_nonneg hK0, mul_comm]
  have h6 := h1.trans (le_trans (mul_le_mul_of_nonneg_right (le_abs_self CR) (pow_nonneg hη.le _))
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hη.le hη1 (Nat.le_succ (2 * K)))
      (abs_nonneg CR)))
  rw [abs_le] at h5 h6 ⊢
  rw [add_mul, add_mul]
  constructor <;> linarith

end GaussianWindow
