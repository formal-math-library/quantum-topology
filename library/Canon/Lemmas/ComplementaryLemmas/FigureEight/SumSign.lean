import Canon.Lemmas.VolumeConjecture.FigureEightStructure
import Canon.Lemmas.VolumeConjecture.SumBounds

/-!
# The sign of Habiro's sum for the figure-eight knot

At `q = exp (2πi a / N)`, `a` a real number near `1`, Habiro's sum for the figure-eight knot is a
real number.  Its factors are negative for the first indices, then positive, and negative again at
the end, and as soon as the largest partial product is greater than `2` in absolute value the sum
has the sign of the product of the first negative factors.

## Main results

* `ComplementaryLemmas.FigureEight.prod_mul_sum_prod_pos`: a sum of partial products with one dominant
  block has the sign of the product that begins the block.
* `ComplementaryLemmas.FigureEight.neg_one_pow_mul_figureEightSum_pos`: the sign of Habiro's sum.
-/

open Finset Real VolumeConjecture

namespace ComplementaryLemmas.FigureEight

/-- Let `|g i| ≤ 1/2` for `i < m` and for `n ≤ i`, and `g i ≥ 0` between.  If a partial product
`g 0 ⋯ g (k - 1)` with `m ≤ k < n` is greater than `2` in absolute value, the sum of all partial
products has the sign of `g 0 ⋯ g (m - 1)`. -/
theorem prod_mul_sum_prod_pos (g : ℕ → ℝ) {N m k n : ℕ} (hmk : m ≤ k) (hkn : k < n) (hnN : n < N)
    (h₁ : ∀ i, i < m → |g i| ≤ 1 / 2) (h₂ : ∀ i, m ≤ i → i < n → 0 ≤ g i)
    (h₃ : ∀ i, n ≤ i → i + 1 < N → |g i| ≤ 1 / 2) (hk : 2 < |∏ i ∈ range k, g i|) :
    0 < (∏ i ∈ range m, g i) * ∑ j ∈ range N, ∏ i ∈ range j, g i := by
  set P : ℕ → ℝ := fun j => ∏ i ∈ range j, g i with hP
  have hB : ∀ j ∈ Ico m (n + 1), P m * P j = |P m| * |P j| := fun j hj => by
    obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
    have h0 : 0 ≤ ∏ i ∈ Ico m j, g i := prod_nonneg fun i hi => h₂ i (mem_Ico.1 hi).1 (by
      have := (mem_Ico.1 hi).2
      omega)
    rw [hP]
    simp only
    rw [prod_range_eq_mul_Ico g hj1, abs_mul, abs_of_nonneg h0, ← mul_assoc, ← mul_assoc,
      abs_mul_abs_self]
  have hm0 : 0 < |P m| := abs_pos.2 fun h0 => by
    have h : P k = 0 := (prod_range_eq_mul_Ico g hmk).trans (by
      rw [show ∏ i ∈ range m, g i = 0 from h0, zero_mul])
    rw [show ∏ i ∈ range k, g i = 0 from h, abs_zero] at hk
    linarith
  -- the first block
  have hA : |∑ j ∈ range m, P j| ≤ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => ?_).trans
      (sum_geometric_two_le m))
    have h := abs_prod_Ico_le_half_pow g (m := 0) (k := j) fun i hi => h₁ i (by
      have := (mem_Ico.1 hi).2
      have := mem_range.1 hj
      omega)
    rwa [Nat.sub_zero, ← range_eq_Ico] at h
  -- the last block
  have hC : |∑ j ∈ Ico (n + 1) N, P j| ≤ |P n| := by
    calc |∑ j ∈ Ico (n + 1) N, P j| ≤ ∑ j ∈ Ico (n + 1) N, |P n| * (1 / 2 : ℝ) ^ (j - n) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
          obtain ⟨hj1, hj2⟩ := mem_Ico.1 hj
          rw [hP]
          simp only
          rw [prod_range_eq_mul_Ico g (by omega : n ≤ j), abs_mul]
          refine mul_le_mul_of_nonneg_left (abs_prod_Ico_le_half_pow g fun i hi => ?_)
            (abs_nonneg _)
          obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
          exact h₃ i hi1 (by omega)
      _ = |P n| * (1 / 2 * ∑ j ∈ range (N - (n + 1)), (1 / 2 : ℝ) ^ j) := by
          have e : ∀ j, (1 / 2 : ℝ) ^ (n + 1 + j - n) = 1 / 2 * (1 / 2) ^ j := fun j => by
            rw [show n + 1 + j - n = j + 1 by omega, pow_succ, mul_comm]
          simp only [← mul_sum, sum_Ico_eq_sum_range, e]
      _ ≤ |P n| * 1 := mul_le_mul_of_nonneg_left (by linarith [sum_geometric_two_le (N - (n + 1))])
          (abs_nonneg _)
      _ = |P n| := mul_one _
  -- the middle block
  have hBge : |P k| + |P n| ≤ ∑ j ∈ Ico m (n + 1), |P j| := by
    rw [← sum_pair (f := fun j => |P j|) hkn.ne]
    refine sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => abs_nonneg _
    rw [mem_insert, mem_singleton] at hj
    rw [mem_Ico]
    omega
  have hsplit : ∑ j ∈ range N, P j =
      ∑ j ∈ range m, P j + ∑ j ∈ Ico m (n + 1), P j + ∑ j ∈ Ico (n + 1) N, P j := by
    rw [sum_range_add_sum_Ico _ (by omega : m ≤ n + 1),
      sum_range_add_sum_Ico _ (by omega : n + 1 ≤ N)]
  have hBe : P m * ∑ j ∈ Ico m (n + 1), P j = |P m| * ∑ j ∈ Ico m (n + 1), |P j| := by
    rw [mul_sum, mul_sum, sum_congr rfl hB]
  have hA' := neg_abs_le (P m * ∑ j ∈ range m, P j)
  have hC' := neg_abs_le (P m * ∑ j ∈ Ico (n + 1) N, P j)
  rw [abs_mul] at hA' hC'
  have h1 := mul_le_mul_of_nonneg_left hA hm0.le
  have h2 := mul_le_mul_of_nonneg_left hC hm0.le
  have h3 := mul_le_mul_of_nonneg_left hBge hm0.le
  have h4 : |P m| * 2 < |P m| * |P k| := mul_lt_mul_of_pos_left hk hm0
  show 0 < P m * ∑ j ∈ range N, P j
  rw [hsplit, mul_add, mul_add, hBe]
  rw [mul_add] at h3
  linarith

/-- **The sign of Habiro's sum.**  Let `|a - 1| ≤ 1/10` and let the largest partial product be
greater than `2` in absolute value.  Then Habiro's sum for the figure-eight knot at
`q = exp (2πi a / N)` has the sign `(-1) ^ m`, where `m` is the number of indices `i ≥ 1` with
`i πa / N ≤ π |a - 1|`. -/
theorem neg_one_pow_mul_figureEightSum_pos {a : ℝ} (ha : |a - 1| ≤ 1 / 10) {N : ℕ} (hN : 27 ≤ N)
    (hP : 2 < |figureEightProd a N (figureEightIndex a N)|) :
    0 < (-1) ^ ⌊π * |a - 1| / (π * a / N)⌋₊ * figureEightSum a N := by
  have hpi := Real.pi_pos
  obtain ⟨hy0, hy1⟩ := pi_mul_abs_sub_one_mem ha
  obtain ⟨hθ1, hθ2⟩ := figureEightAngle_mem ha
  have hcosy := three_quarters_le_cos_two_mul hy0 hy1
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  have ha0 : 0 < a := by linarith
  have hNr : (27 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hay : π * a ≤ π + π * |a - 1| := by nlinarith [le_abs_self (a - 1)]
  have hfac : ∀ i : ℕ, figureEightFactor a N (i + 1) =
      2 * cos (2 * (π * |a - 1|)) - 2 * cos (2 * (((i : ℝ) + 1) * (π * a / N))) := fun i => by
    rw [figureEightFactor_eq]
    push_cast
    rfl
  set y := π * |a - 1|
  set η := π * a / N with hη
  have hη0 : 0 < η := by positivity
  have hηN : η * N = π * a := div_mul_cancel₀ _ hN0.ne'
  have hη1 : η ≤ π / 15 - π / 100 := by
    rw [hη, div_le_iff₀ hN0]
    nlinarith
  -- translation between indices and angles
  have hle : ∀ (x : ℝ) (i : ℕ), 0 ≤ x → (i < ⌊x / η⌋₊ ↔ ((i : ℝ) + 1) * η ≤ x) := by
    intro x i hx
    rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff (div_nonneg hx hη0.le), le_div_iff₀ hη0]
    push_cast
    rfl
  have hpos : ∀ i : ℕ, 0 < ((i : ℝ) + 1) * η := fun i => by positivity
  -- the factors are negative near the multiples of `π`
  have hneg : ∀ (i : ℕ) (s : ℤ), |((i : ℝ) + 1) * η - s * π| ≤ y →
      -(1 / 2) ≤ figureEightFactor a N (i + 1) ∧ figureEightFactor a N (i + 1) ≤ 0 := by
    intro i s h
    have h1 := cos_two_mul_le_of_abs_le (by linarith : y ≤ π / 2) h
    rw [show 2 * (((i : ℝ) + 1) * η - s * π) = 2 * (((i : ℝ) + 1) * η) - s * (2 * π) by ring,
      Real.cos_sub_int_mul_two_pi] at h1
    have h2 := Real.cos_le_one (2 * (((i : ℝ) + 1) * η))
    rw [hfac]
    constructor <;> linarith
  have hfirst : ∀ i : ℕ, i < ⌊y / η⌋₊ → -(1 / 2) ≤ figureEightFactor a N (i + 1) ∧
      figureEightFactor a N (i + 1) ≤ 0 := fun i hi => hneg i 0 (by
    rw [Int.cast_zero, zero_mul, sub_zero, abs_of_pos (hpos i)]
    exact (hle y i hy0).1 hi)
  have key := prod_mul_sum_prod_pos (fun i => figureEightFactor a N (i + 1)) (N := N)
    (m := ⌊y / η⌋₊) (k := figureEightIndex a N) (n := min ⌊(π - y) / η⌋₊ (N - 1))
    (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hη0.le))
    (by
      have h1 := Nat.floor_le (div_nonneg (by linarith : 0 ≤ π - figureEightAngle a) hη0.le)
      rw [lt_min_iff]
      constructor
      · rw [hle _ _ (by linarith)]
        have h2 : (figureEightIndex a N : ℝ) * η ≤ π - figureEightAngle a :=
          (le_div_iff₀ hη0).1 h1
        linarith
      · have h2 : (figureEightIndex a N : ℝ) * η ≤ π - figureEightAngle a :=
          (le_div_iff₀ hη0).1 h1
        have h3 : ((figureEightIndex a N : ℝ) + 2) * η ≤ N * η := by
          nlinarith
        have h4 : figureEightIndex a N + 2 ≤ N := by
          exact_mod_cast le_of_mul_le_mul_right h3 hη0
        omega)
    (by
      have := min_le_right ⌊(π - y) / η⌋₊ (N - 1)
      omega)
    (fun i hi => abs_le.2 ⟨(hfirst i hi).1, (hfirst i hi).2.trans (by norm_num)⟩)
    (fun i hi1 hi2 => by
      have h1 := cos_two_mul_le_of_le_of_le hy0
        (not_le.1 (mt (hle y i hy0).2 (not_lt.2 hi1))).le
        ((hle (π - y) i (by linarith)).1 (hi2.trans_le (min_le_left _ _)))
      rw [hfac]
      linarith)
    (fun i hi1 hi2 => by
      have h1 : π - y < ((i : ℝ) + 1) * η := by
        refine not_le.1 (mt (hle (π - y) i (by linarith)).2 fun h => ?_)
        rw [min_le_iff] at hi1
        omega
      have h2 : ((i : ℝ) + 1) * η < N * η :=
        mul_lt_mul_of_pos_right (by exact_mod_cast hi2) hη0
      have h3 := hneg i 1 (by
        rw [Int.cast_one, one_mul, abs_le]
        constructor <;> linarith)
      exact abs_le.2 ⟨h3.1, h3.2.trans (by norm_num)⟩)
    hP
  have h1 : ∏ i ∈ range ⌊y / η⌋₊, figureEightFactor a N (i + 1) =
      (-1) ^ ⌊y / η⌋₊ * ∏ i ∈ range ⌊y / η⌋₊, -figureEightFactor a N (i + 1) := by
    rw [prod_neg, card_range, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have h2 : 0 ≤ ∏ i ∈ range ⌊y / η⌋₊, -figureEightFactor a N (i + 1) :=
    prod_nonneg fun i hi => neg_nonneg.2 (hfirst i (mem_range.1 hi)).2
  rw [h1, mul_comm ((-1) ^ _) (∏ i ∈ _, _), mul_assoc] at key
  exact pos_of_mul_pos_right key h2

end ComplementaryLemmas.FigureEight
