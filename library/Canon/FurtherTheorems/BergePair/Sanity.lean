/-
Tests for Berge's table.
-/
import Canon.Lemmas.Greene.BergeList
import Canon.Lemmas.FurtherTheorems.BergeKnots.Table
import Canon.FurtherTheorems.BergePair
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Order.Units
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `FurtherTheorems.BergeKnots.IsBergePair`

* The surgeries `r s ± 1` on the torus knots `T(r, s)` and `4 r s ± 1` on their cables stand in the
  table, and so do the surgeries `18` and `19` on the pretzel knot `P(-2, 3, 7)`.
* Each line of the table has a pair that stands in no other line.
* The pairs `(5n² + 5n + 1, 5n² - 1)`, for which Greene's genus bound is attained, are in the table.
* The lens spaces `L(10, 1)` and `L(33, 2)` are on no line: no pair `(p, k)` of the table has
  `q ≡ -k² (mod p)` for them.
* A class in the table generates the first homology: `k` is coprime to `p`, and `p` is positive.
* For positive numbers the table is the list `Greene.IsBergeParameter` of the lemmas.
-/

namespace FurtherTheorems.BergeKnots.IsBergePairSanity

/-! ### Knots with known surgeries -/

/-- The surgery `r s + 1` on the torus knot `T(r, s)`. -/
theorem torusKnot_add_one {r s : ℕ} (hs : 0 < s) (h : Nat.Coprime r s) :
    IsBergePair (r * s + 1) s :=
  .typeI r 1 (Nat.succ_pos _) (by exact_mod_cast hs) (by simpa using h) (by push_cast; ring)

/-- The surgery `r s - 1` on the torus knot `T(r, s)`. -/
theorem torusKnot_sub_one {r s : ℕ} (hs : 0 < s) (h : Nat.Coprime r s) (h1 : 1 < r * s) :
    IsBergePair (r * s - 1) s :=
  .typeI r (-1) (Nat.sub_pos_of_lt h1) (by exact_mod_cast hs) (by simpa using h)
    (by push_cast [Nat.cast_sub h1.le]; ring)

/-- The surgery `4 r s + 1` on the cable of winding number two of the torus knot `T(r, s)`. -/
theorem cable_add_one {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (h : Nat.Coprime r s) :
    IsBergePair (4 * (r * s) + 1) (2 * s) :=
  .typeII (2 * r) 1 (by omega) (by omega)
    (by rw [Int.gcd_mul_left]; simpa using h) (by push_cast; ring)

/-- The surgery `4 r s - 1` on the cable of winding number two of the torus knot `T(r, s)`. -/
theorem cable_sub_one {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) (h : Nat.Coprime r s) :
    IsBergePair (4 * (r * s) - 1) (2 * s) :=
  .typeII (2 * r) (-1) (by omega) (by omega) (by rw [Int.gcd_mul_left]; simpa using h) (by
    have : 0 < r * s := by positivity
    push_cast [Nat.cast_sub (show 1 ≤ 4 * (r * s) by omega)]
    ring)

/-- The surgery `18` on the pretzel knot `P(-2, 3, 7)`. -/
theorem pretzel_eighteen : IsBergePair 18 5 :=
  .typeIIIa 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The surgery `19` on the pretzel knot `P(-2, 3, 7)`. -/
theorem pretzel_nineteen : IsBergePair 19 7 :=
  .typeVII (by decide) (by decide)

/-- The pairs for which Greene's bound on the genus of the knot is attained. -/
theorem genus_bound_attained {n : ℕ} (hn : 0 < n) :
    IsBergePair (5 * n ^ 2 + 5 * n + 1) (5 * n ^ 2 - 1) :=
  .typeVIII (by have : (0 : ℤ) < n := by exact_mod_cast hn
                nlinarith)
    (Int.modEq_zero_iff_dvd.2 ⟨5 * n ^ 2 - 5 * n + 1, by push_cast; ring⟩)

/-! ### A pair for each line -/

/-- A pair of type I and no other. -/
theorem typeI_nine_five : IsBergePair 9 5 :=
  .typeI 2 (-1) (by decide) (by decide) (by decide) (by decide)

/-- A pair of type II and no other: the surgery `41` on a cable of a torus knot. -/
theorem typeII_fortyone_ten : IsBergePair 41 10 :=
  .typeII 4 1 (by decide) (by decide) (by decide) (by decide)

/-- A pair of type III (a) and no other. -/
theorem typeIIIa_thirtyfour_nine : IsBergePair 34 9 :=
  .typeIIIa 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A pair of type III (b) and no other. -/
theorem typeIIIb_fortysix_eleven : IsBergePair 46 11 :=
  .typeIIIb 2 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A pair of type IV (a) and no other. -/
theorem typeIVa_fiftyfive_twelve : IsBergePair 55 12 :=
  .typeIVa 5 1 (by decide) (by decide) (by decide) (by decide)

/-- A pair of type IV (b) and no other. -/
theorem typeIVb_seventy_thirteen : IsBergePair 70 13 :=
  .typeIVb 5 1 (by decide) (by decide) (by decide) (by decide)

/-- A pair of type V (a) and no other. -/
theorem typeVa_thirtyone_nine : IsBergePair 31 9 :=
  .typeVa 5 (-1) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A pair of type V (b) and no other. -/
theorem typeVb_fifty_eleven : IsBergePair 50 11 :=
  .typeVb 5 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A pair of type VII and no other. -/
theorem typeVII_thirteen_nine : IsBergePair 13 9 :=
  .typeVII (by decide) (by decide)

/-- A pair of type VIII and no other. -/
theorem typeVIII_eleven_eight : IsBergePair 11 8 :=
  .typeVIII (by decide) (by decide)

/-- A pair of type IX and no other. -/
theorem typeIX_thirtytwo_thirteen : IsBergePair 32 13 :=
  .typeIX (by decide) (by decide)

/-- A pair of type X and no other. -/
theorem typeX_thirtyseven_fourteen : IsBergePair 37 14 :=
  .typeX (by decide) (by decide)

/-- A pair of type XI: a negative number in the line of type IX. -/
theorem typeXI_fourteen_neg_nine : IsBergePair 14 (-9) :=
  .typeIX (by decide) (by decide)

/-- A pair of type XII: a negative number in the line of type X. -/
theorem typeXII_eleven_neg_eight : IsBergePair 11 (-8) :=
  .typeX (by decide) (by decide)

/-! ### Lens spaces that are not on the list -/

/-- A line of types III to V for a large `k`: with the cofactor `e` of `d`, the product `p e` is
`±c`, where `c ≡ b (d e)` modulo `k²`. -/
theorem dvd_of_modEq {p k d b c n : ℤ} {ε : ℤˣ} (hp : 0 ≤ p) (hn : 0 < n)
    (hc : p * n + |c| < k ^ 2) (hb : k ^ 2 ∣ b * n - c) (hd : d ∣ n)
    (h : p ≡ ε * (b * d) [ZMOD k ^ 2]) : p ∣ c := by
  obtain ⟨e, hde⟩ := hd
  obtain ⟨x, hx⟩ := h.symm.dvd
  obtain ⟨y, hy⟩ := hb
  have he : |e| ≤ n := Int.le_of_dvd hn ((abs_dvd _ _).2 ⟨d, by rw [hde, mul_comm]⟩)
  have h1 : |p * e - ε * c| < k ^ 2 := by
    have h2 := abs_sub (p * e) (ε * c)
    rw [abs_mul, abs_mul, Int.isUnit_iff_abs_eq.1 ε.isUnit, abs_of_nonneg hp, one_mul] at h2
    exact (h2.trans (by gcongr)).trans_lt hc
  have h2 : p * e - ε * c = 0 := Int.eq_zero_of_abs_lt_dvd
    ⟨x * e + ε * y, by linear_combination e * hx + ε * hy - ε * b * hde⟩ h1
  exact ⟨ε * e, by linear_combination -c * Int.units_coe_mul_self ε - ε * h2⟩

/-- A class of the table that is large against `p` is `±1`, `±2` or `±1/2`, or of type VII or
VIII. -/
theorem class_of_large {p : ℕ} {k : ℤ} (hk : 2 * p + 1 < k) (h : IsBergePair p k) :
    (p : ℤ) ∣ k - 1 ∨ (p : ℤ) ∣ k + 1 ∨ (p : ℤ) ∣ 2 * k - 1 ∨ (p : ℤ) ∣ 2 * k + 1 ∨
      (p : ℤ) ∣ k ^ 2 + k + 1 ∨ (p : ℤ) ∣ k ^ 2 - k - 1 := by
  have hp : (0 : ℤ) ≤ p := p.cast_nonneg
  have h1 : p * (2 * k + 1) + (k + 1) < k ^ 2 := by nlinarith
  rcases h with ⟨i, ε, hp, -, -, h⟩ | ⟨i, ε, hi, -, -, h⟩ | ⟨d, ε, -, -, hd, -, h⟩ |
    ⟨d, ε, -, -, hd, -, h⟩ | ⟨d, ε, -, -, hd, h⟩ | ⟨d, ε, -, -, hd, h⟩ |
    ⟨d, ε, hp, -, hd, -, h⟩ | ⟨d, ε, hp, -, hd, -, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · obtain rfl : p = 1 := by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast at h <;>
        rcases lt_trichotomy i 0 with hi | rfl | hi <;> first | omega | nlinarith
    exact .inl (by simp)
  · rcases Int.units_eq_one_or ε with rfl | rfl <;> push_cast at h <;> nlinarith
  · exact .inl (dvd_of_modEq hp (by omega) (by rw [abs_of_nonneg (by omega)]; nlinarith)
      ⟨2, by ring⟩ hd h)
  · exact .inr (.inl (dvd_neg.1 (dvd_of_modEq hp (by omega)
      (by rw [abs_neg, abs_of_nonneg (by omega)]; nlinarith) ⟨2, by ring⟩ hd h)))
  · exact .inr (.inl (dvd_neg.1 (dvd_of_modEq hp (by omega)
      (by rw [abs_neg, abs_of_nonneg (by omega)]; nlinarith) ⟨2, by ring⟩ hd h)))
  · exact .inl (dvd_of_modEq hp (by omega) (by rw [abs_of_nonneg (by omega)]; nlinarith)
      ⟨2, by ring⟩ hd h)
  · exact .inr (.inr (.inr (.inl (dvd_of_modEq (by omega) (by omega)
      (by rw [abs_of_nonneg (by omega)]; nlinarith) ⟨1, by ring⟩ hd h))))
  · exact .inr (.inr (.inl (dvd_neg.1 (dvd_of_modEq (by omega) (by omega)
      (by rw [abs_neg, abs_of_nonneg (by omega)]; nlinarith) ⟨1, by ring⟩ hd h))))
  · exact .inr (.inr (.inr (.inr (.inl (Int.modEq_zero_iff_dvd.1 h)))))
  · exact .inr (.inr (.inr (.inr (.inr (Int.modEq_zero_iff_dvd.1 h)))))
  · nlinarith
  · nlinarith

/-- The lines of the table with a bound for the divisor. -/
theorem bounded_lines {p : ℕ} {k : ℤ} (hk : 1 < k) (h : IsBergePair p k) :
    (∃ ε : ℤˣ, k ∣ p - ε ∧ Int.gcd ((p - ε) / k) k ∈ ({1, 2} : Finset ℕ)) ∨
    (∃ d ∈ Finset.Icc (-(2 * k + 1)) (2 * k + 1), ∃ ε : ℤˣ,
      d ∣ k + 1 ∧ Odd ((k + 1) / d) ∧ p ≡ ε * ((2 * k - 1) * d) [ZMOD k ^ 2] ∨
      d ∣ k - 1 ∧ Odd ((k - 1) / d) ∧ p ≡ ε * ((2 * k + 1) * d) [ZMOD k ^ 2] ∨
      d ∣ 2 * k + 1 ∧ p ≡ ε * ((k - 1) * d) [ZMOD k ^ 2] ∨
      d ∣ 2 * k - 1 ∧ p ≡ ε * ((k + 1) * d) [ZMOD k ^ 2] ∨
      d ∣ k + 1 ∧ Odd d ∧ p ≡ ε * ((k + 1) * d) [ZMOD k ^ 2] ∨
      d ∣ k - 1 ∧ Odd d ∧ p ≡ ε * ((k - 1) * d) [ZMOD k ^ 2]) ∨
    (p : ℤ) ∣ k ^ 2 + k + 1 ∨ (p : ℤ) ∣ k ^ 2 - k - 1 ∨ 11 * (p : ℤ) = 2 * k ^ 2 + k + 1 := by
  have hI {i : ℤ} {ε : ℤˣ} (h : (p : ℤ) = i * k + ε) : k ∣ p - ε ∧ ((p : ℤ) - ε) / k = i := by
    have h : (p : ℤ) - ε = k * i := by linear_combination h
    exact ⟨⟨i, h⟩, by rw [h, Int.mul_ediv_cancel_left _ (by omega)]⟩
  have hd' {d n : ℤ} (hd : d ∣ n) (hn : 0 < n) (hn' : n ≤ 2 * k + 1) :
      d ∈ Finset.Icc (-(2 * k + 1)) (2 * k + 1) :=
    Finset.mem_Icc.2 (abs_le.1 ((Int.le_of_dvd hn ((abs_dvd _ _).2 hd)).trans hn'))
  rcases h with ⟨i, ε, hp, -, hik, h⟩ | ⟨i, ε, hi, -, hik, h⟩ | ⟨d, ε, -, -, hd, ho, h⟩ |
    ⟨d, ε, -, -, hd, ho, h⟩ | ⟨d, ε, -, -, hd, h⟩ | ⟨d, ε, -, -, hd, h⟩ |
    ⟨d, ε, hp, -, hd, ho, h⟩ | ⟨d, ε, hp, -, hd, ho, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact .inl ⟨ε, (hI h).1, by simp [(hI h).2, hik]⟩
  · exact .inl ⟨ε, (hI h).1, by simp [(hI h).2, hik]⟩
  · exact .inr (.inl ⟨d, hd' hd (by omega) (by omega), ε, by tauto⟩)
  · exact .inr (.inl ⟨d, hd' hd (by omega) (by omega), ε, by tauto⟩)
  · exact .inr (.inl ⟨d, hd' hd (by omega) (by omega), ε, by tauto⟩)
  · exact .inr (.inl ⟨d, hd' hd (by omega) (by omega), ε, by tauto⟩)
  · exact .inr (.inl ⟨d, hd' hd (by omega) (by omega), ε, by tauto⟩)
  · exact .inr (.inl ⟨d, hd' hd (by omega) (by omega), ε, by tauto⟩)
  · exact .inr (.inr (.inl (Int.modEq_zero_iff_dvd.1 h)))
  · exact .inr (.inr (.inr (.inl (Int.modEq_zero_iff_dvd.1 h))))
  · exact .inr (.inr (.inr (.inr h)))
  · exact .inr (.inr (.inr (.inr h)))

/-- Only types XI and XII have negative classes. -/
theorem eq_of_nonpos {p : ℕ} {k : ℤ} (hk : k ≤ 0) (h : IsBergePair p k) :
    11 * (p : ℤ) = 2 * k ^ 2 + k + 1 := by
  cases h <;> omega

/-- The lens space `L(10, 1)` is on no line of the table. -/
theorem not_dvd_ten {k : ℤ} (h : IsBergePair 10 k) : ¬ ((10 : ℕ) : ℤ) ∣ k ^ 2 + 1 := by
  intro h10
  rcases le_or_gt k 0 with hk | hk
  · have h1 := eq_of_nonpos hk h
    have h2 : -8 < k := by push_cast at h1; nlinarith
    interval_cases k <;> omega
  rcases le_or_gt k 21 with hk' | hk'
  · have h1 := fun hk ↦ bounded_lines (k := k) hk h
    revert h1
    interval_cases k <;> first | omega | decide +kernel
  · have h1 : ∀ x : ZMod 10, x ^ 2 + 1 = 0 → x - 1 ≠ 0 ∧ x + 1 ≠ 0 ∧ 2 * x - 1 ≠ 0 ∧
        2 * x + 1 ≠ 0 ∧ x ^ 2 + x + 1 ≠ 0 ∧ x ^ 2 - x - 1 ≠ 0 := by decide
    have h2 := class_of_large (by push_cast; omega) h
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 h10
    push_cast at h2 h10
    have := h1 k h10
    tauto

/-- The lens space `L(33, 2)` is on no line of the table. -/
theorem not_dvd_thirtythree {k : ℤ} (h : IsBergePair 33 k) : ¬ ((33 : ℕ) : ℤ) ∣ k ^ 2 + 2 := by
  intro h33
  rcases le_or_gt k 0 with hk | hk
  · have h1 := eq_of_nonpos hk h
    have h2 : -14 ≤ k := by push_cast at h1; nlinarith
    interval_cases k <;> omega
  rcases le_or_gt k 67 with hk' | hk'
  · have h1 := fun hk ↦ bounded_lines (k := k) hk h
    revert h1
    interval_cases k <;> first | omega | decide +kernel
  · have h1 : ∀ x : ZMod 33, x ^ 2 + 2 = 0 → x - 1 ≠ 0 ∧ x + 1 ≠ 0 ∧ 2 * x - 1 ≠ 0 ∧
        2 * x + 1 ≠ 0 ∧ x ^ 2 + x + 1 ≠ 0 ∧ x ^ 2 - x - 1 ≠ 0 := by decide
    have h2 := class_of_large (by push_cast; omega) h
    simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h2 h33
    push_cast at h2 h33
    have := h1 k h33
    tauto

/-! ### Comparison with the lemmas -/

/-- A class in the table generates the first homology of the lens space. -/
theorem isCoprime {p : ℕ} {k : ℤ} (h : IsBergePair p k) : IsCoprime (p : ℤ) k :=
  h.isCoprime

/-- A pair of the table belongs to a positive integer. -/
theorem pos {p : ℕ} {k : ℤ} (h : IsBergePair p k) : 0 < p :=
  h.pos

/-- In a line of types III to V the divisor may be taken positive. -/
theorem exists_pos_divisor {p k d b n : ℤ} {ε : ℤˣ} (hn : n ≠ 0) (hd : d ∣ n)
    (h : p ≡ ε * (b * d) [ZMOD k ^ 2]) :
    ∃ d' e, 0 < d' ∧ n = d' * e ∧ (k ^ 2 ∣ p - b * d' ∨ k ^ 2 ∣ p + b * d') ∧
      (Odd d → Odd d') ∧ (Odd (n / d) → Odd e) := by
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.1 hd)
  have hnd : n = d * (n / d) := (Int.mul_ediv_cancel' hd).symm
  have h := h.symm.dvd
  rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases lt_or_gt_of_ne hd0 with hd0 | hd0 <;>
    push_cast at h
  · exact ⟨-d, -(n / d), by omega, by linear_combination hnd, .inr (by convert h using 1; ring),
      Odd.neg, Odd.neg⟩
  · exact ⟨d, n / d, hd0, hnd, .inl (by convert h using 1; ring), id, id⟩
  · exact ⟨-d, -(n / d), by omega, by linear_combination hnd, .inl (by convert h using 1; ring),
      Odd.neg, Odd.neg⟩
  · exact ⟨d, n / d, hd0, hnd, .inr (by convert h using 1; ring), id, id⟩

/-- A number that is `±x` modulo `k²` is congruent to the product of `x` with a sign. -/
theorem exists_sign {p k x : ℤ} (h : k ^ 2 ∣ p - x ∨ k ^ 2 ∣ p + x) :
    ∃ ε : ℤˣ, p ≡ ε * x [ZMOD k ^ 2] := by
  rcases h with h | h
  · exact ⟨1, (Int.modEq_iff_dvd.2 (by simpa using h)).symm⟩
  · exact ⟨-1, (Int.modEq_iff_dvd.2 (by simpa using h)).symm⟩

/-- For positive numbers the table is the list `Greene.IsBergeParameter` of the lemmas. -/
theorem isBergePair_iff_isBergeParameter {p : ℕ} {k : ℤ} (hp : 0 < p) (hk : 0 < k) :
    IsBergePair p k ↔ Greene.IsBergeParameter p k := by
  constructor
  · rintro (⟨i, ε, -, -, hik, h⟩ | ⟨i, ε, hi, hk, hik, h⟩ | ⟨d, ε, -, -, hd, ho, h⟩ |
      ⟨d, ε, -, -, hd, ho, h⟩ | ⟨d, ε, -, -, hd, h⟩ | ⟨d, ε, -, -, hd, h⟩ |
      ⟨d, ε, -, -, hd, ho, h⟩ | ⟨d, ε, -, -, hd, ho, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨h, hk⟩ | ⟨h, hk⟩)
    · have h' : (p : ℤ) = i * k + 1 ∨ (p : ℤ) = i * k - 1 := by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [h, sub_eq_add_neg]
      rcases lt_trichotomy i 0 with hi | rfl | hi
      · have : i * k < 0 := mul_neg_of_neg_of_pos hi hk
        omega
      · obtain rfl : k = 1 := by rw [Int.gcd_zero_left] at hik; omega
        exact Greene.IsBergeI.isBergeParameter ⟨2, by decide, by decide, isCoprime_one_right,
          .inr (by omega)⟩
      · exact Greene.IsBergeI.isBergeParameter ⟨i, hi, hk, Int.isCoprime_iff_gcd_eq_one.2 hik, h'⟩
    · exact Greene.IsBergeII.isBergeParameter ⟨i, hi, hk, hik, by
        rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [h, sub_eq_add_neg]⟩
    · obtain ⟨d', e, h1, h2, h3, -, h4⟩ := exists_pos_divisor (by omega) hd h
      exact Greene.IsBergeIII.isBergeParameter ⟨d', e, hk, h1, h4 ho, .inl ⟨h2, h3⟩⟩
    · have hk1 : k - 1 ≠ 0 := fun h0 ↦ by simp [h0] at ho
      obtain ⟨d', e, h1, h2, h3, -, h4⟩ := exists_pos_divisor hk1 hd h
      exact Greene.IsBergeIII.isBergeParameter ⟨d', e, hk, h1, h4 ho, .inr ⟨h2, h3⟩⟩
    · obtain ⟨d', e, h1, h2, h3, -, -⟩ := exists_pos_divisor (by omega) hd h
      exact Greene.IsBergeIV.isBergeParameter ⟨d', e, hk, h1, .inl ⟨h2, h3⟩⟩
    · obtain ⟨d', e, h1, h2, h3, -, -⟩ := exists_pos_divisor (by omega) hd h
      exact Greene.IsBergeIV.isBergeParameter ⟨d', e, hk, h1, .inr ⟨h2, h3⟩⟩
    · obtain ⟨d', e, h1, h2, h3, h4, -⟩ := exists_pos_divisor (by omega) hd h
      exact Greene.IsBergeV.isBergeParameter ⟨d', e, hk, h1, h4 ho, .inl ⟨h2, h3⟩⟩
    · rcases eq_or_ne k 1 with rfl | hk1
      · exact Greene.IsBergeV.isBergeParameter ⟨1, 0, hk, one_pos, odd_one, .inr (by simp)⟩
      · obtain ⟨d', e, h1, h2, h3, h4, -⟩ := exists_pos_divisor (by omega) hd h
        exact Greene.IsBergeV.isBergeParameter ⟨d', e, hk, h1, h4 ho, .inr ⟨h2, h3⟩⟩
    · exact Greene.IsBergeVII.isBergeParameter (Int.modEq_zero_iff_dvd.1 h)
    · exact Greene.IsBergeVIII.isBergeParameter (Int.modEq_zero_iff_dvd.1 h)
    · exact Greene.IsBergeIX.isBergeParameter ⟨h, hk.symm.dvd⟩
    · exact Greene.IsBergeX.isBergeParameter ⟨h, hk.symm.dvd⟩
  · rintro (⟨i, -, -, hik, h | h⟩ | ⟨i, hi, hk, hik, h | h⟩ |
      ⟨d, e, -, hd, he, ⟨hde, h⟩ | ⟨hde, h⟩⟩ | ⟨d, e, -, hd, ⟨hde, h⟩ | ⟨hde, h⟩⟩ |
      ⟨d, e, -, hd, ho, ⟨hde, h⟩ | ⟨hde, h⟩⟩ | h | h | ⟨h, hk⟩ | ⟨h, hk⟩)
    · exact .typeI i 1 hp hk (Int.isCoprime_iff_gcd_eq_one.1 hik) (by simpa using h)
    · exact .typeI i (-1) hp hk (Int.isCoprime_iff_gcd_eq_one.1 hik)
        (by simpa [sub_eq_add_neg] using h)
    · exact .typeII i 1 hi hk hik (by simpa using h)
    · exact .typeII i (-1) hi hk hik (by simpa [sub_eq_add_neg] using h)
    · obtain ⟨ε, h⟩ := exists_sign h
      exact .typeIIIa d ε hp hk ⟨e, hde⟩ (by rwa [hde, Int.mul_ediv_cancel_left _ hd.ne']) h
    · obtain ⟨ε, h⟩ := exists_sign h
      exact .typeIIIb d ε hp hk ⟨e, hde⟩ (by rwa [hde, Int.mul_ediv_cancel_left _ hd.ne']) h
    · obtain ⟨ε, h⟩ := exists_sign h
      exact .typeIVa d ε hp hk ⟨e, hde⟩ h
    · obtain ⟨ε, h⟩ := exists_sign h
      exact .typeIVb d ε hp hk ⟨e, hde⟩ h
    · obtain ⟨ε, h⟩ := exists_sign h
      exact .typeVa d ε hp hk ⟨e, hde⟩ ho h
    · obtain ⟨ε, h⟩ := exists_sign h
      exact .typeVb d ε hp hk ⟨e, hde⟩ ho h
    · exact .typeVII hk (Int.modEq_zero_iff_dvd.2 h)
    · exact .typeVIII hk (Int.modEq_zero_iff_dvd.2 h)
    · exact .typeIX h (Int.modEq_iff_dvd.2 hk).symm
    · exact .typeX h (Int.modEq_iff_dvd.2 hk).symm

end FurtherTheorems.BergeKnots.IsBergePairSanity
