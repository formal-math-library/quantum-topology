/-
A recursion of ballot type that produces the Catalan numbers, and the number of Jones normal
forms.
-/
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A ballot recursion for the Catalan numbers

Let `F m t` be the number of ways to choose pairs `(j₁, k₁), …, (j_p, k_p)` of natural numbers
with `j₁ < ⋯ < j_p < m`, `k₁ < ⋯ < k_p < t` and `k_i ≤ j_i`; sorting by whether `j_p = m - 1`
gives `F (m + 1) t = F m t + ∑ k < min t (m + 1), F m k`.  Any function with this recursion and
`F 0 t = 1` is a table of ballot numbers, an entry of Catalan's triangle, and `F m m` is the
Catalan number `catalan (m + 1)` (`Nat.eq_catalan_succ_of_ballot_rec`).  These pairs index the
Jones normal forms of the words in the generators of a Temperley–Lieb algebra, whose number is
`TemperleyLiebB.nfCount` (`TemperleyLiebB.nfCount_self`).
-/

namespace Nat

variable {F : ℕ → ℕ → ℕ}

/-- A function with the ballot recursion takes the same values for all bounds `t ≥ m`. -/
theorem ballot_rec_of_le (h0 : ∀ t, F 0 t = 1)
    (hs : ∀ m t, F (m + 1) t = F m t + ∑ k ∈ Finset.range (min t (m + 1)), F m k) :
    ∀ {m t : ℕ}, m ≤ t → F m t = F m m
  | 0, t, _ => by rw [h0, h0]
  | m + 1, t, h => by
    rw [hs, hs, min_eq_right h, min_self, ballot_rec_of_le h0 hs (m := m) (t := t) (by omega),
      ballot_rec_of_le h0 hs (m := m) (t := m + 1) (by omega)]

/-- The closed form of a function with the ballot recursion, in the range `t ≤ m + 1`. -/
theorem ballot_rec_eq (h0 : ∀ t, F 0 t = 1)
    (hs : ∀ m t, F (m + 1) t = F m t + ∑ k ∈ Finset.range (min t (m + 1)), F m k) :
    ∀ (m t : ℕ), t ≤ m + 1 →
      (F m t : ℚ) = (m + 2 - t) / (m + 2) * ((m + 1 + t).choose t : ℚ)
  | 0, t, h => by
    obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
    · norm_num [h0]
    · norm_num [h0]
  | m + 1, 0, _ => by
    have e : F (m + 1) 0 = F m 0 := by rw [hs, Nat.zero_min, Finset.range_zero,
      Finset.sum_empty, add_zero]
    rw [e, ballot_rec_eq h0 hs m 0 (by omega)]
    have h2 : ((m : ℚ) + 2) ≠ 0 := by positivity
    have h3 : (((m + 1 : ℕ) : ℚ) + 2) ≠ 0 := by positivity
    simp only [Nat.choose_zero_right, Nat.cast_one, Nat.cast_zero, sub_zero, add_zero, mul_one]
    rw [div_self h2, div_self h3]
  | m + 1, t + 1, h => by
    rcases Nat.lt_or_ge m t with hlt | hle
    · obtain rfl : t = m + 1 := by omega
      rw [ballot_rec_of_le h0 hs (m := m + 1) (t := m + 1 + 1) (by omega),
        ballot_rec_eq h0 hs (m + 1) (m + 1) (by omega)]
      have hc : (m + 1 + 1 + (m + 1 + 1)).choose (m + 1 + 1) =
          2 * (m + 1 + 1 + (m + 1)).choose (m + 1) := by
        have e1 : m + 1 + 1 + (m + 1 + 1) = (2 * (m + 1) + 1) + 1 := by ring
        have e2 : m + 1 + 1 + (m + 1) = 2 * (m + 1) + 1 := by ring
        rw [e1, e2, Nat.choose_succ_succ, Nat.choose_symm_half]
        ring
      have h3 : (((m + 1 : ℕ) : ℚ) + 2) ≠ 0 := by positivity
      rw [hc]
      push_cast
      field_simp
      ring
    · have e : F (m + 1) (t + 1) = F (m + 1) t + F m (t + 1) := by
        rw [hs, hs, min_eq_left (by omega : t + 1 ≤ m + 1), min_eq_left (by omega : t ≤ m + 1),
          Finset.sum_range_succ]
        ring
      rw [e]
      push_cast
      rw [ballot_rec_eq h0 hs (m + 1) t (by omega), ballot_rec_eq h0 hs m (t + 1) (by omega)]
      have hP : (m + 1 + 1 + (t + 1)).choose (t + 1) =
          (m + 1 + 1 + t).choose t + (m + 1 + 1 + t).choose (t + 1) := by
        rw [← add_assoc, Nat.choose_succ_succ]
      have hR : (m + 1 + 1 + t).choose (t + 1) * (t + 1) =
          (m + 1 + 1 + t).choose t * (m + 2) := by
        rw [Nat.choose_succ_right_eq]
        congr 1
        omega
      have hR' : ((m + 1 + 1 + t).choose (t + 1) : ℚ) * (t + 1) =
          ((m + 1 + 1 + t).choose t : ℚ) * (m + 2) := by exact_mod_cast hR
      have e3 : m + 1 + (t + 1) = m + 1 + 1 + t := by ring
      rw [hP, e3]
      push_cast
      have h2 : ((m : ℚ) + 2) ≠ 0 := by positivity
      have h3 : ((m : ℚ) + 1 + 2) ≠ 0 := by positivity
      field_simp
      linear_combination (-1 : ℚ) * hR'

/-- **The ballot recursion gives the Catalan numbers.**  If `F 0 t = 1` and
`F (m + 1) t = F m t + ∑ k < min t (m + 1), F m k` for all `m` and `t`, then
`F m m = catalan (m + 1)`. -/
theorem eq_catalan_succ_of_ballot_rec (h0 : ∀ t, F 0 t = 1)
    (hs : ∀ m t, F (m + 1) t = F m t + ∑ k ∈ Finset.range (min t (m + 1)), F m k) (m : ℕ) :
    F m m = catalan (m + 1) := by
  have h := ballot_rec_eq h0 hs m m (by omega)
  have hc : ((m : ℚ) + 2) * catalan (m + 1) = 2 * ((m + 1 + m).choose m : ℚ) := by
    have h1 := succ_mul_catalan_eq_centralBinom (m + 1)
    have e1 : 2 * (m + 1) = (2 * m + 1) + 1 := rfl
    have e2 : m + 1 + m = 2 * m + 1 := by ring
    rw [Nat.centralBinom, e1, Nat.choose_succ_succ, Nat.choose_symm_half] at h1
    rw [e2]
    have h1' : (((m + 1 + 1 : ℕ) : ℚ)) * catalan (m + 1) =
        ((2 * m + 1).choose m : ℚ) + ((2 * m + 1).choose m : ℚ) := by exact_mod_cast h1
    push_cast at h1'
    linarith
  have h2 : ((m : ℚ) + 2) ≠ 0 := by positivity
  have key : (F m m : ℚ) = catalan (m + 1) := by
    rw [h]
    field_simp
    linarith
  exact_mod_cast key

end Nat

namespace TemperleyLiebB

/-- The number of Jones normal forms in the generators with index smaller than `m` whose
descending blocks end at indices smaller than `c`: such a word either avoids the index `m - 1`,
or ends with a block `m - 1, m - 2, …, k` that follows a normal form in the smaller indices
whose blocks end below `k`. -/
def nfCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, c => nfCount m c + ∑ k ∈ Finset.range (min c (m + 1)), nfCount m k

/-- **The number of Jones normal forms.**  In the generators with index smaller than `N`, that
is on `N + 1` strands, there are `catalan (N + 1)` normal forms. -/
theorem nfCount_self (N : ℕ) : nfCount N N = catalan (N + 1) :=
  Nat.eq_catalan_succ_of_ballot_rec (fun _ => rfl) (fun _ _ => rfl) N

end TemperleyLiebB
