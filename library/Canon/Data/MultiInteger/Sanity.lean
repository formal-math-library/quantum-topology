import Canon.Data.MultiInteger
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Pi.Interval
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for multi-integers

A multi-integer with `n` components is a list of `n` integers, which may be negative: there is
one multi-integer with no components and there are infinitely many with `n + 1` components.
The expression `1 ⩽ i ⩽ m` says that every component lies between `1` and `m`: the triple
`(1, 2, 3)` satisfies `1 ⩽ i ⩽ 3` and not `1 ⩽ i ⩽ 2`, the pair `(0, 1)` does not satisfy
`1 ⩽ i`.  Exactly `m ^ n` multi-integers with `n` components satisfy `1 ⩽ i ⩽ m`, and a sum
over `1 ⩽ i ⩽ m` of a product over the components is the product of the sums over `1, …, m`.
-/

namespace MultiInteger

/-! ### The lists of `n` integers -/

/-- The components of a multi-integer may be negative: every multi-integer has an opposite for
the componentwise addition. -/
theorem exists_add_eq_zero {n : ℕ} (i : MultiInteger n) : ∃ j : MultiInteger n, i + j = 0 :=
  ⟨-i, add_neg_cancel i⟩

/-- There is exactly one multi-integer with no components: the empty list. -/
theorem card_zero : Nat.card (MultiInteger 0) = 1 :=
  Nat.card_unique

/-- There are infinitely many multi-integers with `n + 1` components. -/
theorem infinite_succ (n : ℕ) : Infinite (MultiInteger (n + 1)) :=
  Infinite.of_injective (fun a : ℤ => (fun _ => a : MultiInteger (n + 1)))
    fun _ _ h => congrFun h 0

/-- A multi-integer with two components is the pair of its components: the multi-integers
with two components correspond to the pairs of integers. -/
def equivProd : MultiInteger 2 ≃ ℤ × ℤ where
  toFun i := (i 0, i 1)
  invFun p := ![p.1, p.2]
  left_inv i := by
    funext k
    fin_cases k <;> rfl
  right_inv _ := rfl

/-- The components of the triple `(4, -7, 0)`, in this order. -/
theorem components_example :
    (![4, -7, 0] : MultiInteger 3) 0 = 4 ∧ (![4, -7, 0] : MultiInteger 3) 1 = -7 ∧
      (![4, -7, 0] : MultiInteger 3) 2 = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- The order of the components matters: `(1, 2)` and `(2, 1)` are different. -/
theorem one_two_ne_two_one : (![1, 2] : MultiInteger 2) ≠ ![2, 1] := fun h => by
  have := congrFun h 0
  simp at this

/-! ### The expression `1 ⩽ i ⩽ m` -/

/-- The expression `1 ⩽ i ⩽ m` says that every component satisfies `1 ⩽ iₖ ⩽ m`. -/
theorem one_le_and_le_iff {n : ℕ} (i : MultiInteger n) (m : ℤ) :
    1 ≤ i ∧ i ≤ (m : MultiInteger n) ↔ ∀ k, 1 ≤ i k ∧ i k ≤ m :=
  ⟨fun h k => ⟨h.1 k, h.2 k⟩, fun h => ⟨fun k => (h k).1, fun k => (h k).2⟩⟩

/-- The triple `(1, 2, 3)` satisfies `1 ⩽ i ⩽ 3`. -/
theorem one_le_and_le_three :
    1 ≤ (![1, 2, 3] : MultiInteger 3) ∧ (![1, 2, 3] : MultiInteger 3) ≤ 3 := by
  constructor <;> intro k <;> fin_cases k <;> simp

/-- The triple `(1, 2, 3)` does not satisfy `1 ⩽ i ⩽ 2`: its last component is `3`. -/
theorem not_le_two : ¬ (![1, 2, 3] : MultiInteger 3) ≤ 2 := by
  intro h
  have := h 2
  simp at this

/-- The pair `(0, 1)` satisfies `1 ⩽ i ⩽ m` for no `m`: its first component is `0`. -/
theorem not_one_le_zero_one : ¬ 1 ≤ (![0, 1] : MultiInteger 2) := by
  intro h
  have := h 0
  simp at this

/-- The pair `(3, 1)` satisfies `1 ⩽ i ⩽ m` exactly when `3 ⩽ m`. -/
theorem three_one_le_iff (m : ℤ) :
    1 ≤ (![3, 1] : MultiInteger 2) ∧ (![3, 1] : MultiInteger 2) ≤ (m : MultiInteger 2) ↔
      3 ≤ m := by
  rw [one_le_and_le_iff]
  constructor
  · intro h
    simpa using (h 0).2
  · intro h k
    fin_cases k <;> simp <;> omega

/-- The only multi-integer with `1 ⩽ i ⩽ 1` is `(1, …, 1)`. -/
theorem one_le_and_le_one_iff {n : ℕ} (i : MultiInteger n) : 1 ≤ i ∧ i ≤ 1 ↔ i = 1 :=
  ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- With at least one component, no multi-integer satisfies `1 ⩽ i ⩽ m` when `m ⩽ 0`. -/
theorem not_one_le_and_le_of_nonpos {n : ℕ} (i : MultiInteger (n + 1)) {m : ℤ} (hm : m ≤ 0) :
    ¬ (1 ≤ i ∧ i ≤ (m : MultiInteger (n + 1))) := by
  rw [one_le_and_le_iff]
  intro h
  have := h 0
  omega

/-- The empty list, the only multi-integer with no components, satisfies `1 ⩽ i ⩽ m` for
every `m`. -/
theorem one_le_and_le_of_zero (i : MultiInteger 0) (m : ℤ) :
    1 ≤ i ∧ i ≤ (m : MultiInteger 0) :=
  ⟨fun k => k.elim0, fun k => k.elim0⟩

/-! ### Ranging over `1 ⩽ i ⩽ m` -/

/-- The multi-integers over which `1 ⩽ i ⩽ m` ranges are those whose components all lie
between `1` and `m` inclusive. -/
theorem mem_Icc_iff {n : ℕ} (i : MultiInteger n) (m : ℤ) :
    i ∈ Finset.Icc (1 : MultiInteger n) (m : MultiInteger n) ↔ ∀ k, 1 ≤ i k ∧ i k ≤ m := by
  rw [Finset.mem_Icc, one_le_and_le_iff]

/-- Exactly `m ^ n` multi-integers with `n` components satisfy `1 ⩽ i ⩽ m`. -/
theorem card_Icc (n m : ℕ) :
    (Finset.Icc (1 : MultiInteger n) ((m : ℤ) : MultiInteger n)).card = m ^ n := by
  rw [Pi.card_Icc]
  simp

/-- Nine pairs of integers satisfy `1 ⩽ i ⩽ 3`. -/
theorem card_Icc_two_three :
    (Finset.Icc (1 : MultiInteger 2) ((3 : ℤ) : MultiInteger 2)).card = 9 := by
  have h := card_Icc 2 3
  norm_num at h
  exact h

/-- A sum over `1 ⩽ i ⩽ m` of a product over the components is the product of the sums over
`1, …, m`. -/
theorem sum_prod_eq {n : ℕ} (m : ℤ) (f : Fin n → ℤ → ℚ) :
    ∑ i ∈ Finset.Icc (1 : MultiInteger n) (m : MultiInteger n), ∏ k, f k (i k)
      = ∏ k, ∑ j ∈ Finset.Icc (1 : ℤ) m, f k j :=
  (Finset.prod_univ_sum (fun _ : Fin n => Finset.Icc (1 : ℤ) m) f).symm

/-- The sum of `i₁ i₂` over the pairs with `1 ⩽ i ⩽ 3` is `(1 + 2 + 3) ^ 2 = 36`. -/
theorem sum_mul_two_three :
    ∑ i ∈ Finset.Icc (1 : MultiInteger 2) ((3 : ℤ) : MultiInteger 2), ((i 0 : ℚ) * i 1) = 36 := by
  have h := sum_prod_eq (n := 2) 3 (fun _ j => (j : ℚ))
  simp only [Fin.prod_univ_two] at h
  rw [h]
  have : Finset.Icc (1 : ℤ) 3 = {1, 2, 3} := by decide
  rw [this]
  norm_num

end MultiInteger
