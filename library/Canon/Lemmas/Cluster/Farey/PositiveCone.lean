/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subsemifields of positive elements and signs read off integers

In the development of an ideal triangulation along the Farey tessellation every quantity of
interest is, up to sign, a subtraction-free expression, and its sign is that of the integer which
the expression takes when all the variables are one.  This file provides the bookkeeping: a
`Cluster.Farey.PositiveCone` of a field is a subset closed under sums, products and inverses
that omits zero, with a rational value on it that respects sums and products, and
`Cluster.Farey.Agree` pairs an element of the field with the integer that is its value.

## Main definitions

* `Cluster.Farey.PositiveCone`: a subset of a field closed under `+`, `*` and inverses, with `1`
  and without `0`.
* `Cluster.Farey.Agree`: an element is zero, positive or negative, with the integer as its value.
-/

namespace Cluster.Farey

/-- A subset of a field closed under sums, products and inverses that contains `1` and omits
`0`: the positive elements of a subsemifield. -/
structure PositiveCone (L : Type*) [Field L] where
  /-- The positive elements. -/
  carrier : Set L
  one_mem : (1 : L) ∈ carrier
  zero_notMem : (0 : L) ∉ carrier
  add_mem : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → a + b ∈ carrier
  mul_mem : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → a * b ∈ carrier
  inv_mem : ∀ {a : L}, a ∈ carrier → a⁻¹ ∈ carrier
  /-- The value of a positive element at the point where all variables are one. -/
  value : L → ℚ
  value_pos : ∀ {a : L}, a ∈ carrier → 0 < value a
  value_add : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → value (a + b) = value a + value b
  value_mul : ∀ {a b : L}, a ∈ carrier → b ∈ carrier → value (a * b) = value a * value b

variable {L : Type*} [Field L]

instance : Membership L (PositiveCone L) :=
  ⟨fun S a => a ∈ S.carrier⟩

namespace PositiveCone

variable (S : PositiveCone L)

/-- Membership in the carrier is membership in the cone. -/
@[simp]
theorem mem_carrier {a : L} : a ∈ S.carrier ↔ a ∈ S :=
  Iff.rfl

/-- A positive element is not zero. -/
theorem ne_zero {a : L} (ha : a ∈ S) : a ≠ 0 :=
  fun h => S.zero_notMem (h ▸ ha)

/-- A quotient of positive elements is positive. -/
theorem div_mem {a b : L} (ha : a ∈ S) (hb : b ∈ S) : a / b ∈ S := by
  rw [div_eq_mul_inv]
  exact S.mul_mem ha (S.inv_mem hb)

/-- The value of one is one. -/
theorem value_one : S.value 1 = 1 := by
  have h := S.value_mul S.one_mem S.one_mem
  rw [mul_one] at h
  have := S.value_pos S.one_mem
  nlinarith

/-- The value of a quotient of elements of value one is one. -/
theorem value_div_eq_one {a b : L} (ha : a ∈ S) (hb : b ∈ S) (h : S.value a = 1)
    (h' : S.value b = 1) : S.value (a / b) = 1 := by
  have := S.value_mul (S.div_mem ha hb) hb
  rwa [div_mul_cancel₀ _ (S.ne_zero hb), h, h', mul_one, eq_comm] at this

end PositiveCone

/-- The element `z` is, up to sign, zero or in the positive cone, and the integer `n` is its
value: both are zero, or `n` is positive and `z` is positive of value `n`, or `n` is negative
and `-z` is positive of value `-n`. -/
def Agree (S : PositiveCone L) (z : L) (n : ℤ) : Prop :=
  n = 0 ∧ z = 0 ∨ 0 < n ∧ z ∈ S ∧ S.value z = n ∨ n < 0 ∧ -z ∈ S ∧ S.value (-z) = -n

namespace Agree

variable {S : PositiveCone L} {z z' : L} {n n' : ℤ}

/-- Zero agrees with zero. -/
theorem zero : Agree S 0 0 :=
  Or.inl ⟨rfl, rfl⟩

/-- A positive element of value one agrees with one. -/
theorem of_mem (hz : z ∈ S) (hv : S.value z = 1) : Agree S z 1 :=
  Or.inr <| Or.inl ⟨one_pos, hz, by simpa using hv⟩

/-- An element that agrees with zero is zero. -/
theorem eq_zero (h : Agree S z 0) : z = 0 := by
  rcases h with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact absurd h (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

/-- An element that agrees with a positive integer is positive, with that value. -/
theorem mem (h : Agree S z n) (hn : 0 < n) : z ∈ S ∧ S.value z = n := by
  rcases h with ⟨h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
  · omega
  · exact h
  · omega

/-- An element that agrees with an integer other than zero is not zero. -/
theorem ne_zero (h : Agree S z n) (hn : n ≠ 0) : z ≠ 0 := by
  rcases h with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
  · exact absurd h hn
  · exact S.ne_zero h
  · exact fun hz => S.ne_zero h (by simp [hz])

/-- Agreement is preserved by negation. -/
theorem neg (h : Agree S z n) : Agree S (-z) (-n) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h, hz, hv⟩ | ⟨h, hz, hv⟩
  · simpa using Agree.zero
  · exact Or.inr <| Or.inr ⟨by omega, by simpa using hz, by simpa using hv⟩
  · exact Or.inr <| Or.inl ⟨by omega, hz, by simpa using hv⟩

/-- Agreement is preserved by products. -/
theorem mul (h : Agree S z n) (h' : Agree S z' n') : Agree S (z * z') (n * n') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h, hz, hv⟩ | ⟨h, hz, hv⟩
  · simpa using Agree.zero
  · rcases h' with ⟨rfl, rfl⟩ | ⟨h', hz', hv'⟩ | ⟨h', hz', hv'⟩
    · simpa using Agree.zero
    · exact Or.inr <| Or.inl ⟨mul_pos h h', S.mul_mem hz hz', by
        rw [S.value_mul hz hz', hv, hv']; push_cast; ring⟩
    · refine Or.inr <| Or.inr ⟨mul_neg_of_pos_of_neg h h', ?_, ?_⟩
      · rw [← mul_neg]
        exact S.mul_mem hz hz'
      · rw [← mul_neg, S.value_mul hz hz', hv, hv']; push_cast; ring
  · rcases h' with ⟨rfl, rfl⟩ | ⟨h', hz', hv'⟩ | ⟨h', hz', hv'⟩
    · simpa using Agree.zero
    · refine Or.inr <| Or.inr ⟨mul_neg_of_neg_of_pos h h', ?_, ?_⟩
      · rw [← neg_mul]
        exact S.mul_mem hz hz'
      · rw [← neg_mul, S.value_mul hz hz', hv, hv']; push_cast; ring
    · refine Or.inr <| Or.inl ⟨mul_pos_of_neg_of_neg h h', ?_, ?_⟩
      · rw [← neg_mul_neg]
        exact S.mul_mem hz hz'
      · rw [← neg_mul_neg, S.value_mul hz hz', hv, hv']; push_cast; ring

/-- Multiplication by a positive element of value one keeps agreement. -/
theorem mul_mem_left (h : Agree S z n) {c : L} (hc : c ∈ S) (hv : S.value c = 1) :
    Agree S (c * z) n := by
  simpa using (Agree.of_mem hc hv).mul h

/-- Agreement is preserved by sums of terms that are not of opposite signs. -/
theorem add (h : Agree S z n) (h' : Agree S z' n') (hs : 0 ≤ n * n') :
    Agree S (z + z') (n + n') := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h, hz, hv⟩ | ⟨h, hz, hv⟩
  · simpa using h'
  · rcases h' with ⟨rfl, rfl⟩ | ⟨h', hz', hv'⟩ | ⟨h', hz', hv'⟩
    · exact Or.inr <| Or.inl ⟨by omega, by simpa using hz, by simpa using hv⟩
    · exact Or.inr <| Or.inl ⟨by omega, S.add_mem hz hz', by
        rw [S.value_add hz hz', hv, hv']; push_cast; ring⟩
    · exact absurd (mul_neg_of_pos_of_neg h h') (not_lt.2 hs)
  · rcases h' with ⟨rfl, rfl⟩ | ⟨h', hz', hv'⟩ | ⟨h', hz', hv'⟩
    · exact Or.inr <| Or.inr ⟨by omega, by simpa using hz, by simpa using hv⟩
    · exact absurd (mul_neg_of_neg_of_pos h h') (not_lt.2 hs)
    · refine Or.inr <| Or.inr ⟨by omega, ?_, ?_⟩
      · rw [neg_add]
        exact S.add_mem hz hz'
      · rw [neg_add, S.value_add hz hz', hv, hv']; push_cast; ring

/-- Agreement passes to a quotient by an element that agrees with a nonzero integer, the integer
of the quotient being any one with the right product. -/
theorem of_mul_eq {w : L} {m k : ℤ} (h : Agree S z n) (h' : Agree S w m) (hm : m ≠ 0)
    (hw : z' * w = z) (hk : k * m = n) : Agree S z' k := by
  have hw0 : w ≠ 0 := h'.ne_zero hm
  rcases eq_or_ne k 0 with rfl | hk0
  · have hn : n = 0 := by simpa using hk.symm
    subst hn
    exact Or.inl ⟨rfl, (mul_eq_zero.1 (hw.trans h.eq_zero)).resolve_right hw0⟩
  have key : ∀ {a b : L} {i j : ℤ}, 0 < i → b ∈ S ∧ S.value b = j →
      a * b ∈ S ∧ S.value (a * b) = (i * j : ℤ) → a ∈ S ∧ S.value a = i := fun {a b i j} _ hb hab => by
    have ha : a ∈ S := by
      simpa [mul_assoc, mul_inv_cancel₀ (S.ne_zero hb.1)] using
        S.mul_mem hab.1 (S.inv_mem hb.1)
    refine ⟨ha, ?_⟩
    have e := hab.2
    rw [S.value_mul ha hb.1, hb.2, Int.cast_mul] at e
    exact mul_right_cancel₀ (hb.2 ▸ (S.value_pos hb.1).ne') e
  rcases lt_or_gt_of_ne hm with hm' | hm' <;> rcases lt_or_gt_of_ne hk0 with hk' | hk'
  · have := key (a := -z') (b := -w) (i := -k) (j := -m) (by omega)
      (by simpa using h'.neg.mem (by omega)) (by
        rw [neg_mul_neg, hw]
        simpa [hk] using h.mem (by rw [← hk]; exact mul_pos_of_neg_of_neg hk' hm'))
    exact Or.inr <| Or.inr ⟨hk', this.1, by simpa using this.2⟩
  · have := key (a := z') (b := -w) (i := k) (j := -m) hk'
      (by simpa using h'.neg.mem (by omega)) (by
        rw [mul_neg, hw]
        simpa [hk] using h.neg.mem (by rw [← hk]; nlinarith))
    exact Or.inr <| Or.inl ⟨hk', this⟩
  · have := key (a := -z') (b := w) (i := -k) (j := m) (by omega) (h'.mem hm') (by
        rw [neg_mul, hw]
        simpa [hk] using h.neg.mem (by rw [← hk]; nlinarith))
    exact Or.inr <| Or.inr ⟨hk', this.1, by simpa using this.2⟩
  · have := key (a := z') (b := w) (i := k) (j := m) hk' (h'.mem hm') (by
        rw [hw]
        simpa [hk] using h.mem (by rw [← hk]; exact mul_pos hk' hm'))
    exact Or.inr <| Or.inl ⟨hk', this⟩

/-- The sign of the integer times the element is positive, with the absolute value of the integer
as value, unless the integer is zero. -/
theorem sign_mul_mem (h : Agree S z n) (hn : n ≠ 0) :
    (Int.sign n : L) * z ∈ S ∧ S.value ((Int.sign n : L) * z) = (n.natAbs : ℚ) := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · rw [Int.sign_eq_neg_one_of_neg hn, show (n.natAbs : ℚ) = ((-n : ℤ) : ℚ) by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_neg hn]]
    simpa using h.neg.mem (by omega)
  · rw [Int.sign_eq_one_of_pos hn, show (n.natAbs : ℚ) = (n : ℚ) by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hn]]
    simpa using h.mem hn

end Agree

end Cluster.Farey
