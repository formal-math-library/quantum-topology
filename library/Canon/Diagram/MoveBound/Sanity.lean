/-
Tests for the iterated exponential.
-/
import Canon.Diagram.MoveBound
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring

/-!
# Tests for `Diagram.iteratedExp`

* Values: `exp⁽⁰⁾(x) = x`, `exp⁽¹⁾(x) = 2 ^ x`, the towers `2 ^ 2 ^ 2 = 16`, `2 ^ 2 ^ 3 = 256`,
  `2 ^ 2 ^ 2 ^ 1 = 16`, `2 ^ 2 ^ 2 ^ 2 ^ 2 ^ 0 = 65536`, and `exp⁽¹⁾(0) = 1`.
* Link with Mathlib: it is the iterate of `x ↦ 2 ^ x`.
* Properties: the recursion can be unrolled at either end, the heights add, the function is
  strictly increasing in the top value, increasing in the height, and exceeds its top value.
-/

namespace Diagram

theorem iteratedExp_zero (x : ℕ) : iteratedExp 0 x = x := rfl

theorem iteratedExp_succ (k x : ℕ) : iteratedExp (k + 1) x = 2 ^ iteratedExp k x :=
  Function.iterate_succ_apply' _ k x

theorem iteratedExp_one (x : ℕ) : iteratedExp 1 x = 2 ^ x := rfl

theorem iteratedExp_one_zero : iteratedExp 1 0 = 1 := by decide

theorem iteratedExp_one_three : iteratedExp 1 3 = 8 := by decide

theorem iteratedExp_two_two : iteratedExp 2 2 = 16 := by decide

theorem iteratedExp_two_three : iteratedExp 2 3 = 256 := by decide

theorem iteratedExp_three_one : iteratedExp 3 1 = 16 := by decide

theorem iteratedExp_five_zero : iteratedExp 5 0 = 65536 := by decide

/-- The height `c ^ 0` is one, whatever `c` is: one exponential of zero. -/
theorem iteratedExp_pow_zero_zero (c : ℕ) : iteratedExp (c ^ 0) 0 = 1 := by
  rw [pow_zero]
  rfl

/-- The iterated exponential is the iterate of the map `x ↦ 2 ^ x`. -/
theorem iteratedExp_eq_iterate (k x : ℕ) : iteratedExp k x = (fun y : ℕ => 2 ^ y)^[k] x := rfl

/-- The heights add. -/
theorem iteratedExp_add (k l x : ℕ) :
    iteratedExp (k + l) x = iteratedExp k (iteratedExp l x) := by
  rw [iteratedExp_eq_iterate, iteratedExp_eq_iterate, iteratedExp_eq_iterate,
    Function.iterate_add_apply]

/-- The recursion unrolled at the top of the tower. -/
theorem iteratedExp_succ_top (k x : ℕ) : iteratedExp (k + 1) x = iteratedExp k (2 ^ x) := by
  rw [iteratedExp_add k 1 x]
  rfl

/-- The iterated exponential is strictly increasing in its top value. -/
theorem iteratedExp_strictMono (k : ℕ) : StrictMono (iteratedExp k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    intro a b h
    rw [iteratedExp_succ, iteratedExp_succ]
    exact Nat.pow_lt_pow_right (by norm_num) (ih h)

theorem le_iteratedExp (k x : ℕ) : x ≤ iteratedExp k x := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [iteratedExp_succ]
    exact ih.trans (Nat.lt_two_pow_self).le

/-- A tower of positive height exceeds its top value. -/
theorem lt_iteratedExp {k : ℕ} (hk : 0 < k) (x : ℕ) : x < iteratedExp k x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_eq_add_one, iteratedExp_succ]
  exact (le_iteratedExp k x).trans_lt Nat.lt_two_pow_self

/-- The iterated exponential is increasing in the height. -/
theorem iteratedExp_mono_left (x : ℕ) : Monotone fun k => iteratedExp k x :=
  monotone_nat_of_le_succ fun k => by
    show iteratedExp k x ≤ iteratedExp (k + 1) x
    rw [iteratedExp_succ]
    exact Nat.lt_two_pow_self.le

/-- A tower of height one on the top value `0` is smaller than two. -/
theorem iteratedExp_one_zero_lt_two : iteratedExp 1 0 < 2 := by decide

/-- The iterated exponential is not the iterated doubling: the two differ already at height one. -/
theorem iteratedExp_one_three_ne : iteratedExp 1 3 ≠ 2 * 3 := by decide

end Diagram
