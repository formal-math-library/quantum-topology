import Canon.Lemmas.Bicategory.GradedWords.Braiding
import Mathlib.Algebra.GroupWithZero.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Ring.Rat

/-!
# The bicharacters of the group of integers

A non-zero element `q` of a field gives a bicharacter of the additive group of integers with
the value `q ^ (m * n)` at `(m, n)`.  For `q = 2` its value at `(g, g)` is never the inverse
of its value at `(1, 1)`: the twist of the braiding differs from its inverse.

## Main definitions

* `GradedWords.powBichar q hq`: the bicharacter.
-/

universe v

namespace GradedWords

variable {k : Type v} [Field k]

/-- The bicharacter of the group of integers with the value `q ^ (m * n)` at `(m, n)`. -/
def powBichar (q : k) (hq : q ≠ 0) : Bichar ℤ k where
  toFun m n := q ^ (m * n)
  map_add_left m m' n := by
    rw [add_mul, zpow_add₀ hq]
  map_add_right m n n' := by
    rw [mul_add, zpow_add₀ hq]
  ne_zero m n := zpow_ne_zero _ hq

/-- The values of the bicharacter of `q`. -/
theorem powBichar_apply (q : k) (hq : q ≠ 0) (m n : ℤ) : powBichar q hq m n = q ^ (m * n) :=
  rfl

/-- The bicharacter of `2` has the value `2` at `(1, 1)`. -/
theorem powBichar_two_one_one : powBichar (2 : ℚ) two_ne_zero 1 1 = 2 := by
  rw [powBichar_apply, mul_one, zpow_one]

/-- The inverse of a value of the bicharacter of `2` on the diagonal is not `2`. -/
theorem powBichar_two_inv_ne (g : ℤ) : (powBichar (2 : ℚ) two_ne_zero g g)⁻¹ ≠ 2 := by
  rw [powBichar_apply, ← zpow_neg]
  intro h
  have h1 : (2 : ℚ) ^ (-(g * g)) = 2 ^ (1 : ℤ) := by rw [h, zpow_one]
  have h2 : -(g * g) = 1 := zpow_right_injective₀ (by norm_num) (by norm_num) h1
  have h3 := mul_self_nonneg g
  omega

end GradedWords
