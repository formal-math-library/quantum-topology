import Canon.Lemmas.Bicategory.GradedWords.Braiding
import Mathlib.Data.ZMod.Defs

/-!
# The sign bicharacter of the group of order two

The group of order two has a bicharacter with the value `-1` at the pair of its non-zero
element with itself: the braiding of fermions.

## Main definitions

* `GradedWords.signBichar k`: the bicharacter.
-/

universe v

namespace GradedWords

variable (k : Type v) [Field k]

/-- An element of the group of order two is `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

/-- The bicharacter of the group of order two with the value `-1` at `(1, 1)` and `1` at the
other pairs. -/
def signBichar : Bichar (ZMod 2) k where
  toFun a b := if a = 1 ∧ b = 1 then -1 else 1
  map_add_left := by
    intro g g' h
    rcases zmod_two_eq_zero_or_one g with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one g' with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one h with rfl | rfl <;> simp +decide
  map_add_right := by
    intro g h h'
    rcases zmod_two_eq_zero_or_one g with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one h with rfl | rfl <;>
      rcases zmod_two_eq_zero_or_one h' with rfl | rfl <;> simp +decide
  ne_zero := by
    intro g h
    split_ifs
    · exact neg_ne_zero.2 one_ne_zero
    · exact one_ne_zero

/-- The sign bicharacter has the value `-1` at `(1, 1)`. -/
theorem signBichar_one_one : signBichar k 1 1 = -1 := by
  change (if (1 : ZMod 2) = 1 ∧ (1 : ZMod 2) = 1 then (-1 : k) else 1) = -1
  exact if_pos ⟨rfl, rfl⟩

/-- The sign bicharacter has the value `1` at `(0, 0)`. -/
theorem signBichar_zero_zero : signBichar k 0 0 = 1 := by
  change (if (0 : ZMod 2) = 1 ∧ (0 : ZMod 2) = 1 then (-1 : k) else 1) = 1
  exact if_neg fun h => absurd h.1 (by decide)

end GradedWords
