import Canon.Lemmas.Bicategory.GradedWords.Braiding
import Mathlib.Data.ZMod.Basic

/-!
# The bicharacters of a finite cyclic group

An element `ζ` of a field with `ζ ^ n = 1` gives a bicharacter of the cyclic group of order
`n` with the value `ζ ^ (a * b)` at `(a, b)`.  For a `ζ` of order greater than two its value
at `(1, 1)` differs from its inverse: the braiding is not symmetric.

## Main definitions

* `GradedWords.rootBichar n ζ hζ`: the bicharacter.
-/

universe v

namespace GradedWords

variable {k : Type v} [Field k]

/-- The bicharacter of the cyclic group of order `n` with the value `ζ ^ (a * b)` at `(a, b)`,
for an element `ζ` of the field with `ζ ^ n = 1`. -/
def rootBichar (n : ℕ) [NeZero n] (ζ : k) (hζ : ζ ^ n = 1) : Bichar (ZMod n) k where
  toFun a b := ζ ^ (a.val * b.val)
  map_add_left a a' b := by
    rw [← pow_add, ← add_mul, ZMod.val_add, pow_eq_pow_mod _ hζ, Nat.mod_mul_mod,
      ← pow_eq_pow_mod _ hζ]
  map_add_right a b b' := by
    rw [← pow_add, ← mul_add, ZMod.val_add, pow_eq_pow_mod _ hζ, Nat.mul_mod_mod,
      ← pow_eq_pow_mod _ hζ]
  ne_zero a b := pow_ne_zero _ fun h0 => by
    rw [h0, zero_pow (NeZero.ne n)] at hζ
    exact zero_ne_one hζ

/-- The values of the bicharacter of `ζ`. -/
theorem rootBichar_apply (n : ℕ) [NeZero n] (ζ : k) (hζ : ζ ^ n = 1) (a b : ZMod n) :
    rootBichar n ζ hζ a b = ζ ^ (a.val * b.val) :=
  rfl

/-- The bicharacter of `ζ` has the value `ζ` at `(1, 1)`. -/
theorem rootBichar_one_one (n : ℕ) [NeZero n] (ζ : k) (hζ : ζ ^ n = 1) :
    rootBichar n ζ hζ 1 1 = ζ := by
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have : Fact (1 < n) := ⟨h1⟩
    rw [rootBichar_apply, ZMod.val_one, mul_one, pow_one]
  · have hn : n = 1 := le_antisymm h1 (Nat.one_le_iff_ne_zero.2 (NeZero.ne n))
    subst hn
    rw [rootBichar_apply, Subsingleton.elim (1 : ZMod 1) 0, ZMod.val_zero, mul_zero, pow_zero]
    rw [pow_one] at hζ
    exact hζ.symm

end GradedWords
