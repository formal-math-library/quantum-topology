import Canon.Lemmas.Bicategory.GradedWords.PowBichar
import Canon.Lemmas.DouglasReutter.WordsRibbon
import Mathlib.Analysis.Complex.Basic

/-!
# A linear structure twisted by complex conjugation

A category that is linear over the complex numbers is linear in a second way: a scalar acts as
its complex conjugate acted before.  For the bicharacter of the integers with the values
`I ^ (m * n)` the twist of the line of `1` is `I` in the given structure and `-I` in the twisted
one, and no value on the diagonal is `-I`.

## Main definitions and results

* `DouglasReutter.conjLinear C`: the twisted linear structure.
* `DouglasReutter.powBichar_I_ne_neg_I`: the values on the diagonal avoid `-I`.
-/

namespace DouglasReutter

open CategoryTheory GradedWords Complex ComplexConjugate

universe v u

/-- The linear structure over the complex numbers in which `r` acts as `conj r`. -/
@[instance_reducible]
noncomputable def conjLinear (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] :
    Linear ℂ C where
  homModule X Y := Module.compHom (X ⟶ Y) (starRingEnd ℂ)
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (conj r) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (conj r) g

/-- No value on the diagonal of the bicharacter with the values `I ^ (m * n)` is `-I`. -/
theorem powBichar_I_ne_neg_I (g : ℤ) : powBichar I I_ne_zero g g ≠ -I := by
  rw [powBichar_apply]
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd g
  · rw [show (m + m) * (m + m) = 4 * (m * m) by ring, zpow_mul, zpow_ofNat, I_pow_four, one_zpow]
    intro h
    simpa using congrArg Complex.re h
  · rw [show (2 * m + 1) * (2 * m + 1) = 4 * (m * m + m) + 1 by ring, zpow_add₀ I_ne_zero,
      zpow_mul, zpow_ofNat, I_pow_four, one_zpow, one_mul, zpow_one]
    intro h
    have h' := congrArg Complex.im h
    norm_num at h'

end DouglasReutter
