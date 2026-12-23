import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The Tate twist of the integers

The subgroup `ℤ(1) = 2π√-1 ℤ` of the complex numbers, the kernel of the exponential `ℂ → ℂˣ`.

## Main definitions

* `Complex.tateTwist`: the subgroup `ℤ(1)` of `ℂ`.
-/

noncomputable section

def Complex.tateTwist : AddSubgroup ℂ :=
  AddSubgroup.zmultiples (2 * Real.pi * Complex.I)
