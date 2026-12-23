import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The character `j ↦ i ^ j` of the cyclic group of order four

Its fourth power is `1` and its square at the generator is `-1`.

## Main results

* `DouglasReutter.stdAddChar_pow_four`, `DouglasReutter.stdAddChar_one_sq`,
  `DouglasReutter.stdAddChar_one_sq_ne_one`.
-/

namespace DouglasReutter

/-- The fourth power of the character `j ↦ i ^ j` of `ℤ/4` is `1`. -/
theorem stdAddChar_pow_four (g : ZMod 4) : (ZMod.stdAddChar g : ℂ) ^ 4 = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, show 4 • g = 0 from by revert g; decide,
    AddChar.map_zero_eq_one]

/-- The square of the character `j ↦ i ^ j` of `ℤ/4` is not `1` at `1`. -/
theorem stdAddChar_one_sq_ne_one : (ZMod.stdAddChar (1 : ZMod 4) : ℂ) ^ 2 ≠ 1 := by
  rw [sq, ← AddChar.map_add_eq_mul, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 4))]
  exact fun h => absurd (ZMod.injective_stdAddChar h) (by decide)

/-- The square of the value at `1` of the character `j ↦ i ^ j` of `ℤ/4` is `-1`. -/
theorem stdAddChar_one_sq : (ZMod.stdAddChar (1 : ZMod 4) : ℂ) ^ 2 = -1 := by
  have h : ZMod.stdAddChar ((1 : ℤ) : ZMod 4) = Complex.exp (2 * Real.pi * Complex.I * 1 / 4) :=
    by simpa using ZMod.stdAddChar_coe (N := 4) 1
  rw [Int.cast_one] at h
  rw [h, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  ring

end DouglasReutter
