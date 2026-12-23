/-
The parameter of a level and its root in the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.LevelAlcove
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelCategory.SimpleClasses

/-!
# The parameter of a level in the two parts of the library

At level `k` this library takes a root `s` of `q = exp (π i / (m (k + h^∨)))` with `q = s ^ D`,
for the determinant `D` of the Cartan matrix, and the other part of the library the root `levelRoot` of order
`L` of the same `q`, for the denominator `L` of the form on weights.  The second root is a power
of the first, and the two readings of `q ^ (x, y)` agree.

## Main statements

* `QuantumGroup.CartanDatum.levelRoot_toOther_eq_zpow`
* `QuantumGroup.CartanDatum.levelRoot_toOther_pow_weightDenominator`
* `QuantumGroup.CartanDatum.levelRoot_toOther_zpow_weightExponent`
-/

noncomputable section

namespace QuantumGroup

namespace CartanDatum

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} (hC : C.IsSimple) (k : ℕ)
  {s : ℂˣ} (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I /
    (C.rootLengthRatio * (k + C.dualCoxeterNumber) * C.index)))

include hC hs

/-- The root of the other part of the library is the power `D / L` of the root `s`. -/
theorem levelRoot_toOther_eq_zpow :
    C.toOther.levelRoot (C.toOther.lacingNumber * (k + C.toOther.dualCoxeterNumber)) =
      s ^ (C.index / C.toOther.weightDenominator) := by
  have h := congrArg (Int.cast : ℤ → ℂ) (C.weightDenominator_mul_eq_index hC.1 hC.2.2)
  push_cast at h
  have hD : (C.index : ℂ) ≠ 0 := Int.cast_ne_zero.2 (C.index_pos hC.1).ne'
  refine Units.ext ?_
  rw [Units.val_zpow_eq_zpow_val, hs, ← Complex.exp_int_mul, Canon.CartanDatum.levelRoot,
    Units.val_mk0, lacingNumber_toOther_eq_rootLengthRatio hC, dualCoxeterNumber_toOther hC,
    ← h, Nat.cast_mul, Nat.cast_add]
  congr 1
  rw [← h] at hD
  field_simp [left_ne_zero_of_mul hD, right_ne_zero_of_mul hD]

/-- The parameters `q` of the level agree. -/
theorem levelRoot_toOther_pow_weightDenominator :
    C.toOther.levelRoot (C.toOther.lacingNumber * (k + C.toOther.dualCoxeterNumber)) ^
        C.toOther.weightDenominator = s ^ C.index := by
  rw [levelRoot_toOther_eq_zpow hC k hs, ← zpow_natCast, ← zpow_mul, mul_comm,
    C.weightDenominator_mul_eq_index hC.1 hC.2.2]

/-- The readings of `q ^ (x, y)` at the two roots agree. -/
theorem levelRoot_toOther_zpow_weightExponent (x y : I → ℤ) :
    C.toOther.levelRoot (C.toOther.lacingNumber * (k + C.toOther.dualCoxeterNumber)) ^
        ((C.toOther.symmetriserGcd : ℤ) * C.toOther.weightExponent x y) =
      s ^ C.scaledWeightForm x y := by
  rw [levelRoot_toOther_eq_zpow hC k hs, ← zpow_mul,
    C.weightExponent_mul_index_div hC.1 hC.2.2]

end CartanDatum

end QuantumGroup

end
