/-
The class of a stack of shifted smoothings in the Temperley–Lieb algebra.
-/
import Canon.Khovanov.JonesWenzlProjector.Decategorification
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams
import Canon.Lemmas.TemperleyLieb.TLBasic

/-!
# Stacking is the product of the Temperley–Lieb algebra

A tangle `D` with `c` circles and shift `k` has the class `q ^ k * (q + q⁻¹) ^ c` times its diagram
without circles.  Stacking tangles multiplies these classes.

## Main results

* `BarNatan.stackOp_class_eq_mul`: the class of a stack is the product of the classes.
-/

open scoped LaurentSeries

namespace BarNatan

variable {R : Type} [CommRing R] {n : ℕ}

/-- **Stacking is the product of the Temperley–Lieb algebra.**  The class of `X` on top of `Y` is
the class of `X` times the class of `Y`. -/
theorem stackOp_class_eq_mul (X Y : ShiftedDotted R (n + n)) :
    ((stackOp n n n R).obj (stackSlots X Y)).series • TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n
        ((stackOp n n n R).obj (stackSlots X Y)).smoothing.toDiagram =
      (X.series • TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n X.smoothing.toDiagram) *
        (Y.series • TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n Y.smoothing.toDiagram) := by
  change (stackObj X Y).series • TemperleyLiebB.TL.basis ℚ⸨X⸩ loopSeries n
    (stackObj X Y).smoothing.toDiagram = _
  rw [smul_mul_smul_comm, TemperleyLiebB.TL.basis_mul_basis, smul_smul, toDiagram_stackObj,
    ShiftedDotted.series, loopCount_stackObj, shift_stackObj, ShiftedDotted.series,
    ShiftedDotted.series]
  have h : HahnSeries.single (X.shift + Y.shift) (1 : ℚ) =
      HahnSeries.single X.shift 1 * HahnSeries.single Y.shift 1 := by
    rw [HahnSeries.single_mul_single, one_mul]
  rw [h, pow_add, pow_add]
  congr 1
  ring

end BarNatan
