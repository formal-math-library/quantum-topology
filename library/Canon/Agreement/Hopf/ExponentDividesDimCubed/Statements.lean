import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The exponent divides the cube of the dimension: statement
-/

namespace RefAgreement.Hopf

/-- The exponent of a semisimple Hopf algebra over an algebraically closed field of characteristic
zero is finite and divides the cube of the dimension. Finite dimension is not assumed: the
dimension is read as `0` in the infinite case. The exponent `Hopf.exponent K H` is `0` exactly
when it is infinite.

Catalogue: qt-thm-w-ref-add-exponentdividesdimcubed -/
theorem exponent_ne_zero_and_dvd_finrank_cube
    {K H : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing H] :
    _root_.Hopf.exponent K H ≠ 0 ∧ _root_.Hopf.exponent K H ∣ Module.finrank K H ^ 3 := sorry

end RefAgreement.Hopf
