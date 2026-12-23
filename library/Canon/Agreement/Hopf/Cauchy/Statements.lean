import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Cauchy's theorem for semisimple Hopf algebras: statement
-/

namespace RefAgreement.Hopf

/-- **Cauchy's theorem.** If a prime `p` divides the dimension of a semisimple Hopf algebra over an
algebraically closed field of characteristic zero, then the exponent is finite and `p` divides
it. Finite dimension is not assumed: the dimension is read as `0` in the infinite case. The
exponent `Hopf.exponent K H` is `0` exactly when it is infinite.

Catalogue: qt-thm-w-ref-add-cauchy -/
theorem exponent_ne_zero_and_dvd_of_prime_dvd_finrank
    {K H : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing H] {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Module.finrank K H) :
    _root_.Hopf.exponent K H ≠ 0 ∧ p ∣ _root_.Hopf.exponent K H := sorry

end RefAgreement.Hopf
