import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The prime divisors of dimension and exponent: statement
-/

namespace RefAgreement.Hopf

/-- For a semisimple Hopf algebra over an algebraically closed field of characteristic zero a
prime divides the dimension (read as `0` in the infinite case) if and only if it divides the
exponent, stated as the two implications. The exponent `Hopf.exponent K H` records infinity as
`0`, so divisibility in `ℕ` is divisibility in `ℕ ∪ {∞}` with `p · ∞ = ∞`: every prime divides
an infinite exponent.

Catalogue: qt-thm-w-ref-add-primedividesdimiffexponent -/
theorem prime_dvd_finrank_and_exponent
    {K H : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing H] {p : ℕ} (hp : p.Prime) :
    (p ∣ Module.finrank K H → p ∣ _root_.Hopf.exponent K H) ∧
      (p ∣ _root_.Hopf.exponent K H → p ∣ Module.finrank K H) := sorry

end RefAgreement.Hopf
