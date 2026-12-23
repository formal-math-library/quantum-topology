/-
The iterated comultiplication against the one of the library.
-/
import Canon.Agreement.Hopf.Integral
import Canon.RingTheory.HopfAlgebra.Dieudonne

/-!
# The iterated comultiplication is `Coalgebra.iterComul`

* `RefAgreement.iterComul_eq_coalgebraIterComul`: the two maps are equal at every index.
-/

namespace RefAgreement

/-- The iterated comultiplication is the library's: both satisfy the same recursion. -/
theorem iterComul_eq_coalgebraIterComul {R C : Type*} [CommSemiring R] [AddCommMonoid C]
    [Module R C] [Coalgebra R C] (n : ℕ) : iterComul R C n = Coalgebra.iterComul R C n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterComul, Coalgebra.iterComul, ih]

end RefAgreement
