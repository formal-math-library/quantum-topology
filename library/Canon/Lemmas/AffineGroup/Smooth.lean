import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Smooth
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.HopfAlgebra.TensorProduct

/-!
# Affine groups of finite type in characteristic zero are smooth

Over any field of characteristic zero: over an algebraic closure this is Cartier's theorem, and
smoothness descends.

## Main results

* `HopfAlgebra.smooth_of_finiteType_of_charZero`: the theorem.
-/

noncomputable section

open TensorProduct

universe u

namespace HopfAlgebra

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- An affine group of finite type over a field of characteristic zero is smooth. -/
theorem smooth_of_finiteType_of_charZero [CharZero k] [Algebra.FiniteType k H] :
    Algebra.Smooth k H := by
  have : CharZero (AlgebraicClosure k) :=
    charZero_of_injective_algebraMap (algebraMap k (AlgebraicClosure k)).injective
  have : Algebra.Smooth (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] H) := smooth_of_charZero
  exact .of_smooth_tensorProduct_of_faithfullyFlat (AlgebraicClosure k)

end HopfAlgebra
