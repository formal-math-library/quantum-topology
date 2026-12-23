/-
Semisimple Hopf algebras: integrals, finiteness, the dual algebra and the antipode.
-/
import Canon.Hopf.Integral
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Semisimple Hopf algebras

* `Hopf.existsUnique_normalized_twoSidedIntegral`: the normalised two-sided integral.
* `Hopf.finiteDimensional_and_isInvolutory_of_isSemisimpleRing`: finite dimension over any
  field, and the theorem of Larson and Radford in characteristic zero.
-/

open Coalgebra

namespace Hopf

/-- A semisimple Hopf algebra over an algebraically closed field of characteristic zero has
exactly one element that is a left and a right integral and has counit `1`.

Catalogue: qt-thm-w-ref-add-maschkeintegral -/
theorem existsUnique_normalized_twoSidedIntegral
    {K H : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing H] :
    ∃! Λ : H, IsLeftIntegral K Λ ∧ IsRightIntegral K Λ ∧ counit (R := K) Λ = 1 := sorry

/-- A Hopf algebra over any field that is semisimple as a ring is finite-dimensional. If the
field is algebraically closed of characteristic zero, the dual algebra `H*` (Mathlib's convolution
algebra `WithConv (H →ₗ[K] K)` on the linear forms) is then semisimple too, and the antipode
squares to the identity.

Catalogue: qt-thm-w-ref-add-larsonradfordinvolutory -/
theorem finiteDimensional_and_isInvolutory_of_isSemisimpleRing
    {K H : Type*} [Field K] [Ring H] [HopfAlgebra K H] [IsSemisimpleRing H] :
    FiniteDimensional K H ∧
      (IsAlgClosed K → CharZero K →
        IsSemisimpleRing (WithConv (H →ₗ[K] K)) ∧ IsInvolutory K H) := sorry

end Hopf
