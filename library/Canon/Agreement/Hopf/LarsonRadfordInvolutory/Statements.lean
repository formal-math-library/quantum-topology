import Canon.Hopf.Integral
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The theorems of Sweedler and of Larson and Radford on semisimple Hopf algebras: statement
-/

open WithConv

namespace RefAgreement.Hopf

universe u v

/-- A semisimple Hopf algebra over any field is finite-dimensional. Over an algebraically closed
field of characteristic zero, moreover, the dual algebra of all linear forms, with convolution as
product, is semisimple and the antipode squares to the identity.

Catalogue: qt-thm-w-ref-add-larsonradfordinvolutory -/
theorem finiteDimensional_and_cosemisimple_and_isInvolutory :
    (∀ (K : Type u) (H : Type v) [Field K] [Ring H] [HopfAlgebra K H] [IsSemisimpleRing H],
        FiniteDimensional K H) ∧
      ∀ (K : Type u) (H : Type v) [Field K] [IsAlgClosed K] [CharZero K] [Ring H]
        [HopfAlgebra K H] [IsSemisimpleRing H],
        IsSemisimpleRing (WithConv (H →ₗ[K] K)) ∧ _root_.Hopf.IsInvolutory K H := sorry

end RefAgreement.Hopf
