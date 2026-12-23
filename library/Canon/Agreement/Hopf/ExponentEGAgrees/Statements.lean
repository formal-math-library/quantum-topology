import Canon.Agreement.Hopf.ExponentEGAgrees
import Canon.Hopf.Integral
import Canon.RingTheory.HopfAlgebra.SweedlerPower
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The exponent of Etingof and Gelaki of an involutory Hopf algebra: statement
-/

open Coalgebra

namespace RefAgreement.Hopf

/-- Let `H` be a Hopf algebra over a field, of any dimension, with bijective antipode squaring to
the identity. Its Etingof–Gelaki exponent is the least `n ≥ 1` for which the product of `n`
factors composed with the `n`-fold iterated coproduct is the linear map `η ∘ ε`, and is infinite
(recorded as `0`) when there is no such `n`. If moreover the field is algebraically closed of
characteristic zero and `H` is semisimple, it equals the exponent of Kashina, Sommerhäuser and
Zhu.

Catalogue: qt-thm-w-ref-add-exponentegagrees -/
theorem exponentEG_eq_of_isInvolutory
    {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] (hinv : _root_.Hopf.IsInvolutory k H)
    (hS : Function.Bijective (HopfAlgebra.antipode k (A := H))) :
    exponentEG k H hS =
        sInf {n : ℕ | 1 ≤ n ∧
          PiTensorProduct.lift (MultilinearMap.mkPiAlgebraFin k n H) ∘ₗ iterComul k H n =
            Algebra.linearMap k H ∘ₗ counit} ∧
      (IsAlgClosed k → CharZero k → IsSemisimpleRing H →
        exponentEG k H hS = _root_.Hopf.exponent k H) := sorry

end RefAgreement.Hopf
