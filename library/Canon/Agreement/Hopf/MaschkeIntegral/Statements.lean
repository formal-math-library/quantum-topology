import Canon.Hopf.Integral
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# The normalised integral of a semisimple Hopf algebra: statement
-/

open Coalgebra

namespace RefAgreement.Hopf

/-- A semisimple Hopf algebra over an algebraically closed field of characteristic zero, of any
dimension, has exactly one normalised two-sided integral: an element `Λ` with
`h * Λ = ε h • Λ = Λ * h` for every `h` and `ε Λ = 1`.

Catalogue: qt-thm-w-ref-add-maschkeintegral -/
theorem existsUnique_normalisedIntegral
    {K H : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing H] :
    ∃! Λ : H, _root_.Hopf.IsLeftIntegral K Λ ∧ _root_.Hopf.IsRightIntegral K Λ ∧
      counit (R := K) Λ = 1 := sorry

end RefAgreement.Hopf
