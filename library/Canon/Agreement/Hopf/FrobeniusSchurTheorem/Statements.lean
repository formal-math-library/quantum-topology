import Canon.Agreement.Hopf.IndicatorProperties
import Canon.Hopf.Irreducible
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The Frobenius–Schur theorem for semisimple Hopf algebras: statement
-/

open Coalgebra

namespace RefAgreement.Hopf

/-- **The Frobenius–Schur theorem.** Let `H` be a semisimple Hopf algebra over an algebraically
closed field of characteristic zero, `Λ` a normalised two-sided integral and `ρ` a simple
finite-dimensional representation on `V`. Then `Λ` is the normalised integral with which the
second indicator `ν₂` is formed; exactly one of the following holds: `V` is not self-dual, `V`
has a non-degenerate symmetric invariant form, `V` has a non-degenerate skew-symmetric one; and
`ν₂` is `0`, `1`, `-1` in the three cases.

Convention: non-degenerate means that only `0` pairs to zero with every vector, in either argument; `V` being finite-dimensional, this is the same as `x ↦ B x` being a bijection onto the dual space.

Catalogue: qt-thm-w-ref-add-frobeniusschurtheorem -/
theorem frobeniusSchurIndicator_two_trichotomy
    {K H V : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing H] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Λ : H) (hleft : _root_.Hopf.IsLeftIntegral K Λ) (hright : _root_.Hopf.IsRightIntegral K Λ)
    (hcounit : counit (R := K) Λ = 1)
    (ρ : H →ₐ[K] Module.End K V) (hρ : _root_.Hopf.IsIrreducibleRep ρ) :
    let notSelfDual : Prop := ¬ IsSelfDualRep ρ
    let symmetricForm : Prop := HasSymmetricInvariantForm ρ
    let skewForm : Prop := HasSkewInvariantForm ρ
    Λ = _root_.Hopf.normalizedIntegral K H ∧
      ((notSelfDual ∨ symmetricForm ∨ skewForm) ∧ ¬ (notSelfDual ∧ symmetricForm) ∧
        ¬ (notSelfDual ∧ skewForm) ∧ ¬ (symmetricForm ∧ skewForm)) ∧
      (notSelfDual → _root_.Hopf.frobeniusSchurIndicator 2 ρ = 0) ∧
      (symmetricForm → _root_.Hopf.frobeniusSchurIndicator 2 ρ = 1) ∧
      (skewForm → _root_.Hopf.frobeniusSchurIndicator 2 ρ = -1) := sorry

end RefAgreement.Hopf
