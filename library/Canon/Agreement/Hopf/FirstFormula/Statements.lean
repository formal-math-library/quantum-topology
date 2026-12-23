import Canon.Agreement.Hopf.FirstFormula
import Canon.Hopf.TensorPowerRep
import Canon.RingTheory.HopfAlgebra.FrobeniusSchur
import Mathlib.Algebra.CharZero.Defs
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The first formula for higher Frobenius–Schur indicators: statement
-/

open Coalgebra

namespace RefAgreement.Hopf

/-- **The first formula.** Let `H` be a semisimple Hopf algebra over an algebraically closed field
of characteristic zero, `Λ` a normalised two-sided integral, `ρ` a finite-dimensional
representation on `V` and `m ≥ 1`. Then `Λ` is the normalised integral with which the indicator
`ν_m` is formed, `H` acts `K`-linearly on `V^{⊗m}` through the iterated coproduct, the cyclic
shift preserves the invariants `(V^{⊗m})^H`, and `ν_m` is the trace of its restriction to them.

Catalogue: qt-thm-w-ref-add-firstformula -/
theorem frobeniusSchurIndicator_eq_trace_cyclicShift
    {K H V : Type*} [Field K] [IsAlgClosed K] [CharZero K] [Ring H] [HopfAlgebra K H]
    [IsSemisimpleRing H] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (Λ : H) (hleft : _root_.Hopf.IsLeftIntegral K Λ) (hright : _root_.Hopf.IsRightIntegral K Λ)
    (hcounit : counit (R := K) Λ = 1)
    (ρ : H →ₐ[K] Module.End K V) (m : ℕ) (hm : 1 ≤ m) :
    Λ = _root_.Hopf.normalizedIntegral K H ∧
      (∀ (c : K) (h : H) (x : TensorPower K m V),
        _root_.Hopf.tensorPowerRep ρ m (c • h) x = c • _root_.Hopf.tensorPowerRep ρ m h x) ∧
      ∃ hα : ∀ x ∈ invariants (_root_.Hopf.tensorPowerRep ρ m),
          cyclicShift K V m x ∈ invariants (_root_.Hopf.tensorPowerRep ρ m),
        _root_.Hopf.frobeniusSchurIndicator m ρ =
          LinearMap.trace K _ ((cyclicShift K V m).restrict hα) := sorry

end RefAgreement.Hopf
