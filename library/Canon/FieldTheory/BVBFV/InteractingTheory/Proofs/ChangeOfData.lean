/-
Equivalences of sums over graphs as changes of data.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.GluingFactor
import Canon.Lemmas.FieldTheoryResults.BVBFV.ChangeOfData

/-!
# Equivalences as changes of data

A conjugation of the boundary operators that carries one functional to another up to an exact term
is a change of data.

## Main results

* `StatementNotions.BVBFV.AreEquivalentThrough.isChangeOfData`
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {g g' : GaugeFixing P} {ι : Type}

/-- Symmetric functionals are those on which boundary operators act. -/
theorem mem_boundaryFunctionals {d : ResidualBases g}
    {F : List (d.gaugeData.variables ι).Point → StateRing} (hF : IsSymmetricFunctional F) :
    F ∈ boundaryFunctionals n P.N ι (ResidualSpace.ofBases d).Res P.aPart
      (ResidualSpace.ofBases d).deg StateRing :=
  ⟨hF.1, fun pre post inA v v' x y q α => hF.2 pre post inA v v' x y q α⟩

-- extensions for two gauge data agree only by unfolding their matchers
set_option smartUnfolding false in
/-- The two extensions of an operator on functionals of boundary fields agree. -/
theorem onBoundaryFields_eq_extendToResidual (d : ResidualBases g) (η : P.PairForm n)
    (u : (List ((d.gaugeData.boundaryData η).variables ι).Point → StateRing) →
      List ((d.gaugeData.boundaryData η).variables ι).Point → StateRing)
    (F : List (d.gaugeData.variables ι).Point → StateRing) :
    onBoundaryFields u F = extendToResidual d.gaugeData η u F :=
  rfl

/-- **An equivalence of functionals is a change of data.** -/
theorem AreEquivalentThrough.isChangeOfData [Fintype ι] [DecidableEq ι]
    {V : BFLikeTheory n P.M (1 : ι → ℤ)} (c : ResidualBases g) (c' : ResidualBases g')
    {u : (List (((transportedBases c' g).gaugeData.boundaryData g'.propagator).variables ι).Point →
        StateRing) →
      List (((transportedBases c' g).gaugeData.boundaryData g'.propagator).variables ι).Point →
        StateRing}
    {Ψ Ψ' : List ((transportedBases c' g).gaugeData.variables ι).Point → StateRing}
    (hΨ : IsSymmetricFunctional Ψ)
    (h : AreEquivalentThrough (transportedBases c' g) g' V.toInteraction u Ψ Ψ') :
    (ResidualSpace.ofBases c).IsChangeOfData V (ResidualSpace.ofBases c') u Ψ Ψ' := by
  obtain ⟨hu, ξ, hξ, hd, he⟩ := h
  refine ResidualSpace.isChangeOfData_of_isBoundaryConjugation (W := ResidualSpace.ofBases c)
    (W' := ResidualSpace.ofBases c') hu (mem_boundaryFunctionals hΨ) (mem_boundaryFunctionals hξ)
      hd ?_
  refine (sub_eq_iff_eq_add'.1 he).trans (congrArg₂ (· + ·)
    (onBoundaryFields_eq_extendToResidual (transportedBases c' g) g'.propagator u Ψ).symm ?_)
  exact (masterOperator_withForms_eq (G := (transportedBases c' g).gaugeData) g'.propagator 0 0 _
    ξ).symm.trans (ResidualSpace.coordinateMaster_eq_of_mem (.ofBases c') V hξ.1).symm

end StatementNotions.BVBFV
