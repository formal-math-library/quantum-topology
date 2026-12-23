/-
Equivalence of normalised states is symmetric.
-/
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.SmoothGaugeChange
import Canon.FieldTheory.BVBFV.InteractingTheory.Proofs.Transitivity
import Canon.Lemmas.FurtherNotions.BVBFVTests.ConjugationEquiv

/-!
# Equivalence of normalised states is symmetric

The inverse of a conjugation of boundary operators is one, and it gives the equivalence back.

## Main results

* `StatementNotions.BVBFV.AreEquivalentThrough.symm`
-/

open BVBFV FurtherNotions.BVBFVTests QuantisationTheory.BVBFV
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {gf gf' : GaugeFixing P} {ι : Type} [Fintype ι]
  {c : ResidualBases gf} {V : Interaction n P.M ι}
  {Ψ Ψ' : List (c.gaugeData.variables ι).Point → StateRing}

/-- **Equivalence of states is symmetric**, by the inverse conjugation, where the boundary operator
keeps the functionals symmetric in the letters. -/
theorem AreEquivalentThrough.symm (hn : n ≠ 0)
    {u : (List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing) →
      List ((c.gaugeData.boundaryData gf'.propagator).variables ι).Point → StateRing}
    (hΨ : IsSymmetricFunctional Ψ) (hΨ' : IsSymmetricFunctional Ψ')
    (hΩ : ∀ F ∈ symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator),
      boundaryOperator V (c.gaugeData.boundaryData gf.propagator) P.boundaryOrientation F ∈
        symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator))
    (h : AreEquivalentThrough c gf' V u Ψ Ψ') :
    ∃ v, (∀ F ∈ symmetricFunctionals ι (c.gaugeData.boundaryData gf'.propagator), v (u F) = F) ∧
      AreEquivalentThrough (transportedBases c gf') gf V v Ψ' Ψ := by
  obtain ⟨hu, ξ, hξ, hd, he⟩ := h
  obtain ⟨v, hv, hvu, -⟩ := exists_inverse_of_isBoundaryConjugation hu hΩ
  have hv' : IsBoundaryConjugation { c.gaugeData with eta := gf'.propagator } gf.propagator V
    P.boundaryOrientation v := hv
  rw [extendToResidual_with_eta (η' := c.gaugeData.eta)] at he
  have hE : IsSymmetricFunctional (extendToResidual c.gaugeData c.gaugeData.eta u Ψ) :=
    isSymmetricFunctional_extendToResidual (G := c.gaugeData) (η := gf.propagator) hu hΨ
  have hm : IsSymmetricFunctional (masterOperator V { c.gaugeData with eta := gf'.propagator }
      P.boundaryOrientation ξ) := by
    rw [← he, sub_eq_add_neg, ← neg_one_smul StateRing]
    exact hΨ'.add (hE.smul _)
  have h₁ := extendToResidual_masterOperator hv' hn P.isClopen_aPart hξ hd hm
  have h₂ : extendToResidual c.gaugeData c.gaugeData.eta v
      (extendToResidual c.gaugeData c.gaugeData.eta u Ψ) = Ψ :=
    (extendToResidual_extendToResidual (G := c.gaugeData) u v Ψ).trans (Eq.trans (funext fun l =>
      congrArg (_ * ·) (congrFun (hvu _ (isSymmetricFunctional_comp_withResidualTail hΨ l)) _))
        (extendToResidual_id (η := c.gaugeData.eta) hΨ.1))
  refine ⟨v, hvu, hv, -(1 : StateRing) • extendToResidual c.gaugeData c.gaugeData.eta v ξ,
    (isSymmetricFunctional_extendToResidual hv' hξ).smul _, fun l hl =>
      mul_eq_zero_of_right _ (hasDegree_extendToResidual hv' hξ hd l hl), ?_⟩
  have hr := masterOperator_withForms_eq (V := V) (G := c.gaugeData) gf.propagator
    (transportedBases c gf').gaugeData.chi (transportedBases c gf').gaugeData.chiDual
      P.boundaryOrientation (-(1 : StateRing) • extendToResidual c.gaugeData c.gaugeData.eta v ξ)
  have h₃ : extendToResidual c.gaugeData c.gaugeData.eta v (Ψ' -
      extendToResidual c.gaugeData c.gaugeData.eta u Ψ) =
        extendToResidual c.gaugeData c.gaugeData.eta v Ψ' - Ψ := by
    rw [sub_eq_add_neg, ← neg_one_smul StateRing, extendToResidual_add hv' hΨ' (hE.smul _),
      extendToResidual_smul hv' _ hE, h₂, neg_one_smul, ← sub_eq_add_neg]
  have h₄ := (congrArg (extendToResidual c.gaugeData c.gaugeData.eta v) he).trans h₁
  rw [h₃] at h₄
  refine (congrArg (Ψ - ·) (extendToResidual_transportedBases (c := c) (gf₁ := gf')
    (gf' := gf) v Ψ')).trans (Eq.trans ?_ hr.symm)
  rw [StateScaling.masterOperator_smul, ← h₄, neg_one_smul, neg_sub]

end StatementNotions.BVBFV
