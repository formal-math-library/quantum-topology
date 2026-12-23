import Canon.HigherFusion.FusionTwo.EmergentFermions.Classification.Proofs
import Canon.HigherFusion.FusionTwo.EmergentFermions.TopologicalOrder
import Canon.Lemmas.RefinedNotions.WittSpectrum.Fermionic

/-!
# Topological orders with emergent fermions and classes in the spectrum `sW`

* `RefinedNotions.SupercohomologyExtension.exists_orderOfReducedClass`: the classification of the
  orders with emergent fermions and a gapped boundary by reduced classes with coefficients in an
  extension of `SH`.
* `RefinedNotions.FermionicWittSpectrum.exists_orderOfReducedClass`: the case of the spectrum `sW`.
-/

namespace RefinedNotions

open CategoryTheory Bicategory HigherFusion in
/-- An order has a gapped boundary when it is the Drinfeld centre of a fusion 2-category. -/
private def HasGappedBoundary.{w, v, u} {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear ℂ (a ⟶ b)] {MB : MonoidalBicategory B}
    (Br : BraidedMonoidalBicategory MB.toTensorAssociator MB.pentagonator MB.associahedron
      MB.tensorUnit MB.twoUnitors) : Prop :=
  ∃ (C : Type 1) (_ : Bicategory.{0, 1} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
    (_ : ∀ a b : C, Linear ℂ (a ⟶ b)) (MC : MonoidalBicategory C),
    IsFusionTwoCategory ℂ MC ∧ IsLinearDrinfeldCentre Br ℂ MC

end RefinedNotions

open HigherFusion StatementNotions

namespace RefinedNotions

namespace SupercohomologyExtension

/-- **The classification by reduced classes in an extension of `SH`.** Let the lowest homotopy group
of an extension of `SH` come from the equivariant cohomology of the point. Then the topological
orders with emergent fermions are classified by triples of a finite group `G`, a central element
`ε ≠ 1` of order two and a reduced twisted equivariant class of `BG` with coefficients in the
extension. -/
theorem exists_orderOfReducedClass (E : SupercohomologyExtension)
    (h : Function.Surjective E.forgetAction) :
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → E.ReducedClass S → TopologicalOrder,
      (∀ S hS ω, HasGappedBoundary (Φ S hS ω).braiding ∧
        HasPointParticles ℂ (Φ S hS ω).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding) ∧
      ∀ S hS ω T hT ω', AreBraidedEquivalent ℂ (Φ S hS ω).braiding (Φ T hT ω').braiding ↔
        ∃ e : FiniteSupergroup.Iso S T, ReducedClass.pullback E ⟨e.1.toMonoidHom, e.2⟩ ω' = ω := by
  obtain ⟨-, -, -, Φ, h₁, h₂, h₃⟩ := topologicalOrder_emergentFermions_classification_proved
  obtain ⟨c, hc⟩ : ∃ c : ∀ S : FiniteSupergroup.{0}, SupercohomologyModPoint S ≃ E.ReducedClass S,
      ∀ S ω, c S ω = E.comparison S ω :=
    ⟨fun S => Equiv.ofBijective _ (comparison_bijective h), fun _ _ => rfl⟩
  refine ⟨fun S hS ω => Φ S hS ((c S).symm ω), fun S hS ω => ?_, fun A hb hA => ?_,
    fun S hS ω T hT ω' => (h₃ S hS _ T hT _).trans (exists_congr fun e => ?_)⟩
  · -- the boundary is a field only when orders are required to have one
    first
    | exact h₁ S hS ((c S).symm ω)
    | exact ⟨(Φ S hS ((c S).symm ω)).exists_isLinearDrinfeldCentre, h₁ S hS ((c S).symm ω)⟩
  · obtain ⟨S, hS, ω, hω⟩ :
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding := by
      first
      | exact h₂ A hb hA
      | exact h₂ A hA
    obtain ⟨ω, rfl⟩ := (c S).symm.surjective ω
    exact ⟨S, hS, ω, hω⟩
  · rw [Equiv.eq_symm_apply, hc, comparison_pullback, ← hc, Equiv.apply_symm_apply]

end SupercohomologyExtension

/-- **The classification by reduced classes in the spectrum `sW`.** The topological orders with
emergent fermions are classified by triples of a finite group `G`, a central element `ε ≠ 1` of
order two and a reduced twisted equivariant class of `BG` with coefficients in `sW`. -/
theorem FermionicWittSpectrum.exists_orderOfReducedClass (E : FermionicWittSpectrum) :
    ∃ Φ : (S : FiniteSupergroup.{0}) → S.IsFermionic → E.ReducedClass S → TopologicalOrder,
      (∀ S hS ω, HasGappedBoundary (Φ S hS ω).braiding ∧
        HasPointParticles ℂ (Φ S hS ω).monoidal S) ∧
      (∀ A : TopologicalOrder, HasGappedBoundary A.braiding → HasEmergentFermions ℂ A.monoidal →
        ∃ S hS ω, AreBraidedEquivalent ℂ A.braiding (Φ S hS ω).braiding) ∧
      ∀ S hS ω T hT ω', AreBraidedEquivalent ℂ (Φ S hS ω).braiding (Φ T hT ω').braiding ↔
        ∃ e : FiniteSupergroup.Iso S T, SupercohomologyExtension.ReducedClass.pullback
          E.toSupercohomologyExtension ⟨e.1.toMonoidHom, e.2⟩ ω' = ω :=
  SupercohomologyExtension.exists_orderOfReducedClass _ E.forgetAction_surjective

end RefinedNotions
