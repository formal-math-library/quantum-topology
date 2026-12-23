/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Existence
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Invariants
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Exists
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.CentreAnomaly
import Canon.Lemmas.StateSum.Bridge
import Canon.TensorCat.GCentre.Construction

/-!
# The comparison from the values of state sum theories at presentations

The centre of a spherical `G`-fusion category is modular, the dimension of the neutral component is
a rank of it and it has no anomaly, presentations exist and the state sum theory exists.  So the
comparison of the state sum and surgery theories needs only the value of a state sum theory at
presentations of closed connected manifolds.

## Main results

* `DefectTQFT.SurgeryHQFT.stateSumHQFT_iso_surgeryHQFT_of_values`: the comparison.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT

/-- **The comparison from the values at presentations**: if every state sum theory of the category
takes at a presentation of a closed connected manifold the value of the presentation for the
centre and `dim C₁`, it is isomorphic to a theory with the surgery invariants of the centre. -/
theorem stateSumHQFT_iso_surgeryHQFT_of_values {k : Type w} [Field k] [IsAlgClosed k]
    {G : Type w'} [Group G] {X : Type v'} [TopologicalSpace X] (x : X)
    (T : PointedEilenbergMacLaneOne G X x) {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
    [IsIdempotentComplete C] (γ : Grading G C)
    (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)
    (hvalue :
      letI := Grading.GCentre.rightRigid γ
      letI := Grading.GCentre.pivotal γ
      ∀ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        let Z := Grading.Crossing.structure' hγ.anchor fun g A =>
          Grading.Crossing.ofAnchor (hγ.anchor g) A
        ∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
          (h₁ : IsEmpty W.toXCobordism.xBase₁.M), ConnectedSpace W.toXCobordism.W →
        ∀ (N : G → ℕ) (R : ∀ a, Fin (N a) → γ.GCentre)
          (hR : ∀ a, Z.grading.IsRepresentativeSimples k a (R a)) (m : ℕ)
          (w : List (Fin (m - 1) × Bool)) (t : Fin m → G)
          (d : ReshetikhinTuraev.Component w → G)
          (h : IsXBraidSurgery T.fundamentalGroupEquiv w t d
            W.toXCobordism.orientation.toOrientation W.toXCobordism.charMap),
          (ExtendedHQFT.ofHQFT H).value W h₀ h₁ =
            xSurgeryValue k Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) N R
              (fun a => (hR a).mem) w t d h.1) :
    ∃ (Z : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ IsGCentreConstruction γ Z ∧ Z.IsGModular ∧
      IsNeutralRank Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) ∧
      (∃ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H) ∧
      ∀ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        ∃ H' : HQFT.{0} X x 2 k,
          (ExtendedHQFT.ofHQFT H').HasSurgeryInvariants Z
            (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
            T.fundamentalGroupEquiv ∧
          ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  have := T.isEilenbergMacLaneOne.1
  let cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A := fun g A =>
    Grading.Crossing.ofAnchor (hγ.anchor g) A
  let Z := Grading.Crossing.structure' hγ.anchor cr
  have hd := hdim
  simp only [StateSum.sphericalTrace_id] at hd
  have hmod : Z.IsGModular := isGModular_gCentre hγ (hS 1) hd cr
  have hrank : IsNeutralRank Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) := by
    simp only [StateSum.sphericalTrace_id]
    exact isNeutralRank_gCentre hγ (hS 1) hd Z fun _ _ => Iff.rfl
  refine ⟨Z, _, _, Grading.GCentre.isPivotalFunctor_forget γ,
    DefectTQFT.GCentre.isGCentreConstruction hγ.anchor cr hγ.unit_end
      (DefectTQFT.GCentre.nonempty_dimensionedObject hγ),
    hmod, hrank, exists_isStateSumTheory x T γ hγ n S hS hdim, fun H hH => ⟨H,
      hasSurgeryInvariants_of_presentations _ hmod hrank _
        (fun W h₀ h₁ hW => exists_isXBraidSurgery _ W h₀ h₁ hW)
        (fun W h₀ h₁ hW N R hR m w t d h => ?_),
      𝟙 H, fun M => Function.bijective_id⟩⟩
  rw [neutralGaussSum_gCentre hγ (hS 1) hd cr (hR 1) false, hvalue H hH W h₀ h₁ hW N R hR m w t d h]
  simp only [StateSum.sphericalTrace_id]
  rw [div_self hd, one_zpow, one_mul]

end DefectTQFT.SurgeryHQFT

end
