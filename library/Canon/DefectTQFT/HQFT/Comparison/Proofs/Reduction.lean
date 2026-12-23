/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Existence
import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.CentreAnomaly
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.OfRelation
import Canon.TensorCat.GCentre.Construction
import Canon.Topology.EilenbergMacLane.Pointed

/-!
# The comparison from related vectors

The centre of a spherical `G`-fusion category is modular, has the dimension of the neutral
component as a rank and has no anomaly, the state sum theory exists and surgery theories are
unique.  So the comparison of the state sum and surgery theories follows from: for every state sum
theory a relation between fillings and vectors that satisfies the criterion for a surgery theory.

## Main definitions

* `FurtherProofs.HQFTComparison.HasRelatedVectors`: a theory has such a relation.

## Main results

* `FurtherProofs.HQFTComparison.comparison_of_hasRelatedVectors`: the comparison.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

section Relation

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]

/-- The fillings have related vectors in the theory `H` that exist, span, are kept by cobordisms
and disjoint unions, split along closed pieces and have the surgery values on closed connected
fillings. -/
def HasRelatedVectors (S : BraidedGCrossed k G C) (D : k)
    (φ : FundamentalGroup.Concat X x ≃* G) (H : HQFT.{0} X x 2 k) : Prop :=
  ∃ R : ∀ P : Filling S φ, H.space P.surface → Prop,
    (∀ P, ∃ y, R P y) ∧
    (∀ M : XManifold.{0} X x 2, Submodule.span k
      {y | ∃ (P : Filling S φ) (z : H.space P.surface) (e : P.surface.XHomeomorph M),
        R P z ∧ y = H.act e z} = ⊤) ∧
    (∀ (P : Filling S φ) (W : XCobordism.{0} X x 2) (Q : Filling S φ)
      (f : P.surface.XHomeomorph W.xBase₀)
      (g : XCobordism.Gluing P.bare (W.map (ContinuousMap.const X PUnit.unit) rfl) Q.bare
        (P.attachIso W f))
      (e : W.xBase₁.XHomeomorph Q.surface) (F : P.GraphImage Q g.j₀),
      (∀ m, e.toDiffeomorph m = g.base₁.toDiffeomorph m) → Function.Bijective F.index →
      (∀ w h, Q.map ⟨g.j₁ w, h⟩ = W.charMap w) →
      ∀ y, R P y → R Q (H.act e (H.τ W (H.act f y)))) ∧
    (∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) →
      ∀ y y', R P y → R P' y' → R Q ((H.tensorIso D₁).symm (y ⊗ₜ y'))) ∧
    (∀ (P P' Q : Filling S φ) (D₀ : XCobordism.DisjointUnion P.bare P'.bare Q.bare)
      (D₁ : XManifold.DisjointUnion P.surface P'.surface Q.surface)
      (F : P.GraphImage Q D₀.i) (F' : P'.GraphImage Q D₀.j),
      IsEmpty P.surface.M → IsEmpty P'.surface.M →
      (∀ m, D₁.i m = D₀.base₁.i m) → (∀ m, D₁.j m = D₀.base₁.j m) →
      IsCompl (range F.index) (range F'.index) → ∀ y, R Q y →
      ∃ z z', R P z ∧ R P' z' ∧ H.tensorIso D₁ y = z ⊗ₜ z') ∧
    (∀ (P : Filling S φ) (h : IsEmpty P.surface.M), IsEmpty P.bare.W → ∀ y, R P y →
      H.unitIso P.surface h y = 1) ∧
    ∀ (P : Filling S φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
      Nonempty (SurgeryPresentation P) ∧
        ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (Rep : ∀ a, Fin (N a) → C)
          (hR : ∀ a, S.grading.IsRepresentativeSimples k a (Rep a)) y, R P y →
          H.unitIso P.surface h y = Q.value D N Rep fun a => (hR a).mem

/-- A theory with related vectors is the surgery theory of an anomaly free modular category. -/
theorem HasRelatedVectors.isSurgeryHQFT {S : BraidedGCrossed k G C} {D : k}
    {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{0} X x 2 k}
    (h : HasRelatedVectors S D φ H) (hX : IsEilenbergMacLaneOneB G X) (hS : S.IsGModular)
    (hD : IsNeutralRank S D)
    (hgauss : ∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
      neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) :
    IsSurgeryHQFT S D φ H := by
  obtain ⟨R, hexists, hspan, hglue, hunion, hsplit, hempty, hclosed⟩ := h
  exact isSurgeryHQFT_of_relation hX hS hD hgauss R hexists hspan hglue hunion hsplit hempty
    hclosed

end Relation

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C]

open DefectTQFT.SurgeryHQFT in
/-- **The comparison from related vectors**: if in every state sum theory of the category the
fillings have related vectors for the centre and `dim C₁`, the state sum and surgery theories
exist and are isomorphic. -/
theorem comparison_of_hasRelatedVectors (x : X) (T : PointedEilenbergMacLaneOne G X x)
    (γ : Grading G C) (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)
    (hrelation :
      letI := Grading.GCentre.rightRigid γ
      letI := Grading.GCentre.pivotal γ
      haveI := hγ.isIdempotentComplete
      ∀ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        HasRelatedVectors
          (Grading.Crossing.structure' hγ.anchor fun g A =>
            Grading.Crossing.ofAnchor (hγ.anchor g) A)
          (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) T.fundamentalGroupEquiv H) :
    ∃ (Z : BraidedGCrossed k G γ.GCentre) (_ : RightRigidCategory γ.GCentre)
      (_ : PivotalCategoryB γ.GCentre),
      IsPivotalFunctor (Grading.GCentre.forget γ) ∧ IsGCentreConstruction γ Z ∧ Z.IsGModular ∧
      IsNeutralRank Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) ∧
      (∃ H : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H) ∧
      (∃ H' : HQFT.{0} X x 2 k,
        IsSurgeryHQFT Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
          T.fundamentalGroupEquiv H') ∧
      ∀ H H' : HQFT.{0} X x 2 k,
        IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
        IsSurgeryHQFT Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
          T.fundamentalGroupEquiv H' →
        ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  have := hγ.isIdempotentComplete
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  let cr : ∀ (g : G) (A : γ.GCentre), Grading.Crossing γ g A := fun g A =>
    Grading.Crossing.ofAnchor (hγ.anchor g) A
  let Z := Grading.Crossing.structure' hγ.anchor cr
  have hd := hdim
  simp only [StateSum.sphericalTrace_id] at hd
  have hmod : Z.IsGModular := isGModular_gCentre hγ (hS 1) hd cr
  have hrank : IsNeutralRank Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) := by
    simp only [StateSum.sphericalTrace_id]
    exact isNeutralRank_gCentre hγ (hS 1) hd Z fun _ _ => Iff.rfl
  have hgauss : ∀ (N : ℕ) (I : Fin N → γ.GCentre)
      (hI : Z.grading.IsRepresentativeSimples k 1 I),
      neutralGaussSum Z I hI.mem true = ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ∧
        neutralGaussSum Z I hI.mem false = ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 := by
    intro N I hI
    simp only [StateSum.sphericalTrace_id]
    exact ⟨neutralGaussSum_gCentre hγ (hS 1) hd cr hI true,
      neutralGaussSum_gCentre hγ (hS 1) hd cr hI false⟩
  have hsurgery : ∀ H : HQFT.{0} X x 2 k,
      IsStateSumTheory (fun a i => ⟨S a i, (hS a).end_scalar i⟩) γ T.fundamentalGroupEquiv H →
      IsSurgeryHQFT Z (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2)
        T.fundamentalGroupEquiv H := fun H hH =>
    (hrelation H hH).isSurgeryHQFT T.isEilenbergMacLaneOne hmod hrank hgauss
  obtain ⟨H₀, hH₀⟩ := exists_isStateSumTheory x T γ hγ n S hS hdim
  exact ⟨Z, _, _, Grading.GCentre.isPivotalFunctor_forget γ,
    DefectTQFT.GCentre.isGCentreConstruction hγ.anchor cr hγ.unit_end
      (DefectTQFT.GCentre.nonempty_dimensionedObject hγ),
    hmod, hrank, ⟨H₀, hH₀⟩, ⟨H₀, hsurgery H₀ hH₀⟩,
    fun H H' hH hH' =>
      FieldTheoryResults.HQFTUnique.exists_hom_bijective_of_isSurgeryHQFT (hsurgery H hH) hH'⟩

end FurtherProofs.HQFTComparison

end
