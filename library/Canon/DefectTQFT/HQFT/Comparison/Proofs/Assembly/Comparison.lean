/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Glue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.RimCriterion
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Split
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Union
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Join
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Exists
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.NaturalWeight
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Theory.Transfer

/-!
# The comparison from the rims of split colours

The rims of split colours are natural and have exterior systems, and related vectors follow gluings
and unions.  So the comparison follows when for some splittings these vectors span on connected
surfaces and for all they have the surgery values.

The surgery theory is built here from fillings whose arcs are named by the inputs of the coupons; by
`FurtherTheory.GraphHQFT.isSurgeryHQFT_of_fillings` it is the surgery theory of coloured graphs.

## Main results

* `FurtherProofs.HQFTComparison.comparison_of_span_of_value`: the comparison from these two.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction DefectTQFT
open FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] [HasFiniteBiproducts C]

/-- **The comparison from spanning and the surgery values**: spanning for some
splittings of the colours, the values for all. -/
theorem comparison_of_span_of_value (x : X) (T : PointedEilenbergMacLaneOne G X x)
    (γ : Grading G C) (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)
    (hspan :
      ∀ [PathConnectedSpace X] [Nonempty (Reps.ofFamily hγ n S hS).Label],
        ∃ dec : ∀ (a : G) (A : γ.GCentre),
          (Crossing.structure' hγ.anchor fun g A =>
              Crossing.ofAnchor (hγ.anchor g) A).grading.component a A →
            ColourSplit (Reps.ofFamily hγ n S hS) a A,
        ∀ (L : TransportLaws.{0} T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS))
          (U : UnionLaws.{0} T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS))
          (M : XManifold.{0} X x 2), ConnectedSpace M.M → Submodule.span k
          {y | ∃ (P : Filling (Crossing.structure' hγ.anchor fun g A =>
              Crossing.ofAnchor (hγ.anchor g) A) T.fundamentalGroupEquiv)
            (z : (L.kernel U).theory.space P.surface) (e : P.surface.XHomeomorph M),
            RimRelated (graphRim hγ (Reps.ofFamily hγ n S hS) dec) L U P z ∧
              y = (L.kernel U).theory.act e z} = ⊤)
    (hvalue :
      letI := Grading.GCentre.rightRigid γ
      letI := Grading.GCentre.pivotal γ
      ∀ [PathConnectedSpace X] [Nonempty (Reps.ofFamily hγ n S hS).Label]
        (dec : ∀ (a : G) (A : γ.GCentre),
          (Crossing.structure' hγ.anchor fun g A =>
              Crossing.ofAnchor (hγ.anchor g) A).grading.component a A →
            ColourSplit (Reps.ofFamily hγ n S hS) a A)
        (P : Filling (Crossing.structure' hγ.anchor fun g A =>
          Crossing.ofAnchor (hγ.anchor g) A) T.fundamentalGroupEquiv),
        IsEmpty P.surface.M → ConnectedSpace P.bare.W →
        ∀ (E : ExteriorSystem (graphRim hγ (Reps.ofFamily hγ n S hS) dec P))
          (c : E.mark.Col T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS))
          (Q : SurgeryPresentation P) (N : G → ℕ) (Rep : ∀ a, Fin (N a) → γ.GCentre)
          (hR : ∀ a, (Crossing.structure' hγ.anchor fun g A =>
              Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSimples k a (Rep a)),
          E.vector c = Q.value (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) N Rep
            fun a => (hR a).mem) :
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
  classical
  refine comparison_of_kernel x T γ hγ n S hS hdim ?_
  have : PathConnectedSpace X := T.isEilenbergMacLaneOne.1
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  intro L U
  set R := Reps.ofFamily hγ n S hS
  have hc : PivotalCategoryB.categoryDim k (R.S 1) =
      ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 := R.categoryDim_eq_sum 1
  have hc0 : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := hc ▸ hdim
  have : Nonempty R.Label := by
    by_contra h
    exact hdim (Finset.sum_eq_zero fun i _ => absurd ⟨⟨1, i⟩⟩ h)
  obtain ⟨dec, hspan⟩ := hspan
  have hrim := isNaturalRim_graphRim hγ R dec (φ := T.fundamentalGroupEquiv)
  exact hasRelatedVectors_of_rim L U hrim (nonempty_exteriorSystem_graphRim hγ R dec)
    (hspan L U) (RimRelated.glue hγ hS hrim hc0 L U) (RimRelated.union hrim hγ hc0 L U)
    (RimRelated.split hrim hγ hc0 L U) fun P h hP =>
      ⟨nonempty_surgeryPresentation P h hP, hvalue dec P h hP⟩

end FurtherProofs.HQFTComparison

end
