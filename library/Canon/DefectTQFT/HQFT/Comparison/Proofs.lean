/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Statements
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Comparison
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpanPositive
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.OfFillings
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.Unique

/-!
# The comparison of the state sum and surgery HQFTs

* `DefectTQFT.stateSumHQFT_iso_surgeryHQFT_proved`.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

namespace DefectTQFT

/-- **The comparison of the two approaches.**

Route: the properties of the centre are `DefectTQFT.GCentre.isGCentreConstruction`,
`DefectTQFT.SurgeryHQFT.isGModular_gCentre`, `DefectTQFT.SurgeryHQFT.isNeutralRank_gCentre` and
`DefectTQFT.SurgeryHQFT.neutralGaussSum_gCentre`; the state sum theory exists by
`DefectTQFT.exists_isStateSumTheory`; a surgery theory is unique by
`FurtherTheory.GraphHQFT.exists_hom_bijective_of_isSurgeryHQFT`, in place of the non-degeneracy
lemma of the source.  Departures: the state sum is not extended to a graph HQFT and no torus vectors
are used; a surgery theory is not built by surgery: its existence is read off the state sum theory
by the related vectors.  Coloured graphs are read along tracks as fillings
(`FurtherTheory.GraphHQFT.isSurgeryHQFT_of_fillings`).  The exterior of a graph is triangulated with
weighted coupon cells on its rim (`FurtherProofs.HQFTComparison.graphRim`); the vectors of these
systems are related to the fillings (`FurtherProofs.HQFTComparison.hasRelatedVectors_of_rim`).
That they span on connected surfaces (`FurtherProofs.HQFTComparison.exists_dec_span_rimRelated`)
replaces part (a) of the source's proof, and their closed values
(`FurtherProofs.HQFTComparison.vector_eq_value`) part (b); presentations exist by
`FieldTheoryResults.SurgeryHQFT.nonempty_surgeryPresentation`. -/
theorem stateSumHQFT_iso_surgeryHQFT_proved {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'}
    [Group G] {X : Type v'} [TopologicalSpace X] (x : X) (T : PointedEilenbergMacLaneOne G X x)
    {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] (γ : Grading G C)
    (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0) :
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
  have := hγ.hasFiniteBiproducts
  have := T.isEilenbergMacLaneOne.1
  obtain ⟨Z, hr, hp, hforget, hZ, hmod, hrank, hH, ⟨H', hH'⟩, hiso⟩ :=
    FurtherProofs.HQFTComparison.comparison_of_span_of_value x T γ hγ n S hS hdim
      (FurtherProofs.HQFTComparison.exists_dec_span_rimRelated x T γ hγ n S hS hdim) (by
        intro _ _ dec P hM _ E c Q N Rep hR
        have hc : PivotalCategoryB.categoryDim k ((StateSum.Reps.ofFamily hγ n S hS).S 1) =
            ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 :=
          (StateSum.Reps.ofFamily hγ n S hS).categoryDim_eq_sum 1
        rw [← hc]
        exact FurtherProofs.HQFTComparison.vector_eq_value (hc ▸ hdim) E hM c Q N Rep hR)
  have hS' := FurtherTheory.GraphHQFT.isSurgeryHQFT_of_fillings hdim hH'
  refine ⟨Z, hr, hp, hforget, hZ, hmod, hrank, hH, ⟨H', hS'⟩, fun H₁ H₂ h₁ h₂ => ?_⟩
  obtain ⟨f, hf⟩ := hiso H₁ H' h₁ hH'
  obtain ⟨g, hg⟩ := FurtherTheory.GraphHQFT.exists_hom_bijective_of_isSurgeryHQFT hS' h₂
  let F : H₁ ⟶ H₂ := CategoryStruct.comp (Y := H') f g
  exact ⟨F, fun M => (hg M).comp (hf M)⟩

end DefectTQFT
