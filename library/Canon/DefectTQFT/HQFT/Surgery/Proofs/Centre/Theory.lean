/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Glue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.RimCriterion
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Split
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpanPositive
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Filling
import Canon.Lemmas.DefectTQFT.GModular.Anomaly
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.Proofs.Rank

/-!
# The surgery theory of the `G`-centre of a modular crossed category

A modular crossed category is a spherical fusion graded category, so the crossed structure of its
`G`-centre by the anchors has a surgery HQFT with rank the square of a rank of the category.

## Main definitions

* `ShortProofs.SurgeryHQFT.centreCrossed`: the crossed structure of the centre.

## Main results

* `ShortProofs.SurgeryHQFT.exists_centreTheory`: its surgery theory.
* `ShortProofs.SurgeryHQFT.value_centre_toProd`: the formula of a filling coloured by products.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison
open CategoryTheory.PivotalCategoryB (scalarDim)
open TensorCat.Grading (Crossing)

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsIdempotentComplete C] {S : BraidedGCrossed k G C}
  (hS : S.IsGModular)

/-- The crossed structure of the `G`-centre by the anchors of the category. -/
abbrev centreCrossed : BraidedGCrossed k G S.grading.GCentre :=
  Crossing.structure' hS.1.anchor fun g A => Crossing.ofAnchor (hS.1.anchor g) A

include hS in
/-- **The surgery theory of the `G`-centre** of a modular crossed category. -/
theorem exists_centreTheory (T : PointedEilenbergMacLaneOne G X x) {D : k}
    (hD : IsNeutralRank S D) :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    ∃ H : HQFT.{0} X x 2 k,
      IsSurgeryHQFT (centreCrossed hS) (D * D) T.fundamentalGroupEquiv H := by
  classical
  have : IsAdditiveSpherical k C :=
    { algebraMap_bijective := hS.1.unit_end
      finite_hom := fun A B => hS.1.finite_hom A B }
  have : PathConnectedSpace X := T.isEilenbergMacLaneOne.1
  have := hS.1.hasFiniteBiproducts
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  have hI := hS.1.isRepresentativeSimples
  have hDsum := (isNeutralRank_iff_sum_sq ‹IsSpherical C› S D).1 hD _ _ (hI 1)
  have hne : ∑ i, scalarDim k (hS.1.simples 1 i) ^ 2 ≠ 0 := (GModular.sum_mul_sum_curl hS (hI 1)).2
  have hc : ∑ i, StateSum.sphericalTrace k (hS.1.simples 1 i) (𝟙 _) ^ 2 = D * D := by
    simp only [StateSum.sphericalTrace_id]
    rw [← hDsum, pow_two]
  have hdim : ∑ i, StateSum.sphericalTrace k (hS.1.simples 1 i) (𝟙 _) ^ 2 ≠ 0 := by
    simpa only [StateSum.sphericalTrace_id] using hne
  set R := Reps.ofFamily hS.1 _ hS.1.simples hI
  have hcat : PivotalCategoryB.categoryDim k (R.S 1) = D * D := (R.categoryDim_eq_sum 1).trans hc
  have hdim' : ∀ (m : ℕ) (I : Fin m → C), S.grading.IsRepresentativeSimples k 1 I →
      ∑ i, StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0 := fun m I hI' =>
    sum_sphericalTrace_sq_eq (hI 1) hI' ▸ hdim
  let L := transportLaws_ofFamily.{0} T.fundamentalGroupEquiv hS.1 _ hS.1.simples hI hdim'
  let U := unionLaws.{0} T.fundamentalGroupEquiv R
  have : Nonempty R.Label := ⟨⟨1, ⟨0, hS.1.rank_pos 1⟩⟩⟩
  have hc0 : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := hcat.trans hc.symm ▸ hdim
  obtain ⟨dec, hspan⟩ := exists_dec_span_rimRelated x T S.grading hS.1 _ hS.1.simples hI hdim
  have hrim := isNaturalRim_graphRim hS.1 R dec (φ := T.fundamentalGroupEquiv)
  have hrel : HasRelatedVectors (centreCrossed hS) (PivotalCategoryB.categoryDim k (R.S 1))
      T.fundamentalGroupEquiv (L.kernel U).theory :=
    hasRelatedVectors_of_rim L U hrim (nonempty_exteriorSystem_graphRim hS.1 R dec) (hspan L U)
      (RimRelated.glue hS.1 hI hrim hc0 L U) (RimRelated.union hrim hS.1 hc0 L U)
      (RimRelated.split hrim hS.1 hc0 L U) fun P h hP =>
        ⟨nonempty_surgeryPresentation P h hP,
          fun E c Q N Rep hR => vector_eq_value hc0 E h c Q N Rep hR⟩
  rw [hcat] at hrel
  refine ⟨_, hrel.isSurgeryHQFT T.isEilenbergMacLaneOne
    (DefectTQFT.SurgeryHQFT.isGModular_gCentre hS.1 (hI 1) hne _)
    (isNeutralRank_mul hS _ _ hD hD) fun M J hJ => ?_⟩
  rw [← pow_two, hDsum]
  exact ⟨DefectTQFT.SurgeryHQFT.neutralGaussSum_gCentre hS.1 (hI 1) hne _ hJ true,
    DefectTQFT.SurgeryHQFT.neutralGaussSum_gCentre hS.1 (hI 1) hne _ hJ false⟩

variable {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ}

include hS in
/-- **The formula of a filling coloured by products**, for every family of simple objects of the
`G`-centre of which the value of a theory does not depend. -/
theorem value_centre_toProd {H : HQFT.{0} X x 2 k} {D D' c : k}
    {v : ∀ P : Filling (centreCrossed hS) φ, H.space P.surface}
    (hv : letI := Grading.GCentre.rightRigid S.grading
      letI := Grading.GCentre.pivotal S.grading
      ∀ (P : Filling (centreCrossed hS) φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
        ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → S.grading.GCentre)
          (hR : ∀ a, (centreCrossed hS).grading.IsRepresentativeSimples k a (R a)),
          H.unitIso P.surface h (v P) = Q.value c N R fun a => (hR a).mem)
    (hc : c = D * D') (A : NeutralDecoration P) (Q : SurgeryPresentation P)
    (h : IsEmpty P.surface.M) (hP : ConnectedSpace P.bare.W) {N : G → ℕ}
    {R : ∀ g, Fin (N g) → C} (hR : ∀ g, S.grading.IsRepresentativeSimples k g (R g)) {N₁ : ℕ}
    {I : Fin N₁ → C} (hI : S.grading.IsRepresentativeSimples k 1 I) :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    H.unitIso _ h
        (v (prodFilling hS.1.anchor (fun g A => Crossing.ofAnchor (hS.1.anchor g) A) P A)) =
      Q.value D N R (fun g => (hR g).mem) * revValue Q A D' I hI.mem := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  obtain ⟨u, hu⟩ := (hR 1).unit_mem rfl
  obtain ⟨u', hu'⟩ := hI.unit_mem rfl
  refine (hv (prodFilling hS.1.anchor (fun g A => Crossing.ofAnchor (hS.1.anchor g) A) P A) h hP
    (SurgeryPresentation.toProd hS.1.anchor _ P A Q) _ _
    fun g => (isRepresentativeSet_prodSimples hS hR hI hu hu').isRepresentativeSimples g).trans ?_
  subst hc
  exact value_toProd_simples hS hR hI _ _ hu hu' Q A D D'

end ShortProofs.SurgeryHQFT

end
