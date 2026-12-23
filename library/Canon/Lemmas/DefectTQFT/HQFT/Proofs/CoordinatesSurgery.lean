/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedValue
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Comparison
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.SpanPositive

/-!
# A theory with state sum coordinates is the surgery theory of the `G`-centre

A theory with coordinates on the colourings of marks is isomorphic to the theory of marks and
fillings, in which the fillings of the `G`-centre have related vectors.

## Main results

* `DefectTQFT.MarkCoordinates.isSurgeryHQFT`: it is the surgery theory of the `G`-centre.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum FieldTheoryResults.SurgeryHQFT
open TensorCat.Grading DefectTQFT.SurgeryHQFT
open FurtherProofs.HQFTComparison hiding IsSurgeryHQFT

universe w w' v' v u

noncomputable section

namespace DefectTQFT.MarkCoordinates

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} (T : PointedEilenbergMacLaneOne G X x) {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  {hS : ∀ a, γ.IsRepresentativeSimples k a (S a)} {H : HQFT.{0} X x 2 k}

/-- **A theory with coordinates on the colourings of marks is the surgery theory of the
`G`-centre.** -/
theorem isSurgeryHQFT
    (Co : MarkCoordinates T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS) H)
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    IsSurgeryHQFT (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A)
      (∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2) T.fundamentalGroupEquiv H := by
  classical
  have := hγ.hasFiniteBiproducts
  have : PathConnectedSpace X := T.isEilenbergMacLaneOne.1
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  have : IsSpherical C := (inferInstance : IsAdditiveSpherical k C).toIsSpherical
  have hdim' : ∀ (m : ℕ) (I : Fin m → C), γ.IsRepresentativeSimples k 1 I →
      ∑ i, StateSum.sphericalTrace k (I i) (𝟙 _) ^ 2 ≠ 0 := fun m I hI =>
    sum_sphericalTrace_sq_eq (hS 1) hI ▸ hdim
  let R := Reps.ofFamily hγ n S hS
  let L := transportLaws_ofFamily.{0} T.fundamentalGroupEquiv hγ n S hS hdim'
  let U := unionLaws.{0} T.fundamentalGroupEquiv R
  have hc : PivotalCategoryB.categoryDim k (R.S 1) =
      ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 := R.categoryDim_eq_sum 1
  have hc0 : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := hc ▸ hdim
  have : Nonempty R.Label := by
    by_contra h
    exact hdim (Finset.sum_eq_zero fun i _ => absurd ⟨⟨1, i⟩⟩ h)
  obtain ⟨dec, hspan⟩ := exists_dec_span_rimRelated x T γ hγ n S hS hdim
  have hrim := isNaturalRim_graphRim hγ R dec (φ := T.fundamentalGroupEquiv)
  obtain ⟨f, hf⟩ := Co.exists_hom_kernel L U
  have key := (hasRelatedVectors_of_rim L U hrim (nonempty_exteriorSystem_graphRim hγ R dec)
    (hspan L U) (RimRelated.glue hγ hS hrim hc0 L U) (RimRelated.union hrim hγ hc0 L U)
    (RimRelated.split hrim hγ hc0 L U) fun P h hP => ⟨nonempty_surgeryPresentation P h hP,
      fun E c Q N Rep hR => vector_eq_value hc0 E h c Q N Rep hR⟩).comap f hf
  rw [hc] at key
  have hd := hdim
  simp only [StateSum.sphericalTrace_id] at hd key ⊢
  exact key.isSurgeryHQFT T.isEilenbergMacLaneOne (isGModular_gCentre hγ (hS 1) hd _)
    (isNeutralRank_gCentre hγ (hS 1) hd _ fun _ _ => Iff.rfl) fun N I hI =>
      ⟨neutralGaussSum_gCentre hγ (hS 1) hd _ hI true,
        neutralGaussSum_gCentre hγ (hS 1) hd _ hI false⟩

end DefectTQFT.MarkCoordinates

end
