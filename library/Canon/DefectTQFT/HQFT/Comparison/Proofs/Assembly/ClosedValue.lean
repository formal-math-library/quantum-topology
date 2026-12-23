/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedReduction
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.CollarInner
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.CutValue

/-!
# The closed value of an exterior system

Without a surface the vector of an exterior system of a presented filling is the surgery formula:
the collars of the coupons carry the factors of the rim to those on the squeezed book, whose sum is
the trace of the braid word and the coupons.

## Main results

* `FurtherProofs.HQFTComparison.vector_eq_value`: the value.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem HQFT HQFT.StateSum
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT (PathDegree colourDeg cellWeight stateSet)
open DefectTQFT.SurgeryHQFT.OpenBook (CutBook pageFront pageBack IsRowLabelledAt)
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open scoped Manifold Classical
attribute [local instance] FieldTheoryResults.CutExterior.Layout.t2Space_openBook
  FieldTheoryResults.CutExterior.Layout.t2Space_rectsBook

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  [HasFiniteBiproducts C] [IsAlgClosed k]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ} [Nonempty R.Label]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.component a A → ColourSplit R a A}
  {P : Filling (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A) φ}

/-- **The closed value**: without a surface the vector of an exterior system is the surgery
formula of every presentation. -/
theorem vector_eq_value (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (E : ExteriorSystem (graphRim hγ R dec P)) (hM : IsEmpty P.surface.M) (c : E.mark.Col φ R)
    (Q : SurgeryPresentation P) (N : G → ℕ) (Rep : ∀ a, Fin (N a) → γ.GCentre)
    (hR : ∀ a, (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSimples k a (Rep a)) :
    letI := Grading.GCentre.rightRigid γ
    letI := Grading.GCentre.pivotal γ
    E.vector c = Q.value (PivotalCategoryB.categoryDim k (R.S 1)) N Rep fun a => (hR a).mem := by
  classical
  let _ := Grading.GCentre.rightRigid γ
  let _ := Grading.GCentre.pivotal γ
  obtain ⟨ρ, hfront, hback, hdeg, hvec⟩ := exists_vector_eq_cutSum E hM hc Q c
  obtain ⟨F₁, h₁⟩ := exists_collar_innerFactor hγ R dec Q hc ρ fun c => (hdeg c).1
  obtain ⟨F₂, h₂⟩ := exists_cutValue (dec := dec) hc Q ρ hfront hback N Rep hR
  let U := F₁ ∪ F₂ ∪ (Finset.univ.biUnion fun κ : Choices hγ R dec P => Finset.univ.biUnion
    fun a =>
    {(upperAt hγ R dec P κ a).1, (lowerAt hγ R dec P κ a).1})
  let F := U ∪ U.image (·⁻¹)
  have hinv : ∀ g ∈ F, g⁻¹ ∈ F := fun g hg => by
    rcases Finset.mem_union.1 hg with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    · obtain ⟨g', hg', rfl⟩ := Finset.mem_image.1 h
      rw [inv_inv]
      exact Finset.mem_union_left _ hg'
  have hU : U ⊆ F := Finset.subset_union_left
  have hF : ∀ (κ : Choices hγ R dec P) a,
      (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F := fun κ a => by
    constructor <;>
    · refine hU (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨κ, Finset.mem_univ _,
        Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, ?_⟩⟩))
      simp
  rw [hvec (fun κ χ s c => innerFactor hγ R dec Q κ F (hF κ) χ s c)
    (h₁ F ((Finset.subset_union_left.trans Finset.subset_union_left).trans hU) hinv · (hF _))]
  exact h₂ F ((Finset.subset_union_right.trans Finset.subset_union_left).trans hU) hinv hF

end FurtherProofs.HQFTComparison

end
