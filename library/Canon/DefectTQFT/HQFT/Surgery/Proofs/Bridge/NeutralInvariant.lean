/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralFilling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.RevNeutral
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Closed.Value
import Canon.Lemmas.TensorCat.PivotalTwistTrace

/-!
# The invariant of a neutral filling

The twist of the reversed neutral component is the twist of its pivotal structure.  Hence the
graph invariant of a presented filling coloured there is the presented value times the power of
the inverse anomaly by the weight less the signature.

## Main results

* `ShortProofs.SurgeryHQFT.pivotalTwist_revBraided`: the twist of the reverse.
* `ShortProofs.SurgeryHQFT.isGraphInvariant_revNeutral`: the invariant.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.GModular RibbonGraphB
open FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

section Reverse

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]
  [RightRigidCategory M] [hM : PivotalCategoryB M]

/-- For a ribbon pivotal twist, the twist of the pivotal structure of the reverse is the inverse
twist. -/
theorem pivotalTwist_revBraided
    (hθ : IsRibbon (pivotalTwist M pivotalIso pivotalIso_naturality)) :
    letI : PivotalCategoryB (RevBraided M) := hM
    pivotalTwist (RevBraided M) pivotalIso pivotalIso_naturality =
      RevBraided.twist (pivotalTwist M pivotalIso pivotalIso_naturality) := by
  let _ : PivotalCategoryB (RevBraided M) := hM
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  refine (cancel_mono (drinfeldMorphism (C := RevBraided M) X)).1 ?_
  refine Eq.trans ?_ (hθ.app_comp_rightDualLoop X)
  have h : (pivotalTwist M pivotalIso pivotalIso_naturality).hom.app X ≫
      drinfeldMorphism (C := M) X = (hM.pivotalIso X).hom :=
    (Category.assoc _ _ _).trans
      ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))
  refine Eq.trans ?_ h.symm
  exact (Category.assoc _ _ _).trans
    ((congrArg _ (Iso.inv_hom_id _)).trans (Category.comp_id _))

end Reverse

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* PUnit.{1}}
  {P : Filling (revNeutralCrossed S) φ} (Q : SurgeryPresentation P)

/-- **The invariant of a presented neutral filling**: the presented value times the power of the
inverse anomaly by the weight less the signature of the link. -/
theorem isGraphInvariant_revNeutral (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) {N : ℕ}
    {I : Fin N → C} (hI : S.grading.IsRepresentativeSimples k 1 I) (n : ℤ) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI : RigidCategory (RevNeutral S) := S.grading.componentRigid
    letI : PivotalCategoryB (RevNeutral S) :=
      (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ T : InManifold (RevNeutral S) P.bare.orientation.toOrientation,
      T.figure = (fillingColours P).figure →
      ReshetikhinTuraev.IsGraphInvariant k (RevBraided.twist (pivotalTwist
        (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)) D T n
        ((D / neutralGaussSum S I hI.mem true) ^ (n - DefectTQFT.linkSignature Q) *
          Q.value D (fun _ => N) (fun _ i => (⟨I i, hI.mem i⟩ : RevNeutral S))
            (fun _ _ => Or.inl rfl)) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ : RigidCategory (RevNeutral S) := S.grading.componentRigid
  let _ : PivotalCategoryB (RevNeutral S) :=
    (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  -- the same pivotal structure, read at the duals of the rigid structure
  let _ : @PivotalCategoryB (RevNeutral S) _ _ RigidCategory.toRightRigidCategory :=
    (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have := hS.2.1
  have hsph : IsSpherical (S.grading.component 1).FullSubcategory :=
    (S.grading.component 1).isSpherical_fullSubcategory fun _ h => S.grading.rightDual_mem h
  have : @IsSpherical (RevNeutral S) _ _ RigidCategory.toRightRigidCategory _ := ⟨fun f => hsph.leftTrace_eq_rightTrace f⟩
  intro T hT
  have ht : pivotalTwist (RevNeutral S) pivotalIso pivotalIso_naturality =
      RevBraided.twist (pivotalTwist (S.grading.component 1).FullSubcategory pivotalIso
        pivotalIso_naturality) := pivotalTwist_revBraided (M := (S.grading.component 1).FullSubcategory)
        (isModular_neutral hS).1.2
  obtain ⟨-, e, he⟩ := exists_equiv_simpleClass_neutral S hI
  rw [← gaussSum_revNeutral hS hI, ← ht]
  refine isGraphInvariant_presentation (A := RevNeutral S) Q ?_ ?_ T hT n (fun _ => N)
    (fun _ i => (⟨I i, hI.mem i⟩ : RevNeutral S)) (fun _ _ => Or.inl rfl) e he
  · exact (congrArg (fun θ => IsModular k θ) ht).mpr (isModular_revNeutral hS)
  · exact (premodularDim_revNeutral hS hD).trans
      (congrArg (fun θ => premodularDim k θ) ht).symm

end ShortProofs.SurgeryHQFT

end
