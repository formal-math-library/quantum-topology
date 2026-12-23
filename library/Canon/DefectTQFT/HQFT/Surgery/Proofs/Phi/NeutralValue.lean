/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Bridge.NeutralInvariant
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedValue
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralPresentation
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralVectors

/-!
# The vector of a closed decorated filling

In a theory of the reversed neutral component the vector of a closed connected decorated filling
is the formula of its second colouring times the inverse anomaly to the weight less the signature.

## Main results

* `ShortProofs.SurgeryHQFT.unitIso_neutralVector`: the value.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

noncomputable section

universe w' v' v u

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {X : Type v'} [TopologicalSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The vector of a closed connected decorated filling**: `δ⁻¹` to the weight less the
signature, times the formula of the second colouring. -/
theorem unitIso_neutralVector (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) {N : ℕ}
    {I : Fin N → C} (hI : S.grading.IsRepresentativeSimples k 1 I) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI : RigidCategory (RevNeutral S) := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ (Z : RTTheory k (RevBraided.twist (pivotalTwist (S.grading.component 1).FullSubcategory
        pivotalIso pivotalIso_naturality)) D)
      (hfin : ∀ T : DecoratedSurface (RevNeutral S), T.marks = ∅ → Module.Finite k (Z.obj T))
      (R : ExtendedFilling S φ) (A : NeutralDecoration R.toFilling)
      (Q : SurgeryPresentation R.toFilling) (h : IsEmpty R.surface.toXManifold.M)
      (_ : ConnectedSpace R.toFilling.bare.W),
      (rtExtended X x Z.isGraphTQFT.1 hfin).unitIso R.surface h
          (neutralVector Z.isGraphTQFT.1 hfin R A) =
        (D / neutralGaussSum S I hI.mem true) ^ (R.weight - DefectTQFT.linkSignature Q) *
          revValue Q A D I hI.mem := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ : RigidCategory (RevNeutral S) := S.grading.componentRigid
  let _ : PivotalCategoryB (RevNeutral S) :=
    (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro Z hfin R A Q h hc
  rw [← value_toNeutral Q A D I hI.mem]
  exact unitIso_bridgedVector_of_isGraphInvariant Z hfin (neutralExtended R A) h hc fun T hT =>
    isGraphInvariant_revNeutral (SurgeryPresentation.toNeutral A Q) hS hD hI R.weight T hT

end ShortProofs.SurgeryHQFT

end
