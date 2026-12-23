/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.NeutralValue
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Relation
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Vectors
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Unique

/-!
# The closed values of related vectors

If every refinement of a closed connected filling has a presentation with the signature and value
of a given one of the filling, then on related vectors the theory of the centre is the surgery
formula times the theory of the reversed neutral component, the two anomalies being inverse.

## Main results

* `ShortProofs.SurgeryHQFT.unitIso_eq_of_mem_relatedPairs`: the closed values.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open DefectTQFT.GModular (neutralBraided)
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

noncomputable section

universe w' v' v u

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsIdempotentComplete C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **The closed values of related vectors**: the centre gives the surgery formula times the value
of the reversed neutral component. -/
theorem unitIso_eq_of_mem_relatedPairs (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI : RigidCategory (RevNeutral S) := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    ∀ (Z : RTTheory k (RevBraided.twist (pivotalTwist (S.grading.component 1).FullSubcategory
        pivotalIso pivotalIso_naturality)) D)
      (hfin : ∀ T : DecoratedSurface (RevNeutral S), T.marks = ∅ → Module.Finite k (Z.obj T))
      (H : HQFT.{0} X x 2 k) (v : ∀ P : Filling (centreCrossed hS) φ, H.space P.surface)
      (_ : ∀ (P : Filling (centreCrossed hS) φ) (h : IsEmpty P.surface.M),
        ConnectedSpace P.bare.W →
        ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → S.grading.GCentre)
          (hR : ∀ a, (centreCrossed hS).grading.IsRepresentativeSimples k a (R a)),
          H.unitIso P.surface h (v P) = Q.value (D * D) N R fun a => (hR a).mem)
      (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M)
      (_ : ConnectedSpace P.toFilling.bare.W) (Q : SurgeryPresentation P.toFilling) (N : G → ℕ)
      (R : ∀ a, Fin (N a) → C) (hR : ∀ a, S.grading.IsRepresentativeSimples k a (R a))
      (_ : ∀ ρ : Refinement P.toFilling, ∃ Qu : SurgeryPresentation ρ.toFilling,
        DefectTQFT.linkSignature Qu = DefectTQFT.linkSignature Q ∧
          Qu.value D N R (fun a => (hR a).mem) = Q.value D N R fun a => (hR a).mem),
      ∀ r ∈ relatedPairs (neutralVector (X := X) (φ := φ) Z.isGraphTQFT.1 hfin)
        (productVector hS.1.anchor (fun g A => Grading.Crossing.ofAnchor (hS.1.anchor g) A) v) P,
        (ExtendedHQFT.ofHQFT H).unitIso P.surface h r.2 =
          P.presentedValue Q D N R (fun a => (hR a).mem) *
            (rtExtended X x Z.isGraphTQFT.1 hfin).unitIso P.surface h r.1 := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ : RigidCategory (RevNeutral S) := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  intro Z hfin H v hv P h hc Q N R hR hK r hr
  obtain ⟨ρ, A, rfl⟩ := hr
  obtain ⟨Qu, hσ, hval⟩ := hK ρ
  rw [unitIso_act _ ρ.surfaceIso h h, unitIso_act _ ρ.surfaceIso h h,
    productVector_closed hS hv rfl ρ.toExtended A Qu h hc hR (hR 1),
    unitIso_neutralVector hS hD (hR 1) Z hfin ρ.toExtended A Qu h hc, hval, hσ,
    ExtendedFilling.presentedValue]
  have key : ∀ (a b q r : k) (n : ℤ), a ≠ 0 → b = a⁻¹ → q * r = a ^ n * q * (b ^ n * r) := by
    rintro a b q r n ha rfl
    rw [mul_mul_mul_comm, ← mul_zpow, mul_inv_cancel₀ ha, one_zpow, one_mul]
  refine key _ _ _ _ _ (div_ne_zero (neutralRank_ne_zero hS hD) ?_)
    (div_neutralGaussSum hS hD (hR 1))
  exact right_ne_zero_of_mul (ne_of_eq_of_ne (GModular.sum_mul_sum_curl hS (hR 1)).1
    (GModular.sum_mul_sum_curl hS (hR 1)).2)

end ShortProofs.SurgeryHQFT

end
