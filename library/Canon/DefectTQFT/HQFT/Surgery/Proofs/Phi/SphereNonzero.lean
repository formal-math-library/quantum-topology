/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.SphereValue
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Unique

/-!
# The decorated sphere has a nonzero vector

The sphere with the empty graph, coloured by products with the units, has in the theory of the
centre the formula of the sphere times the inverse rank, so the product vectors of closed connected
fillings do not all vanish.

## Main results

* `ShortProofs.SurgeryHQFT.exists_closed_unitIso_vector_ne_zero`: the nonzero vector.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]

variable [IsAlgClosed k] [IsSpherical C] [IsIdempotentComplete C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- **A closed connected filling with a decoration of nonzero value**: the sphere with the empty
graph and the units, in every theory of the centre with the closed values. -/
theorem exists_closed_unitIso_vector_ne_zero (hS : S.IsGModular) {D : k} (hD : IsNeutralRank S D) :
    letI := Grading.GCentre.rightRigid S.grading
    letI := Grading.GCentre.pivotal S.grading
    ∃ (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M),
      ConnectedSpace Z.toFilling.bare.W ∧ Z.weight = 0 ∧
      ∃ A : NeutralDecoration Z.toFilling, ∀ (H : HQFT.{0} X x 2 k)
        (v : ∀ P : Filling (centreCrossed hS) φ, H.space P.surface),
        (∀ (P : Filling (centreCrossed hS) φ) (h : IsEmpty P.surface.M), ConnectedSpace P.bare.W →
          ∀ (Q : SurgeryPresentation P) (N : G → ℕ) (R : ∀ a, Fin (N a) → S.grading.GCentre)
            (hR : ∀ a, (centreCrossed hS).grading.IsRepresentativeSimples k a (R a)),
            H.unitIso P.surface h (v P) = Q.value (D * D) N R fun a => (hR a).mem) →
        H.unitIso _ h (v (prodFilling hS.1.anchor
          (fun g B => Grading.Crossing.ofAnchor (hS.1.anchor g) B) Z.toFilling A)) ≠ 0 := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  have hI := hS.1.isRepresentativeSimples
  refine ⟨sphereFilling S φ, inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M),
    connectedSpace_sphereCobordism PUnit.unit.{1}, rfl, unitDecoration _, fun H v hv => ?_⟩
  refine ne_of_eq_of_ne ((value_centre_toProd hS hv rfl (unitDecoration _)
    (emptyPresentation S φ) (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
    (connectedSpace_sphereCobordism PUnit.unit.{1}) hI (hI 1)).trans rfl) ?_
  rw [revValue_unitDecoration hS.1.unit_end _ rfl]
  exact mul_ne_zero (right_ne_zero_of_mul
    (presentedValue_sphereFilling_ne_zero hS hD _ _ fun g => (hI g).mem))
    (inv_ne_zero (neutralRank_ne_zero hS hD))

end ShortProofs.SurgeryHQFT

end
