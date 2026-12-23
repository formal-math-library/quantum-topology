/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Centre.Theory
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.UnitDecoration

/-!
# Presentations without link components have one value

The theory of the centre gives a filling coloured by products with the units the formula times the
inverse rank, whatever the presentation without link components, and the rank is not zero.

## Main results

* `ShortProofs.SurgeryHQFT.value_eq_of_components_zero`
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {x : X} {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsIdempotentComplete C] {S : BraidedGCrossed k G C}

/-- **The value of a closed connected filling is the same by all presentations without link
components.** -/
theorem value_eq_of_components_zero (hS : S.IsGModular) (T : PointedEilenbergMacLaneOne G X x)
    {D : k} (hD : IsNeutralRank S D) {P : Filling S T.fundamentalGroupEquiv}
    (h : IsEmpty P.surface.M) (hP : ConnectedSpace P.bare.W) (Q Q' : SurgeryPresentation P)
    (hQ : Q.components = 0) (hQ' : Q'.components = 0) {N : G → ℕ} {R : ∀ g, Fin (N g) → C}
    (hR : ∀ g, S.grading.IsRepresentativeSimples k g (R g)) :
    Q.value D N R (fun g => (hR g).mem) = Q'.value D N R fun g => (hR g).mem := by
  let _ := Grading.GCentre.rightRigid S.grading
  let _ := Grading.GCentre.pivotal S.grading
  obtain ⟨H, -, -, -, -, v, -, -, -, hv⟩ := exists_centreTheory hS T hD
  have key : ∀ Q₀ : SurgeryPresentation P, Q₀.components = 0 →
      H.unitIso _ h (v (prodFilling hS.1.anchor
        (fun g A => Grading.Crossing.ofAnchor (hS.1.anchor g) A) P (unitDecoration P))) =
        Q₀.value D N R (fun g => (hR g).mem) * D⁻¹ := fun Q₀ hQ₀ => by
    rw [value_centre_toProd hS (fun P h hP => (hv P h hP).2) rfl (unitDecoration P) Q₀ h hP hR
      (hR 1), revValue_unitDecoration hS.1.unit_end Q₀ hQ₀]
  have hne : D ≠ 0 := fun h0 => (GModular.sum_mul_sum_curl hS (hR 1)).2 (by
    rw [← (isNeutralRank_iff_sum_sq ‹IsSpherical C› S D).1 hD _ _ (hR 1), h0]
    simp)
  exact mul_right_cancel₀ (inv_ne_zero hne) ((key Q hQ).symm.trans (key Q' hQ'))

end ShortProofs.SurgeryHQFT

end
