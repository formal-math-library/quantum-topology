/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.Scalar
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Filling
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Span.Pairing

/-!
# The intertwiners of a decorated system

A decorated system whose closed connected values factor by the surgery formula and whose first
entries span gives intertwiners that keep fillings, have the surgery values and do not all vanish.

## Main results

* `ShortProofs.SurgeryHQFT.IsDecoratedSystem.exists_keepsFillings`: the intertwiners.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open scoped TensorProduct

universe w w' v' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] [PivotalCategoryB C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {V H : ExtendedHQFT X x k}
  {b : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → V.space R.surface}
  {a : ∀ R : ExtendedFilling S φ, NeutralDecoration R.toFilling → H.space R.surface} {D : k}

/-- **The intertwiners of a decorated system.** -/
theorem IsDecoratedSystem.exists_keepsFillings [PathConnectedSpace X]
    (hsys : IsDecoratedSystem b a) (hG : ∀ g, ∃ (N : ℕ) (R : Fin N → C),
      S.grading.IsRepresentativeSimples k g R)
    (hfst : ∀ P, Submodule.span k (Prod.fst '' relatedPairs b a P) = ⊤)
    (hclosed : ∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
      ConnectedSpace P.toFilling.bare.W →
      ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ g, Fin (N g) → C)
        (hR : ∀ g, S.grading.IsRepresentativeSimples k g (R g)),
        ∀ r ∈ relatedPairs b a P, H.unitIso P.surface h r.2 =
          P.presentedValue Q D N R (fun g => (hR g).mem) * V.unitIso P.surface h r.1)
    (hne : ∃ (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M),
      ConnectedSpace Z.toFilling.bare.W ∧
        ∃ r ∈ relatedPairs b a Z, H.unitIso Z.surface h r.2 ≠ 0) :
    ∃ Φ : ∀ P : ExtendedFilling S φ, V.space P.surface →ₗ[k] H.space P.surface,
      (∀ P, ∀ r ∈ relatedPairs b a P, Φ P r.1 = r.2) ∧ KeepsFillings Φ ∧
      (∀ (P : ExtendedFilling S φ) (h : IsEmpty P.surface.toXManifold.M),
        ConnectedSpace P.toFilling.bare.W →
        ∀ (Q : SurgeryPresentation P.toFilling) (N : G → ℕ) (R : ∀ g, Fin (N g) → C)
          (hR : ∀ g, S.grading.IsRepresentativeSimples k g (R g)) (y : V.space P.surface),
          H.unitIso P.surface h (Φ P y) =
            P.presentedValue Q D N R (fun g => (hR g).mem) * V.unitIso P.surface h y) ∧
      ∃ P : ExtendedFilling S φ, IsEmpty P.surface.toXManifold.M ∧ Φ P ≠ 0 := by
  choose N R hR using hG
  have hconn : ∀ (Z : ExtendedFilling S φ) (h : IsEmpty Z.surface.toXManifold.M),
      ConnectedSpace Z.toFilling.bare.W → ∃ c : k, ∀ r ∈ relatedPairs b a Z,
        H.unitIso Z.surface h r.2 = c * V.unitIso Z.surface h r.1 := fun Z h hc => by
    obtain ⟨Q⟩ := nonempty_surgeryPresentation Z.toFilling h hc
    exact ⟨_, hclosed Z h hc Q N R hR⟩
  have hP := hsys.isPairSystem hconn hne hfst
  refine ⟨hP.intertwiner, fun P r hr => hP.intertwiner_apply hr, ⟨fun _ _ _ _ _ h y =>
      hP.intertwiner_glue h y, hP.intertwiner_union, hP.span_intertwiner_eq_top⟩,
    fun P h hc Q N R hR y => hP.unitIso_intertwiner h _ (hclosed P h hc Q N R hR) y, ?_⟩
  obtain ⟨Z, h, -, r, hr, hr0⟩ := hne
  exact ⟨Z, h, fun h0 => hr0 (by rw [← hP.intertwiner_apply hr, h0]; simp)⟩

end ShortProofs.SurgeryHQFT

end
