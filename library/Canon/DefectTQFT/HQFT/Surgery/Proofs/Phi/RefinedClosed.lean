/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.BridgedValue
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Phi.PresentationRefinement
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.Filling
import Canon.DefectTQFT.Proofs.RT.Surgery.GraphValue

/-!
# Refined closed fillings over the point

The vector of a closed connected filling over the point is the same number by every surgery
presentation.  So presentations without link components have one value, and a refinement, which
has a presentation of the same signature and value, has the vector of the refined filling.

## Main results

* `ShortProofs.SurgeryHQFT.value_eq_of_components_zero_overPUnit`: one value.
* `ShortProofs.SurgeryHQFT.unitIso_bridgedVector_refinement`: one refinement, from presentations.
* `ShortProofs.SurgeryHQFT.unitIso_bridgedVector_refinement_eq`: every refinement.
-/

open CategoryTheory MonoidalCategory TensorCat DGGPR HQFT DefectTQFT FieldTheoryResults.SurgeryHQFT
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

noncomputable section

universe v

namespace ShortProofs.SurgeryHQFT

variable {k : Type v} [Field k] [IsAlgClosed k] {A : Type (v + 1)} [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [BraidedCategory A] [RigidCategory A] [PivotalCategoryB A] [IsSpherical A] {D : k}
  {θ : 𝟭 A ≅ 𝟭 A} (Z : RTTheory k θ D)
  (hfin : ∀ T : DecoratedSurface A, T.marks = ∅ → Module.Finite k (Z.obj T))
  (hθ : θ = pivotalTwist A pivotalIso pivotalIso_naturality) (hmod : IsModular k θ)
  (hD : D ^ 2 = premodularDim k θ)
  (N : PUnit.{1} → ℕ) (R : ∀ a, Fin (N a) → A)
  (hR : ∀ a i, (BraidedGCrossed.overPUnit k A).grading.component a (R a i))
  (e : Fin (N 1) ≃ TensorCat.SimpleClass A) (he : ∀ i, Nonempty (R 1 i ≅ (e i).out))

include Z hfin hθ hmod hD e he in
/-- **Presentations without link components have one value** over the point. -/
theorem value_eq_of_components_zero_overPUnit
    {P : Filling (BraidedGCrossed.overPUnit k A) pointConcat} (h : IsEmpty P.surface.M)
    (hc : ConnectedSpace P.bare.W) (Q Q' : SurgeryPresentation P) (hQ : Q.components = 0)
    (hQ' : Q'.components = 0) : Q.value D N R hR = Q'.value D N R hR := by
  have : IsEmpty (toClosedSurface P.surface).carrier := h
  let P₀ : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat :=
    ⟨P, ⊥, BordismB.ClosedOrientedManifold.isLagrangian_of_isEmpty _ _, 0⟩
  have hσ : ∀ Q₀ : SurgeryPresentation P, Q₀.components = 0 → linkSignature Q₀ = 0 :=
    fun Q₀ h₀ => by
      have : IsEmpty (Fin Q₀.components) := by rw [h₀]; exact Fin.isEmpty
      exact Matrix.signature_of_isEmpty _
  have h₁ := unitIso_bridgedVector Z hfin hθ hmod hD P₀ h hc Q N R hR e he
  have h₂ := unitIso_bridgedVector Z hfin hθ hmod hD P₀ h hc Q' N R hR e he
  rw [hσ Q hQ] at h₁
  rw [hσ Q' hQ'] at h₂
  obtain ⟨d⟩ := RT.nonempty_surgeryData k hmod
  exact mul_left_cancel₀ (zpow_ne_zero _ (div_ne_zero (d.ne_zero hD)
    (right_ne_zero_of_mul (d.hd.trans_ne d.hd0)))) (h₁.symm.trans h₂)

include hθ hmod hD e he in
/-- **A refinement of a closed connected filling over the point has the vector of the filling**,
when it has a presentation with the signature and the value of a given one. -/
theorem unitIso_bridgedVector_refinement
    (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (h : IsEmpty P.surface.toXManifold.M) (hc : ConnectedSpace P.toFilling.bare.W)
    (ρ : Refinement P.toFilling)
    (hK : ∀ Q : SurgeryPresentation P.toFilling, ∃ Qu : SurgeryPresentation ρ.toFilling,
      linkSignature Qu = linkSignature Q ∧ Qu.value D N R hR = Q.value D N R hR) :
    (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).unitIso P.surface h
        ((rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).act ρ.surfaceIso
          (bridgedVector Z.isGraphTQFT.1 hfin ρ.toExtended)) =
      (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).unitIso P.surface h
        (bridgedVector Z.isGraphTQFT.1 hfin P) := by
  obtain ⟨Q⟩ := nonempty_surgeryPresentation P.toFilling h hc
  obtain ⟨Qu, hσ, hv⟩ := hK Q
  rw [unitIso_act _ ρ.surfaceIso h h,
    unitIso_bridgedVector Z hfin hθ hmod hD ρ.toExtended h hc Qu N R hR e he,
    unitIso_bridgedVector Z hfin hθ hmod hD P h hc Q N R hR e he, hσ, hv]

include hθ hmod hD in
omit N R hR e he in
/-- **Refinements of closed connected fillings over the point keep their vectors** in every
theory of a modular category. -/
theorem unitIso_bridgedVector_refinement_eq
    (P : ExtendedFilling (BraidedGCrossed.overPUnit k A) pointConcat)
    (h : IsEmpty P.surface.toXManifold.M) (hc : ConnectedSpace P.toFilling.bare.W)
    (ρ : Refinement P.toFilling) :
    (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).unitIso P.surface h
        ((rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).act ρ.surfaceIso
          (bridgedVector Z.isGraphTQFT.1 hfin ρ.toExtended)) =
      (rtExtended PUnit.{1} PUnit.unit Z.isGraphTQFT.1 hfin).unitIso P.surface h
        (bridgedVector Z.isGraphTQFT.1 hfin P) := by
  classical
  have : Finite (TensorCat.SimpleClass A) := hmod.2.1
  let _ : Fintype (TensorCat.SimpleClass A) := Fintype.ofFinite _
  let e := (Fintype.equivFin (TensorCat.SimpleClass A)).symm
  obtain ⟨d⟩ := RT.nonempty_surgeryData k hmod
  have hR : ∀ (a : PUnit.{1}) (i : Fin (Fintype.card (TensorCat.SimpleClass A))),
      (BraidedGCrossed.overPUnit k A).grading.component a ((e i).out) := fun _ _ => Or.inl rfl
  exact unitIso_bridgedVector_refinement Z hfin hθ hmod hD _ (fun _ i => (e i).out) hR e
    (fun i => ⟨Iso.refl _⟩) P h hc ρ fun Q =>
    exists_presentation_refinement (d.ne_zero hD) hR (fun _ h₁ hc₁ =>
      value_eq_of_components_zero_overPUnit Z hfin hθ hmod hD _
      (fun _ i => (e i).out) hR e (fun i => ⟨Iso.refl _⟩) h₁ hc₁) h Q ρ

end ShortProofs.SurgeryHQFT

end
