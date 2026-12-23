/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Weight
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Absorption

/-!
# Morphisms of coupons with given parts between chosen summands

When the splittings of the colours at a coupon that meets every arc are direct sums, any family
of morphisms between the chosen summands is that of one morphism of the coupon.

## Main results

* `FurtherProofs.HQFTComparison.exists_hom_couponHom_eq`: the morphism.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT HQFT.StateSum
open FieldTheoryResults.SurgeryHQFT DefectTQFT DefectTQFT.SurgeryHQFT
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction Pivotal

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

/-- Retractions on both sides cancel. -/
private theorem comp_retract {D : Type*} [Category D] {A A' B B' : D} (a : A ⟶ A') (b : A' ⟶ A)
    (g : A ⟶ B) (c : B ⟶ B') (d : B' ⟶ B) (hab : a ≫ b = 𝟙 A) (hcd : c ≫ d = 𝟙 B) :
    a ≫ (b ≫ g ≫ c) ≫ d = g := by
  simp [reassoc_of% hab, hcd]

/-- A zero on one side absorbs. -/
private theorem comp_retract_zero {D : Type*} [Category D] [HasZeroMorphisms D]
    {A A' A'' B B' B'' : D}
    (a : A ⟶ A') (b : A' ⟶ A'') (g : A'' ⟶ B) (c : B ⟶ B') (d : B' ⟶ B'') (hab : a ≫ b = 0) :
    a ≫ (b ≫ g ≫ c) ≫ d = 0 := by
  simp [reassoc_of% hab]

section Row

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]

variable (Z : BraidedGCrossed k G C) {ι : Type} {V V' : ι → C}

/-- A row of morphisms with a zero at one of its slots is zero. -/
theorem rowMap_eq_zero_of_slot {r : List (G × ι)} {φ : ℕ → ∀ a, V a ⟶ V' a} {p : ℕ}
    (hp : p < r.length) (h : φ p (r[p]).2 = 0) : rowMap Z r φ = 0 := by
  rw [rowMap_congr Z r (ψ := Function.update φ p fun a =>
    ∑ _l ∈ (∅ : Finset PUnit.{1}), (0 : V a ⟶ V' a)) fun i _ => ?_,
    rowMap_update_sum Z ∅ _ r φ p hp, Finset.sum_empty]
  obtain rfl | hip := eq_or_ne i p
  · simpa using h
  · rw [Function.update_of_ne hip]

end Row

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  (dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A)
  (P : Filling (Crossing.structure' hγ.anchor cr) φ)

/-- **One morphism with given parts.** -/
theorem exists_hom_couponHom_eq [Subsingleton (Fin P.graph.coupons)]
    (hid : ∀ a l, (arcSplit hγ R dec P a).q l ≫ (arcSplit hγ R dec P a).p l = 𝟙 _)
    (horth : ∀ a l l', l ≠ l' → (arcSplit hγ R dec P a).q l ≫ (arcSplit hγ R dec P a).p l' = 0)
    (F : Finset G) (hF : ∀ κ : Choices hγ R dec P, ∀ a,
      (upperAt hγ R dec P κ a).1 ∈ F ∧ (lowerAt hγ R dec P κ a).1 ∈ F)
    (f : ∀ (κ : Choices hγ R dec P) (c : Fin P.graph.coupons),
      rowObj (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F (hF κ))
          (P.colouring.inputs c) ⟶
        rowObj (Crossing.structure' hγ.anchor cr) (slitIn hγ R dec P κ F (hF κ))
          (P.colouring.outputs c)) :
    ∃ h : ∀ c, rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour
          (P.colouring.inputs c) ⟶
        rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour (P.colouring.outputs c),
      ∀ (κ : Choices hγ R dec P) c,
        couponHom hγ R dec { P with colouring := { P.colouring with hom := h } } κ F (hF κ) c =
          f κ c := by
  have hself : ∀ (κ : Choices hγ R dec P) (r : List (G × P.graph.Arc)),
      rowMap (Crossing.structure' hγ.anchor cr) r (fun _ a => (arcSplit hγ R dec P a).q (κ a)) ≫
        rowMap (Crossing.structure' hγ.anchor cr) r (fun _ a => (arcSplit hγ R dec P a).p (κ a)) =
      𝟙 _ := fun κ r => by
    rw [rowMap_comp, rowMap_congr _ r (ψ := fun _ a => 𝟙 _) fun _ _ => hid _ _, rowMap_id]
  have hother : ∀ (κ κ' : Choices hγ R dec P) c, κ' ≠ κ →
      rowMap (Crossing.structure' hγ.anchor cr) (P.colouring.inputs c)
          (fun _ a => (arcSplit hγ R dec P a).q (κ a)) ≫
        rowMap (Crossing.structure' hγ.anchor cr) (P.colouring.inputs c)
          (fun _ a => (arcSplit hγ R dec P a).p (κ' a)) = 0 :=
    fun κ κ' c h => by
    obtain ⟨⟨c', j⟩, hj⟩ := Function.ne_iff.1 h
    obtain rfl := Subsingleton.elim c c'
    rw [rowMap_comp]
    have key : ∀ a, a = (⟨c, j⟩ : P.graph.Arc) →
        (arcSplit hγ R dec P a).q (κ a) ≫ (arcSplit hγ R dec P a).p (κ' a) = 0 := by
      rintro _ rfl
      exact horth _ _ _ hj.symm
    exact rowMap_eq_zero_of_slot _ (p := j) (by simp [FieldTheoryResults.SurgeryHQFT.Colouring.inputs])
      (key _ (by simp [FieldTheoryResults.SurgeryHQFT.Colouring.inputs]))
  refine ⟨fun c => ∑ κ : Choices hγ R dec P,
    rowMap (Crossing.structure' hγ.anchor cr) (P.colouring.inputs c)
        (fun _ a => (arcSplit hγ R dec P a).p (κ a)) ≫ f κ c ≫
      rowMap (Crossing.structure' hγ.anchor cr) (P.colouring.outputs c)
        (fun _ a => (arcSplit hγ R dec P a).q (κ a)), fun κ c => ?_⟩
  change rowMap (Crossing.structure' hγ.anchor cr) (P.colouring.inputs c)
      (fun _ a => (arcSplit hγ R dec P a).q (κ a)) ≫
    (∑ κ' : Choices hγ R dec P, _) ≫
      rowMap (Crossing.structure' hγ.anchor cr) (P.colouring.outputs c)
        (fun _ a => (arcSplit hγ R dec P a).p (κ a)) = f κ c
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single κ]
  · exact comp_retract _ _ _ _ _ (hself κ _) (hself κ _)
  · intro κ' _ h
    exact comp_retract_zero _ _ _ _ _ (hother κ κ' c h)
  · simp

end FurtherProofs.HQFTComparison

end
