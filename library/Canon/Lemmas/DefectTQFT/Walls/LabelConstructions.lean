/-
Opposite algebras and products over a pair are again Δ-separable symmetric.
-/
import Canon.Lemmas.DefectTQFT.AlgebraOver.Pair
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius
import Canon.Lemmas.DefectTQFT.Walls.OppositeFrobenius
import Canon.Lemmas.TensorCat.CondensationDim.LocalTwist
import Canon.Lemmas.TensorCat.PivotalTwistBalanced

/-!
# Constructions of Δ-separable symmetric algebras of a ribbon category

The braiding and the inverse braiding give the same notion of a symmetric form, for the twist and
its inverse, as the twist slides through a form.  So both the opposite algebra and the product in
which the first factor passes over the second are Δ-separable symmetric.

* `DefectTQFT.Walls.isDeltaSeparableSymmetric_opposite`: the opposite algebra.
* `DefectTQFT.Walls.isDeltaSeparableSymmetric_pair`: the product `A ⊗ B` with `A` over `B`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open TensorCat (IsRibbon IsTwist twistPivotal IsDeltaSeparableSymmetric)

namespace DefectTQFT.Walls

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A twist that slides through every form makes its inverse do so. -/
theorem twist_inv_whiskerRight_comp (hθ : IsRibbon θ) {X : C} (p : X ⊗ X ⟶ 𝟙_ C) :
    θ.inv.app X ▷ X ≫ p = X ◁ θ.inv.app X ≫ p := by
  have h := TensorCat.LocalMod.twist_whiskerRight_comp_of_isRibbon hθ
    (X ◁ θ.inv.app X ≫ θ.inv.app X ▷ X ≫ p)
  have h1 : (θ.hom.app X ▷ X : X ⊗ X ⟶ X ⊗ X) ≫ θ.inv.app X ▷ X = 𝟙 (X ⊗ X) := by
    rw [← comp_whiskerRight, Iso.hom_inv_id_app]
    exact MonoidalCategory.id_whiskerRight X X
  have h2 : (X ◁ θ.hom.app X : X ⊗ X ⟶ X ⊗ X) ≫ X ◁ θ.inv.app X = 𝟙 (X ⊗ X) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
    exact MonoidalCategory.whiskerLeft_id X X
  have e : (θ.hom.app X ▷ X : X ⊗ X ⟶ X ⊗ X) ≫ X ◁ θ.inv.app X =
      X ◁ θ.inv.app X ≫ θ.hom.app X ▷ X :=
    (whisker_exchange (θ.hom.app X) (θ.inv.app X)).symm
  exact ((reassoc_of% h2) _).symm.trans
    (h.symm.trans ((reassoc_of% e) _ |>.trans (congrArg (X ◁ θ.inv.app X ≫ ·)
      ((reassoc_of% h1) p)))) 

/-- A form is symmetric for the braiding and the twist exactly when it is for their inverses. -/
theorem pairing_symm_iff_inv (hθ : IsRibbon θ) {X : C} (p : X ⊗ X ⟶ 𝟙_ C) :
    (β_ X X).hom ≫ θ.hom.app X ▷ X ≫ p = p ↔ (β_ X X).inv ≫ θ.inv.app X ▷ X ≫ p = p := by
  have n : (θ.hom.app X ▷ X : X ⊗ X ⟶ X ⊗ X) ≫ (β_ X X).hom =
      (β_ X X).hom ≫ X ◁ θ.hom.app X :=
    braiding_naturality_left (θ.hom.app X) X
  have n' : (θ.inv.app X ▷ X : X ⊗ X ⟶ X ⊗ X) ≫ (β_ X X).inv =
      (β_ X X).inv ≫ X ◁ θ.inv.app X :=
    braiding_inv_naturality_left (θ.inv.app X) X
  have hi : (θ.inv.app X ▷ X : X ⊗ X ⟶ X ⊗ X) ≫ θ.hom.app X ▷ X = 𝟙 (X ⊗ X) := by
    rw [← comp_whiskerRight, Iso.inv_hom_id_app]
    exact MonoidalCategory.id_whiskerRight X X
  have hi' : (θ.hom.app X ▷ X : X ⊗ X ⟶ X ⊗ X) ≫ θ.inv.app X ▷ X = 𝟙 (X ⊗ X) := by
    rw [← comp_whiskerRight, Iso.hom_inv_id_app]
    exact MonoidalCategory.id_whiskerRight X X
  constructor
  · intro h
    rw [twist_inv_whiskerRight_comp hθ, ← reassoc_of% n']
    conv_lhs => rw [← h, Iso.inv_hom_id_assoc, reassoc_of% hi]
  · intro h
    rw [TensorCat.LocalMod.twist_whiskerRight_comp_of_isRibbon hθ, ← reassoc_of% n]
    conv_lhs => rw [← h, Iso.hom_inv_id_assoc, reassoc_of% hi']

/-- The opposite of a Δ-separable symmetric Frobenius algebra is one. -/
theorem isDeltaSeparableSymmetric_opposite (hθ : IsRibbon θ) (X : C) [FrobeniusObj X]
    (hX : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric X) :
    letI := twistPivotal θ hθ.1
    letI := oppositeFrobenius X
    IsDeltaSeparableSymmetric X := by
  obtain ⟨hs, hp⟩ := (isDeltaSeparableSymmetric_iff hθ X).1 hX
  refine (@isDeltaSeparableSymmetric_iff C _ _ _ _ θ hθ X (oppositeFrobenius X)).2 ⟨?_, ?_⟩
  · change (Δ[X] ≫ (β_ X X).inv) ≫ (β_ X X).hom ≫ μ[X] = 𝟙 X
    rw [Category.assoc, Iso.inv_hom_id_assoc, hs]
  · change (β_ X X).hom ≫ θ.hom.app X ▷ X ≫ ((β_ X X).hom ≫ μ[X]) ≫ ε[X] =
      ((β_ X X).hom ≫ μ[X]) ≫ ε[X]
    have n : (θ.hom.app X ▷ X : X ⊗ X ⟶ X ⊗ X) ≫ (β_ X X).hom =
        (β_ X X).hom ≫ X ◁ θ.hom.app X :=
      braiding_naturality_left (θ.hom.app X) X
    simp only [Category.assoc]
    rw [reassoc_of% n, ← TensorCat.LocalMod.twist_whiskerRight_comp_of_isRibbon hθ, hp]

/-- The product of two Δ-separable symmetric algebras in which the first passes over the second is
one. -/
theorem isDeltaSeparableSymmetric_pair (hθ : IsRibbon θ) (A B : C) [FrobeniusObj A]
    [FrobeniusObj B] (hA : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric A)
    (hB : letI := twistPivotal θ hθ.1; IsDeltaSeparableSymmetric B) :
    letI := twistPivotal θ hθ.1
    letI := pairFrobenius A B
    IsDeltaSeparableSymmetric (A ⊗ B) := by
  rw [isDeltaSeparableSymmetric_iff hθ] at hA hB
  refine (@isDeltaSeparableSymmetric_iff C _ _ _ _ θ hθ (A ⊗ B) (pairFrobenius A B)).2
    ⟨@tensorFrobenius_comul_mul C _ _ (reverseBraiding C) A B _ _ hA.1 hB.1,
      (pairing_symm_iff_inv hθ _).2 ?_⟩
  exact @tensorFrobenius_pairing_symm C _ _ (reverseBraiding C) A B _ _ θ.symm
    (TensorCat.IsTwist.symm_reverseBraiding hθ.1) ((pairing_symm_iff_inv hθ _).1 hA.2)
    ((pairing_symm_iff_inv hθ _).1 hB.2)

end DefectTQFT.Walls
