/-
Arcs with their first legs gathered.
-/
import Canon.FiniteTypeFoundations.FiniteType.Proofs.LinkedRings.InsertionMany

/-!
# Gathered legs

A morphism of the gathered first legs read on the arcs is the morphism beside the other legs,
between the gathering of the legs and its inverse.

## Main definitions

* `FiniteTypeFoundations.LinkedRings.gatherIso`: the first legs of arcs gathered on the left.

## Main results

* `FiniteTypeFoundations.LinkedRings.legsMap_eq`.
-/

open CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace FiniteTypeFoundations.LinkedRings

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The first legs of arcs gathered on the left, each crossing over the second legs before it. -/
def gatherIso (s s' : C) : ∀ m, arcsObj s s' m ≅
    prodList (List.replicate m s) ⊗ prodList (List.replicate m s')
  | 0 => (λ_ (𝟙_ C)).symm
  | m + 1 =>
    show (s ⊗ s') ⊗ arcsObj s s' m ≅ (s ⊗ prodList (List.replicate m s)) ⊗
      (s' ⊗ prodList (List.replicate m s')) from
    whiskerLeftIso (s ⊗ s') (gatherIso s s' m) ≪≫
      α_ s s' _ ≪≫ whiskerLeftIso s ((α_ s' _ _).symm ≪≫
        whiskerRightIso (β_ s' (prodList (List.replicate m s))) _ ≪≫ α_ _ s' _) ≪≫
      (α_ s _ _).symm

/-- One more arc: its second leg passes the gathered legs, and a morphism of those passes it. -/
theorem legsMap_step {s s' A S T X Y : C} (G : A ≅ S ⊗ T) (f : X ⊗ (s ⊗ S) ⟶ Y ⊗ (s ⊗ S)) :
    X ◁ ((α_ s s' A).hom ≫ s ◁ (β_ s' A).hom) ⊗≫
        ((X ⊗ s) ◁ G.hom ≫ (α_ (X ⊗ s) S T).inv ≫
          ((α_ X s S).hom ≫ f ≫ (α_ Y s S).inv) ▷ T ≫ (α_ (Y ⊗ s) S T).hom ≫
            (Y ⊗ s) ◁ G.inv) ▷ s' ⊗≫
      Y ◁ (s ◁ (β_ s' A).inv ≫ (α_ s s' A).inv) =
    X ◁ (whiskerLeftIso (s ⊗ s') G ≪≫ α_ s s' (S ⊗ T) ≪≫ whiskerLeftIso s ((α_ s' S T).symm ≪≫
        whiskerRightIso (β_ s' S) T ≪≫ α_ S s' T) ≪≫ (α_ s S (s' ⊗ T)).symm).hom ≫
      (α_ X (s ⊗ S) (s' ⊗ T)).inv ≫ f ▷ (s' ⊗ T) ≫ (α_ Y (s ⊗ S) (s' ⊗ T)).hom ≫
        Y ◁ (whiskerLeftIso (s ⊗ s') G ≪≫ α_ s s' (S ⊗ T) ≪≫ whiskerLeftIso s ((α_ s' S T).symm ≪≫
          whiskerRightIso (β_ s' S) T ≪≫ α_ S s' T) ≪≫ (α_ s S (s' ⊗ T)).symm).inv := by
  have e₁ : (β_ s' A).hom ≫ G.hom ▷ s' =
      s' ◁ G.hom ⊗≫ (β_ s' S).hom ▷ T ⊗≫ S ◁ (β_ s' T).hom ⊗≫ 𝟙 _ := by
    rw [← BraidedCategory.braiding_naturality_right,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  have e₂ : G.inv ▷ s' ≫ (β_ s' A).inv =
      𝟙 _ ⊗≫ S ◁ (β_ s' T).inv ⊗≫ (β_ s' S).inv ▷ T ⊗≫ s' ◁ G.inv := by
    rw [BraidedCategory.braiding_inv_naturality_left,
      BraidedCategory.braiding_tensor_right_inv]
    monoidal
  have e₃ : (X ⊗ (s ⊗ S)) ◁ (β_ s' T).hom ≫ f ▷ (T ⊗ s') ≫ (Y ⊗ (s ⊗ S)) ◁ (β_ s' T).inv =
      f ▷ (s' ⊗ T) := by
    rw [← whisker_exchange f (β_ s' T).inv, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  calc _ = 𝟙 _ ⊗≫ (X ⊗ s) ◁ ((β_ s' A).hom ≫ G.hom ▷ s') ⊗≫ f ▷ T ▷ s' ⊗≫
        (Y ⊗ s) ◁ (G.inv ▷ s' ≫ (β_ s' A).inv) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (X ⊗ s ⊗ s') ◁ G.hom ⊗≫ (X ⊗ s) ◁ (β_ s' S).hom ▷ T ⊗≫
        ((X ⊗ (s ⊗ S)) ◁ (β_ s' T).hom ≫ f ▷ (T ⊗ s') ≫ (Y ⊗ (s ⊗ S)) ◁ (β_ s' T).inv) ⊗≫
          (Y ⊗ s) ◁ (β_ s' S).inv ▷ T ⊗≫ (Y ⊗ s ⊗ s') ◁ G.inv ⊗≫ 𝟙 _ := by
      rw [e₁, e₂]; monoidal
    _ = _ := by
      rw [e₃]
      simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
        whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv]
      monoidal

/-- **A morphism of the gathered legs, read on the arcs.** -/
theorem legsMap_eq (s s' : C) : ∀ (m : ℕ) {X Y : C}
    (f : X ⊗ prodList (List.replicate m s) ⟶ Y ⊗ prodList (List.replicate m s)),
    legsMap s s' m f = X ◁ (gatherIso s s' m).hom ≫
      (α_ X _ _).inv ≫ f ▷ prodList (List.replicate m s') ≫ (α_ Y _ _).hom ≫
        Y ◁ (gatherIso s s' m).inv
  | 0, X, Y, f => by
    change X ⊗ 𝟙_ C ⟶ Y ⊗ 𝟙_ C at f
    show f = X ◁ (λ_ (𝟙_ C)).inv ≫ (α_ X (𝟙_ C) (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫
      (α_ Y (𝟙_ C) (𝟙_ C)).hom ≫ Y ◁ (λ_ (𝟙_ C)).hom
    simp [MonoidalCategory.whiskerRight_id]
  | m + 1, X, Y, f => by
    simp only [legsMap]
    rw [legsMap_eq s s' m]
    exact legsMap_step (gatherIso s s' m) f

end FiniteTypeFoundations.LinkedRings

end
