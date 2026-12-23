import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided monoidal functors from a tensorator checked on generating objects

Let `Φ` be a functor between braided monoidal categories with a unit isomorphism `η` and a
natural family of isomorphisms `μ X Y : Φ X ⊗ Φ Y ≅ Φ (X ⊗ Y)`. If `μ` is compatible with the
associators, the left unitors and the braidings, then it is compatible with the right unitors
too, and `Φ` is a braided monoidal functor (`Functor.nonempty_braided_of_tensorator`).

The compatibilities with the associators and with the braidings are stable under isomorphism of
the objects (`Functor.tensorator_assoc_of_iso`, `Functor.tensorator_braiding_of_iso`), so they
need only be checked on objects that represent every isomorphism class. For objects whose
tensor products are identified with other objects, in both categories and compatibly with `μ`,
they follow from the corresponding identities between the identifications
(`Functor.tensorator_assoc_of_comparison`, `Functor.tensorator_braiding_of_comparison`,
`Functor.tensorator_leftUnitor_of_comparison`). Conversely a compatible tensorator carries such
identities between identifications to the corresponding identities between their images
(`Functor.comparison_assoc_of_tensorator`, `Functor.comparison_braiding_of_tensorator`,
`Functor.comparison_leftUnitor_of_tensorator`).
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

open MonoidalCategory

section Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (Φ : C ⥤ D)
  (μ : ∀ X Y : C, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y))

/-- A tensorator that is natural in both variables at once is natural in the first. -/
theorem tensorator_natural_left
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    {X Y : C} (f : X ⟶ Y) (X' : C) :
    Φ.map f ▷ Φ.obj X' ≫ (μ Y X').hom = (μ X X').hom ≫ Φ.map (f ▷ X') := by
  have h := hμ f (𝟙 X')
  rwa [Φ.map_id, tensorHom_id, tensorHom_id] at h

/-- A tensorator that is natural in both variables at once is natural in the second. -/
theorem tensorator_natural_right
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    {X Y : C} (X' : C) (f : X ⟶ Y) :
    Φ.obj X' ◁ Φ.map f ≫ (μ X' Y).hom = (μ X' X).hom ≫ Φ.map (X' ◁ f) := by
  have h := hμ (𝟙 X') f
  rwa [Φ.map_id, id_tensorHom, id_tensorHom] at h

/-- The compatibility of a natural tensorator with the associator holds at three objects if it
holds at three objects isomorphic to them. -/
theorem tensorator_assoc_of_iso
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    {X Y Z X' Y' Z' : C} (eX : X ≅ X') (eY : Y ≅ Y') (eZ : Z ≅ Z')
    (h : (μ X' Y').hom ▷ Φ.obj Z' ≫ (μ (X' ⊗ Y') Z').hom ≫ Φ.map (α_ X' Y' Z').hom =
      (α_ (Φ.obj X') (Φ.obj Y') (Φ.obj Z')).hom ≫ Φ.obj X' ◁ (μ Y' Z').hom ≫
        (μ X' (Y' ⊗ Z')).hom) :
    (μ X Y).hom ▷ Φ.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ Φ.map (α_ X Y Z).hom =
      (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom := by
  have hμr : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') {W : D} (k : Φ.obj (X' ⊗ Y') ⟶ W),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom ≫ k = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g) ≫ k :=
    fun f g _ k => by rw [← Category.assoc, hμ, Category.assoc]
  have hL : ((μ X Y).hom ▷ Φ.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ Φ.map (α_ X Y Z).hom) ≫
      Φ.map (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) =
      ((Φ.map eX.hom ⊗ₘ Φ.map eY.hom) ⊗ₘ Φ.map eZ.hom) ≫
        (μ X' Y').hom ▷ Φ.obj Z' ≫ (μ (X' ⊗ Y') Z').hom ≫ Φ.map (α_ X' Y' Z').hom := by
    calc ((μ X Y).hom ▷ Φ.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ Φ.map (α_ X Y Z).hom) ≫
          Φ.map (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom))
        = (μ X Y).hom ▷ Φ.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫
            Φ.map ((eX.hom ⊗ₘ eY.hom) ⊗ₘ eZ.hom) ≫ Φ.map (α_ X' Y' Z').hom := by
          simp only [Category.assoc, ← Φ.map_comp, associator_naturality]
      _ = (μ X Y).hom ▷ Φ.obj Z ≫ (Φ.map (eX.hom ⊗ₘ eY.hom) ⊗ₘ Φ.map eZ.hom) ≫
            (μ (X' ⊗ Y') Z').hom ≫ Φ.map (α_ X' Y' Z').hom := by
          rw [hμr]
      _ = (((μ X Y).hom ≫ Φ.map (eX.hom ⊗ₘ eY.hom)) ⊗ₘ Φ.map eZ.hom) ≫
            (μ (X' ⊗ Y') Z').hom ≫ Φ.map (α_ X' Y' Z').hom := by
          rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = _ := by
          rw [← hμ, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
  have hR : ((α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (μ Y Z).hom ≫
      (μ X (Y ⊗ Z)).hom) ≫ Φ.map (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)) =
      ((Φ.map eX.hom ⊗ₘ Φ.map eY.hom) ⊗ₘ Φ.map eZ.hom) ≫
        (α_ (Φ.obj X') (Φ.obj Y') (Φ.obj Z')).hom ≫ Φ.obj X' ◁ (μ Y' Z').hom ≫
          (μ X' (Y' ⊗ Z')).hom := by
    calc ((α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (μ Y Z).hom ≫
          (μ X (Y ⊗ Z)).hom) ≫ Φ.map (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom))
        = (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (μ Y Z).hom ≫
            (Φ.map eX.hom ⊗ₘ Φ.map (eY.hom ⊗ₘ eZ.hom)) ≫ (μ X' (Y' ⊗ Z')).hom := by
          simp only [Category.assoc, hμ]
      _ = (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫
            (Φ.map eX.hom ⊗ₘ ((μ Y Z).hom ≫ Φ.map (eY.hom ⊗ₘ eZ.hom))) ≫
              (μ X' (Y' ⊗ Z')).hom := by
          rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]
      _ = (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫
            (Φ.map eX.hom ⊗ₘ (Φ.map eY.hom ⊗ₘ Φ.map eZ.hom)) ≫ Φ.obj X' ◁ (μ Y' Z').hom ≫
              (μ X' (Y' ⊗ Z')).hom := by
          rw [← hμ, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id]
      _ = _ := by
          rw [associator_naturality_assoc]
  exact (cancel_mono (Φ.map (eX.hom ⊗ₘ (eY.hom ⊗ₘ eZ.hom)))).1 (by rw [hL, hR, h])

/-- The compatibility of a natural tensorator with the associator at three objects whose
tensor products are identified with other objects. Let `t₁₂ : X₁ ⊗ X₂ ≅ X₁₂`,
`t₁₂₃ : X₁₂ ⊗ X₃ ≅ X₁₂₃`, `t₂₃ : X₂ ⊗ X₃ ≅ X₂₃` and `t₁₂₃' : X₁ ⊗ X₂₃ ≅ X₁₂₃` express the
associator of `X₁`, `X₂`, `X₃`, let `s₁₂`, … be isomorphisms between the images that express the
associator of the images in the same way, and let the tensorator carry each `t` to the
corresponding `s`. Then the tensorator is compatible with the associators of `X₁`, `X₂`,
`X₃`. -/
theorem tensorator_assoc_of_comparison
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    {X₁ X₂ X₃ X₁₂ X₂₃ X₁₂₃ : C}
    (t₁₂ : X₁ ⊗ X₂ ≅ X₁₂) (t₁₂₃ : X₁₂ ⊗ X₃ ≅ X₁₂₃) (t₂₃ : X₂ ⊗ X₃ ≅ X₂₃)
    (t₁₂₃' : X₁ ⊗ X₂₃ ≅ X₁₂₃)
    (s₁₂ : Φ.obj X₁ ⊗ Φ.obj X₂ ⟶ Φ.obj X₁₂) (s₁₂₃ : Φ.obj X₁₂ ⊗ Φ.obj X₃ ⟶ Φ.obj X₁₂₃)
    (s₂₃ : Φ.obj X₂ ⊗ Φ.obj X₃ ⟶ Φ.obj X₂₃) (s₁₂₃' : Φ.obj X₁ ⊗ Φ.obj X₂₃ ⟶ Φ.obj X₁₂₃)
    (h₁₂ : (μ X₁ X₂).hom ≫ Φ.map t₁₂.hom = s₁₂)
    (h₁₂₃ : (μ X₁₂ X₃).hom ≫ Φ.map t₁₂₃.hom = s₁₂₃)
    (h₂₃ : (μ X₂ X₃).hom ≫ Φ.map t₂₃.hom = s₂₃)
    (h₁₂₃' : (μ X₁ X₂₃).hom ≫ Φ.map t₁₂₃'.hom = s₁₂₃')
    (hC : (α_ X₁ X₂ X₃).hom ≫ X₁ ◁ t₂₃.hom ≫ t₁₂₃'.hom = t₁₂.hom ▷ X₃ ≫ t₁₂₃.hom)
    (hD : (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ s₂₃ ≫ s₁₂₃' =
      s₁₂ ▷ Φ.obj X₃ ≫ s₁₂₃) :
    (μ X₁ X₂).hom ▷ Φ.obj X₃ ≫ (μ (X₁ ⊗ X₂) X₃).hom ≫ Φ.map (α_ X₁ X₂ X₃).hom =
      (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ (μ X₂ X₃).hom ≫
        (μ X₁ (X₂ ⊗ X₃)).hom := by
  have hl := @tensorator_natural_left _ _ _ _ _ _ Φ μ hμ
  have hr := @tensorator_natural_right _ _ _ _ _ _ Φ μ hμ
  have hL : ((μ X₁ X₂).hom ▷ Φ.obj X₃ ≫ (μ (X₁ ⊗ X₂) X₃).hom ≫ Φ.map (α_ X₁ X₂ X₃).hom) ≫
      Φ.map (X₁ ◁ t₂₃.hom ≫ t₁₂₃'.hom) = s₁₂ ▷ Φ.obj X₃ ≫ s₁₂₃ := by
    calc ((μ X₁ X₂).hom ▷ Φ.obj X₃ ≫ (μ (X₁ ⊗ X₂) X₃).hom ≫ Φ.map (α_ X₁ X₂ X₃).hom) ≫
          Φ.map (X₁ ◁ t₂₃.hom ≫ t₁₂₃'.hom)
        = (μ X₁ X₂).hom ▷ Φ.obj X₃ ≫ ((μ (X₁ ⊗ X₂) X₃).hom ≫ Φ.map (t₁₂.hom ▷ X₃)) ≫
            Φ.map t₁₂₃.hom := by
          simp only [Category.assoc, ← Φ.map_comp, hC]
      _ = (μ X₁ X₂).hom ▷ Φ.obj X₃ ≫ (Φ.map t₁₂.hom ▷ Φ.obj X₃ ≫ (μ X₁₂ X₃).hom) ≫
            Φ.map t₁₂₃.hom := by
          rw [hl]
      _ = _ := by
          rw [← h₁₂, ← h₁₂₃, comp_whiskerRight]
          simp only [Category.assoc]
  have hR : ((α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ (μ X₂ X₃).hom ≫
      (μ X₁ (X₂ ⊗ X₃)).hom) ≫ Φ.map (X₁ ◁ t₂₃.hom ≫ t₁₂₃'.hom) = s₁₂ ▷ Φ.obj X₃ ≫ s₁₂₃ := by
    calc ((α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ (μ X₂ X₃).hom ≫
          (μ X₁ (X₂ ⊗ X₃)).hom) ≫ Φ.map (X₁ ◁ t₂₃.hom ≫ t₁₂₃'.hom)
        = (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ (μ X₂ X₃).hom ≫
            ((μ X₁ (X₂ ⊗ X₃)).hom ≫ Φ.map (X₁ ◁ t₂₃.hom)) ≫ Φ.map t₁₂₃'.hom := by
          simp only [Category.assoc, Φ.map_comp]
      _ = (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ (μ X₂ X₃).hom ≫
            (Φ.obj X₁ ◁ Φ.map t₂₃.hom ≫ (μ X₁ X₂₃).hom) ≫ Φ.map t₁₂₃'.hom := by
          rw [hr]
      _ = (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ s₂₃ ≫ s₁₂₃' := by
          rw [← h₂₃, ← h₁₂₃', MonoidalCategory.whiskerLeft_comp]
          simp only [Category.assoc]
      _ = _ := hD
  exact (cancel_mono (Φ.map (X₁ ◁ t₂₃.hom ≫ t₁₂₃'.hom))).1 (hL.trans hR.symm)

/-- The compatibility of a natural tensorator with the left unitor at an object `X` whose left
unitor is expressed through a morphism `z` from the unit to an object `Z` and a morphism
`t : Z ⊗ W ⟶ W'`, when the left unitor of the image of `X` is expressed in the same way through
morphisms `z'` and `s` that the unit isomorphism and the tensorator carry `z` and `t` to. -/
theorem tensorator_leftUnitor_of_comparison (η : 𝟙_ D ≅ Φ.obj (𝟙_ C))
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    {X Z W W' : C} (z : 𝟙_ C ⟶ Z) (i : X ⟶ W) (t : Z ⊗ W ⟶ W') (j : W' ⟶ X)
    (z' : 𝟙_ D ⟶ Φ.obj Z) (s : Φ.obj Z ⊗ Φ.obj W ⟶ Φ.obj W')
    (hz : η.hom ≫ Φ.map z = z') (hs : (μ Z W).hom ≫ Φ.map t = s)
    (hC : (λ_ X).hom = (z ⊗ₘ i) ≫ t ≫ j)
    (hD : (λ_ (Φ.obj X)).hom = (z' ⊗ₘ Φ.map i) ≫ s ≫ Φ.map j) :
    (λ_ (Φ.obj X)).hom = η.hom ▷ Φ.obj X ≫ (μ (𝟙_ C) X).hom ≫ Φ.map (λ_ X).hom := by
  rw [hD, hC, Φ.map_comp, Φ.map_comp, ← Category.assoc (μ (𝟙_ C) X).hom, ← hμ, ← hz, ← hs,
    ← tensorHom_id]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- A natural tensorator that is compatible with the associator of three objects carries an
expression of that associator through identifications `t₁₂`, `t₁₂₃`, `t₂₃`, `t₁₂₃'` of tensor
products with other objects to the same expression of the associator of the images, through the
tensorator followed by the images of the identifications. -/
theorem comparison_assoc_of_tensorator
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    {X₁ X₂ X₃ X₁₂ X₂₃ X₁₂₃ : C}
    (t₁₂ : X₁ ⊗ X₂ ⟶ X₁₂) (t₁₂₃ : X₁₂ ⊗ X₃ ⟶ X₁₂₃) (t₂₃ : X₂ ⊗ X₃ ⟶ X₂₃)
    (t₁₂₃' : X₁ ⊗ X₂₃ ⟶ X₁₂₃)
    (ha : (μ X₁ X₂).hom ▷ Φ.obj X₃ ≫ (μ (X₁ ⊗ X₂) X₃).hom ≫ Φ.map (α_ X₁ X₂ X₃).hom =
      (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ (μ X₂ X₃).hom ≫
        (μ X₁ (X₂ ⊗ X₃)).hom)
    (hC : (α_ X₁ X₂ X₃).hom ≫ X₁ ◁ t₂₃ ≫ t₁₂₃' = t₁₂ ▷ X₃ ≫ t₁₂₃) :
    (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ ((μ X₂ X₃).hom ≫ Φ.map t₂₃) ≫
        (μ X₁ X₂₃).hom ≫ Φ.map t₁₂₃' =
      ((μ X₁ X₂).hom ≫ Φ.map t₁₂) ▷ Φ.obj X₃ ≫ (μ X₁₂ X₃).hom ≫ Φ.map t₁₂₃ := by
  have hl := @tensorator_natural_left _ _ _ _ _ _ Φ μ hμ
  have hr := @tensorator_natural_right _ _ _ _ _ _ Φ μ hμ
  calc (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ ((μ X₂ X₃).hom ≫ Φ.map t₂₃) ≫
        (μ X₁ X₂₃).hom ≫ Φ.map t₁₂₃'
      = (α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ (μ X₂ X₃).hom ≫
          (Φ.obj X₁ ◁ Φ.map t₂₃ ≫ (μ X₁ X₂₃).hom) ≫ Φ.map t₁₂₃' := by
        rw [MonoidalCategory.whiskerLeft_comp]
        simp only [Category.assoc]
    _ = ((α_ (Φ.obj X₁) (Φ.obj X₂) (Φ.obj X₃)).hom ≫ Φ.obj X₁ ◁ (μ X₂ X₃).hom ≫
          (μ X₁ (X₂ ⊗ X₃)).hom) ≫ Φ.map (X₁ ◁ t₂₃ ≫ t₁₂₃') := by
        rw [hr, Φ.map_comp]
        simp only [Category.assoc]
    _ = (μ X₁ X₂).hom ▷ Φ.obj X₃ ≫ (μ (X₁ ⊗ X₂) X₃).hom ≫ Φ.map (t₁₂ ▷ X₃) ≫ Φ.map t₁₂₃ := by
        rw [← ha]
        simp only [Category.assoc, ← Φ.map_comp, hC]
    _ = (μ X₁ X₂).hom ▷ Φ.obj X₃ ≫ (Φ.map t₁₂ ▷ Φ.obj X₃ ≫ (μ X₁₂ X₃).hom) ≫ Φ.map t₁₂₃ := by
        rw [hl]
        simp only [Category.assoc]
    _ = _ := by
        rw [comp_whiskerRight]
        simp only [Category.assoc]

/-- A natural tensorator that is compatible with the left unitor of an object `X` carries an
expression of that left unitor, through a morphism `z` from the unit and a morphism `t` out of
a tensor product, to the same expression of the left unitor of the image of `X`, through the
unit isomorphism followed by the image of `z` and the tensorator followed by the image
of `t`. -/
theorem comparison_leftUnitor_of_tensorator (η : 𝟙_ D ≅ Φ.obj (𝟙_ C))
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    {X Z W W' : C} (z : 𝟙_ C ⟶ Z) (i : X ⟶ W) (t : Z ⊗ W ⟶ W') (j : W' ⟶ X)
    (hl : (λ_ (Φ.obj X)).hom = η.hom ▷ Φ.obj X ≫ (μ (𝟙_ C) X).hom ≫ Φ.map (λ_ X).hom)
    (hC : (λ_ X).hom = (z ⊗ₘ i) ≫ t ≫ j) :
    (λ_ (Φ.obj X)).hom =
      ((η.hom ≫ Φ.map z) ⊗ₘ Φ.map i) ≫ ((μ Z W).hom ≫ Φ.map t) ≫ Φ.map j := by
  rw [hl, hC, Φ.map_comp, Φ.map_comp, ← Category.assoc (μ (𝟙_ C) X).hom, ← hμ, ← tensorHom_id]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, Category.id_comp]

end Monoidal

section Braided

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D] (Φ : C ⥤ D)
  (μ : ∀ X Y : C, Φ.obj X ⊗ Φ.obj Y ≅ Φ.obj (X ⊗ Y))

/-- A natural tensorator that is compatible with the left unitors and with the braidings is
compatible with the right unitors. -/
theorem tensorator_rightUnitor (η : 𝟙_ D ≅ Φ.obj (𝟙_ C))
    (hl : ∀ X : C, (λ_ (Φ.obj X)).hom =
      η.hom ▷ Φ.obj X ≫ (μ (𝟙_ C) X).hom ≫ Φ.map (λ_ X).hom)
    (hb : ∀ X Y : C, (μ X Y).hom ≫ Φ.map (β_ X Y).hom =
      (β_ (Φ.obj X) (Φ.obj Y)).hom ≫ (μ Y X).hom) (X : C) :
    (ρ_ (Φ.obj X)).hom = Φ.obj X ◁ η.hom ≫ (μ X (𝟙_ C)).hom ≫ Φ.map (ρ_ X).hom := by
  rw [← braiding_leftUnitor (Φ.obj X), hl, ← braiding_leftUnitor X, Φ.map_comp,
    ← Category.assoc (μ X (𝟙_ C)).hom, hb, Category.assoc,
    ← BraidedCategory.braiding_naturality_right_assoc]

/-- The compatibility of a natural tensorator with the braiding holds at two objects if it
holds at two objects isomorphic to them. -/
theorem tensorator_braiding_of_iso
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    {X Y X' Y' : C} (eX : X ≅ X') (eY : Y ≅ Y')
    (h : (μ X' Y').hom ≫ Φ.map (β_ X' Y').hom =
      (β_ (Φ.obj X') (Φ.obj Y')).hom ≫ (μ Y' X').hom) :
    (μ X Y).hom ≫ Φ.map (β_ X Y).hom = (β_ (Φ.obj X) (Φ.obj Y)).hom ≫ (μ Y X).hom := by
  have hL : ((μ X Y).hom ≫ Φ.map (β_ X Y).hom) ≫ Φ.map (eY.hom ⊗ₘ eX.hom) =
      (Φ.map eX.hom ⊗ₘ Φ.map eY.hom) ≫ (μ X' Y').hom ≫ Φ.map (β_ X' Y').hom := by
    rw [Category.assoc, ← Φ.map_comp, ← BraidedCategory.braiding_naturality, Φ.map_comp,
      ← Category.assoc, ← hμ, Category.assoc]
  have hR : ((β_ (Φ.obj X) (Φ.obj Y)).hom ≫ (μ Y X).hom) ≫ Φ.map (eY.hom ⊗ₘ eX.hom) =
      (Φ.map eX.hom ⊗ₘ Φ.map eY.hom) ≫ (β_ (Φ.obj X') (Φ.obj Y')).hom ≫ (μ Y' X').hom := by
    rw [Category.assoc, ← hμ, BraidedCategory.braiding_naturality_assoc]
  exact (cancel_mono (Φ.map (eY.hom ⊗ₘ eX.hom))).1 (by rw [hL, hR, h])

/-- The compatibility of a natural tensorator with the braiding at two objects whose two tensor
products are identified with one object, by isomorphisms `t` and `t'` that the braiding
exchanges, when the tensor products of the images are identified in the same way by morphisms
`s` and `s'` that the tensorator carries `t` and `t'` to. -/
theorem tensorator_braiding_of_comparison {X₁ X₂ X₁₂ : C}
    (t : X₁ ⊗ X₂ ⟶ X₁₂) (t' : X₂ ⊗ X₁ ≅ X₁₂)
    (s : Φ.obj X₁ ⊗ Φ.obj X₂ ⟶ Φ.obj X₁₂) (s' : Φ.obj X₂ ⊗ Φ.obj X₁ ⟶ Φ.obj X₁₂)
    (ht : (μ X₁ X₂).hom ≫ Φ.map t = s) (ht' : (μ X₂ X₁).hom ≫ Φ.map t'.hom = s')
    (hC : (β_ X₁ X₂).hom ≫ t'.hom = t)
    (hD : (β_ (Φ.obj X₁) (Φ.obj X₂)).hom ≫ s' = s) :
    (μ X₁ X₂).hom ≫ Φ.map (β_ X₁ X₂).hom = (β_ (Φ.obj X₁) (Φ.obj X₂)).hom ≫ (μ X₂ X₁).hom := by
  refine (cancel_mono (Φ.map t'.hom)).1 ?_
  rw [Category.assoc, ← Φ.map_comp, hC, ht, Category.assoc, ht', hD]

/-- A tensorator that is compatible with the braiding of two objects carries two morphisms `t`
and `t'` out of their two tensor products that the braiding exchanges to morphisms out of the
tensor products of the images that the braiding exchanges. -/
theorem comparison_braiding_of_tensorator {X₁ X₂ X₁₂ : C}
    (t : X₁ ⊗ X₂ ⟶ X₁₂) (t' : X₂ ⊗ X₁ ⟶ X₁₂)
    (hb : (μ X₁ X₂).hom ≫ Φ.map (β_ X₁ X₂).hom = (β_ (Φ.obj X₁) (Φ.obj X₂)).hom ≫ (μ X₂ X₁).hom)
    (hC : (β_ X₁ X₂).hom ≫ t' = t) :
    (β_ (Φ.obj X₁) (Φ.obj X₂)).hom ≫ (μ X₂ X₁).hom ≫ Φ.map t' = (μ X₁ X₂).hom ≫ Φ.map t := by
  rw [← Category.assoc, ← hb, Category.assoc, ← Φ.map_comp, hC]

/-- A functor between braided monoidal categories with a unit isomorphism and a natural
tensorator that is compatible with the associators, the left unitors and the braidings is a
braided monoidal functor. -/
theorem nonempty_braided_of_tensorator (η : 𝟙_ D ≅ Φ.obj (𝟙_ C))
    (hμ : ∀ {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y'),
      (Φ.map f ⊗ₘ Φ.map g) ≫ (μ X' Y').hom = (μ X Y).hom ≫ Φ.map (f ⊗ₘ g))
    (ha : ∀ X Y Z : C, (μ X Y).hom ▷ Φ.obj Z ≫ (μ (X ⊗ Y) Z).hom ≫ Φ.map (α_ X Y Z).hom =
      (α_ (Φ.obj X) (Φ.obj Y) (Φ.obj Z)).hom ≫ Φ.obj X ◁ (μ Y Z).hom ≫ (μ X (Y ⊗ Z)).hom)
    (hl : ∀ X : C, (λ_ (Φ.obj X)).hom =
      η.hom ▷ Φ.obj X ≫ (μ (𝟙_ C) X).hom ≫ Φ.map (λ_ X).hom)
    (hb : ∀ X Y : C, (μ X Y).hom ≫ Φ.map (β_ X Y).hom =
      (β_ (Φ.obj X) (Φ.obj Y)).hom ≫ (μ Y X).hom) :
    Nonempty Φ.Braided :=
  letI : Φ.Monoidal := CoreMonoidal.toMonoidal
    { εIso := η
      μIso := μ
      μIso_hom_natural_left := fun f X' => tensorator_natural_left Φ μ hμ f X'
      μIso_hom_natural_right := fun X' f => tensorator_natural_right Φ μ hμ X' f
      associativity := ha
      left_unitality := hl
      right_unitality := tensorator_rightUnitor Φ μ η hl hb }
  ⟨{ braided := hb }⟩

end Braided

end CategoryTheory.Functor
