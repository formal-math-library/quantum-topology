import Canon.CategoryTheory.Dagger.Pivotal

namespace CategoryTheory

open MonoidalCategory PivotalCategory

universe v u

namespace PivotalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [LeftRigidCategory C] [PivotalCategory C]

/-- `braidedTwist X` equals the curl of the braiding `c(X,X)`
closed on the left by the duality morphisms,
`X ≅ 𝟙 ⊗ X → (ᘁX ⊗ X) ⊗ X ≅ ᘁX ⊗ (X ⊗ X) → ᘁX ⊗ (X ⊗ X) → ᘁX ⊗ (ᘁᘁX ⊗ X)
≅ (ᘁX ⊗ ᘁᘁX) ⊗ X → 𝟙 ⊗ X ≅ X`, through `η_(ᘁX) X`, `c(X,X)`, the pivot `X ≅ ᘁᘁX` and
`ε_(ᘁᘁX)(ᘁX)`. The print states it for a braided spherical category; the morphism needs only
the braiding and the pivotal structure.
See more: Müger, From subfactors to categories and topology II, §5.3, unnumbered, pdf p. 39.
Catalogue: qt-def-twist-of-a-braided-spherical-category. -/
theorem braidedTwist_eq_curl (X : C) :
    braidedTwist X = (λ_ X).inv ≫ η_ (ᘁX) X ▷ X ≫ (α_ (ᘁX) X X).hom ≫ (ᘁX) ◁ (β_ X X).hom ≫
      (ᘁX) ◁ ((pivot X).hom ▷ X) ≫ (α_ (ᘁX) (ᘁ(ᘁX)) X).inv ≫ ε_ (ᘁ(ᘁX)) (ᘁX) ▷ X ≫
        (λ_ X).hom := by
  unfold braidedTwist
  calc (pivot X).hom ≫ (λ_ _).inv ≫ η_ (ᘁX) X ▷ (ᘁ(ᘁX)) ≫ (α_ _ _ _).hom ≫
        (ᘁX) ◁ (β_ X (ᘁ(ᘁX))).hom ≫ (α_ _ _ _).inv ≫ ε_ (ᘁ(ᘁX)) (ᘁX) ▷ X ≫ (λ_ X).hom
      = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ (pivot X).hom ≫ η_ (ᘁX : C) X ▷ (ᘁ(ᘁX) : C)) ⊗≫
          (ᘁX : C) ◁ (β_ X (ᘁ(ᘁX) : C)).hom ⊗≫ ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ X ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ (ᘁX : C) X ▷ X ≫ ((ᘁX : C) ⊗ X) ◁ (pivot X).hom) ⊗≫
          (ᘁX : C) ◁ (β_ X (ᘁ(ᘁX) : C)).hom ⊗≫ ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ X ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η_ (ᘁX : C) X ▷ X ⊗≫
          (ᘁX : C) ◁ (X ◁ (pivot X).hom ≫ (β_ X (ᘁ(ᘁX) : C)).hom) ⊗≫
          ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ X ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁX : C) X ▷ X ⊗≫
          (ᘁX : C) ◁ ((β_ X X).hom ≫ (pivot X).hom ▷ X) ⊗≫
          ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ X ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right]
    _ = _ := by
        monoidal

/-- The twist is natural: `f ≫ θ_Y = θ_X ≫ f` (the naturality half of the source's description
of the twist as a natural transformation of the identity functor).
See more: Müger, From subfactors to categories and topology II, §5.3, unnumbered, pdf p. 39.
Catalogue: qt-def-twist-of-a-braided-spherical-category. -/
theorem braidedTwist_naturality {X Y : C} (f : X ⟶ Y) :
    f ≫ braidedTwist Y = braidedTwist X ≫ f := by
  have hcup : η_ (ᘁY) Y ≫ (ᘁf) ▷ Y = η_ (ᘁX) X ≫ (ᘁX) ◁ f :=
    coevaluation_comp_leftAdjointMate f
  have hcap : (ᘁY) ◁ (ᘁ(ᘁf)) ≫ ε_ (ᘁ(ᘁY)) (ᘁY) = (ᘁf) ▷ (ᘁ(ᘁX)) ≫ ε_ (ᘁ(ᘁX)) (ᘁX) :=
    leftAdjointMate_comp_evaluation (ᘁf)
  have hpiv : f ≫ (pivot Y).hom = (pivot X).hom ≫ (ᘁ(ᘁf)) := pivot_naturality f
  rw [braidedTwist_eq_curl, braidedTwist_eq_curl]
  calc f ≫ (λ_ Y).inv ≫ η_ (ᘁY) Y ▷ Y ≫ (α_ (ᘁY) Y Y).hom ≫ (ᘁY) ◁ (β_ Y Y).hom ≫
        (ᘁY) ◁ ((pivot Y).hom ▷ Y) ≫ (α_ (ᘁY) (ᘁ(ᘁY)) Y).inv ≫ ε_ (ᘁ(ᘁY)) (ᘁY) ▷ Y ≫
          (λ_ Y).hom
      = 𝟙 _ ⊗≫ ((𝟙_ C) ◁ f ≫ η_ (ᘁY : C) Y ▷ Y) ⊗≫ (ᘁY : C) ◁ (β_ Y Y).hom ⊗≫
          (ᘁY : C) ◁ ((pivot Y).hom ▷ Y) ⊗≫ ε_ (ᘁ(ᘁY) : C) (ᘁY : C) ▷ Y ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ (ᘁY : C) Y ▷ X ≫ ((ᘁY : C) ⊗ Y) ◁ f) ⊗≫ (ᘁY : C) ◁ (β_ Y Y).hom ⊗≫
          (ᘁY : C) ◁ ((pivot Y).hom ▷ Y) ⊗≫ ε_ (ᘁ(ᘁY) : C) (ᘁY : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ η_ (ᘁY : C) Y ▷ X ⊗≫
          (ᘁY : C) ◁ (Y ◁ f ≫ (β_ Y Y).hom ≫ (pivot Y).hom ▷ Y) ⊗≫
          ε_ (ᘁ(ᘁY) : C) (ᘁY : C) ▷ Y ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁY : C) Y ▷ X ⊗≫
          (ᘁY : C) ◁ ((β_ Y X).hom ≫ ((pivot X).hom ≫ (ᘁ(ᘁf))) ▷ Y) ⊗≫
          ε_ (ᘁ(ᘁY) : C) (ᘁY : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_right_assoc, ← hpiv, comp_whiskerRight]
    _ = 𝟙 _ ⊗≫ η_ (ᘁY : C) Y ▷ X ⊗≫ (ᘁY : C) ◁ ((β_ Y X).hom ≫ (pivot X).hom ▷ Y) ⊗≫
          ((ᘁY : C) ◁ (ᘁ(ᘁf)) ≫ ε_ (ᘁ(ᘁY) : C) (ᘁY : C)) ▷ Y ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁY : C) Y ▷ X ⊗≫
          ((ᘁY : C) ◁ ((β_ Y X).hom ≫ (pivot X).hom ▷ Y) ≫ (ᘁf) ▷ ((ᘁ(ᘁX) : C) ⊗ Y)) ⊗≫
          ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [hcap]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁY : C) Y ▷ X ⊗≫
          ((ᘁf) ▷ (Y ⊗ X) ≫ (ᘁX : C) ◁ ((β_ Y X).hom ≫ (pivot X).hom ▷ Y)) ⊗≫
          ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ (η_ (ᘁY : C) Y ≫ (ᘁf) ▷ Y) ▷ X ⊗≫
          (ᘁX : C) ◁ ((β_ Y X).hom ≫ (pivot X).hom ▷ Y) ⊗≫
          ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ Y ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁX : C) X ▷ X ⊗≫
          (ᘁX : C) ◁ (f ▷ X ≫ (β_ Y X).hom ≫ (pivot X).hom ▷ Y) ⊗≫
          ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [hcup]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁX : C) X ▷ X ⊗≫
          (ᘁX : C) ◁ ((β_ X X).hom ≫ (pivot X).hom ▷ X ≫ (ᘁ(ᘁX) : C) ◁ f) ⊗≫
          ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ Y ⊗≫ 𝟙 _ := by
        rw [BraidedCategory.braiding_naturality_left_assoc, whisker_exchange]
    _ = 𝟙 _ ⊗≫ η_ (ᘁX : C) X ▷ X ⊗≫ (ᘁX : C) ◁ ((β_ X X).hom ≫ (pivot X).hom ▷ X) ⊗≫
          (((ᘁX : C) ⊗ (ᘁ(ᘁX) : C)) ◁ f ≫ ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ Y) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ η_ (ᘁX : C) X ▷ X ⊗≫ (ᘁX : C) ◁ ((β_ X X).hom ≫ (pivot X).hom ▷ X) ⊗≫
          (ε_ (ᘁ(ᘁX) : C) (ᘁX : C) ▷ X ≫ (𝟙_ C) ◁ f) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by
        monoidal

end PivotalCategory

end CategoryTheory
