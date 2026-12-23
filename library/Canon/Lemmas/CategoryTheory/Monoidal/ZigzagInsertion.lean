import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Zigzags with a morphism inserted

Let `c : 𝟙 ⟶ X ⊗ Y` and `e : Y ⊗ X ⟶ 𝟙`.  Morphisms `u : X ⟶ B` and `q : Y ⟶ Y` inserted in their
zigzag give a morphism from `X` to `B`.  It is `u` if `q` is an identity and the zigzag is one
(`CategoryTheory.MonoidalCategory.zigzag_id`), and a morphism through which `q` factors can be moved
to `e` (`CategoryTheory.MonoidalCategory.zigzag_comp`).  Zigzags of morphisms between images of a
monoidal functor are composites of images and of morphisms at the image of the unit
(`CategoryTheory.Functor.Monoidal.map_zigzag`).
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]

namespace CategoryTheory

namespace MonoidalCategory

variable {X Y B Z : D} (c : 𝟙_ D ⟶ X ⊗ Y) (e : Y ⊗ X ⟶ 𝟙_ D) (u : X ⟶ B)

/-- A factor of the morphism inserted on the right moves to the other side. -/
theorem zigzag_comp (p : Y ⟶ Z) (q : Z ⟶ Y) :
    (λ_ X).inv ≫ (c ≫ (u ⊗ₘ (p ≫ q))) ▷ X ≫ (α_ B Y X).hom ≫ B ◁ e ≫ (ρ_ B).hom =
      (λ_ X).inv ≫ (c ≫ (u ⊗ₘ p)) ▷ X ≫ (α_ B Z X).hom ≫ B ◁ (q ▷ X ≫ e) ≫ (ρ_ B).hom := by
  rw [tensorHom_def, tensorHom_def]
  monoidal

/-- A morphism inserted on the left in a trivial zigzag comes out. -/
theorem zigzag_id (h : (λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom = 𝟙 X) :
    (λ_ X).inv ≫ (c ≫ (u ⊗ₘ 𝟙 Y)) ▷ X ≫ (α_ B Y X).hom ≫ B ◁ e ≫ (ρ_ B).hom = u := by
  calc _ = (λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ (u ▷ (Y ⊗ X) ≫ B ◁ e) ≫ (ρ_ B).hom := by
        rw [tensorHom_id]; monoidal
    _ = ((λ_ X).inv ≫ c ▷ X ≫ (α_ X Y X).hom ≫ X ◁ e ≫ (ρ_ X).hom) ≫ u := by
        rw [← whisker_exchange]; monoidal
    _ = u := by rw [h, Category.id_comp]

end MonoidalCategory

/-- A zigzag between images of a monoidal functor. -/
theorem Functor.Monoidal.map_zigzag (F : C ⥤ D) [F.Monoidal] {a b c : C}
    (T : 𝟙_ D ⟶ F.obj b ⊗ F.obj c) (E : F.obj c ⊗ F.obj a ⟶ 𝟙_ D) :
    F.map (λ_ a).inv ≫ (δ F (𝟙_ C) a ≫ (η F ≫ T ≫ μ F b c) ▷ F.obj a ≫ μ F (b ⊗ c) a) ≫
      F.map (α_ b c a).hom ≫ (δ F b (c ⊗ a) ≫ F.obj b ◁ (δ F c a ≫ E ≫ ε F) ≫ μ F b (𝟙_ C)) ≫
        F.map (ρ_ b).hom =
      (λ_ (F.obj a)).inv ≫ T ▷ F.obj a ≫ (α_ _ _ _).hom ≫ F.obj b ◁ E ≫ (ρ_ (F.obj b)).hom := by
  simp only [map_associator, map_leftUnitor_inv, map_rightUnitor, Category.assoc, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, μ_δ_assoc, whiskerRight_ε_η_assoc, whiskerRight_μ_δ_assoc,
    whiskerLeft_ε_η_assoc, whiskerLeft_μ_δ_assoc]

end CategoryTheory
