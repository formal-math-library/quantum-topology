/-
The objects of a braided category among its ind-objects given by filtered diagrams.
-/
import Canon.Lemmas.CategoryTheory.IndDiagram.Continuous
import Canon.Lemmas.CategoryTheory.IndDiagram.Monoidal
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# The embedding of a braided category in its filtered diagrams

* `CategoryTheory.IndDiagram.embedMonoidal`, `CategoryTheory.IndDiagram.embedBraided`: the functor
  that regards an object as a diagram with one index is monoidal and braided.
-/

universe v u

namespace CategoryTheory.IndDiagram

open MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The tensor product of two objects, as diagrams. -/
def embedTensor (X Y : C) : embed.obj X ⊗ embed.obj Y ≅ embed.obj (X ⊗ Y) :=
  (((compEmbedIso (curriedTensor C)).app X).app Y).symm

/-- Objects of a monoidal category, as diagrams, are multiplied as before. -/
instance embedMonoidal : (embed (M := C)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := embedTensor
      μIso_hom_natural_left := fun f Z => hom_ext fun _ =>
        congrArg Point.mk ((Category.comp_id (f ▷ Z)).trans (Category.id_comp (f ▷ Z)).symm)
      μIso_hom_natural_right := fun Z f => hom_ext fun _ =>
        congrArg Point.mk ((Category.comp_id (Z ◁ f)).trans (Category.id_comp (Z ◁ f)).symm)
      associativity := fun X Y Z => hom_ext fun _ => congrArg Point.mk
        (show 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _ by simp)
      left_unitality := fun X => hom_ext fun _ => congrArg Point.mk
        (show (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom by simp)
      right_unitality := fun X => hom_ext fun _ => congrArg Point.mk
        (show (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom by simp) }

/-- Objects of a braided category, as diagrams, are braided as before. -/
instance embedBraided [BraidedCategory C] : (embed (M := C)).Braided where
  braided X Y := hom_ext fun _ => congrArg Point.mk
    (show 𝟙 (X ⊗ Y) ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 (Y ⊗ X) by simp)

end CategoryTheory.IndDiagram
