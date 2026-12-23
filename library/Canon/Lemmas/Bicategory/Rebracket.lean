/-
Transformations between composites of three homomorphisms.
-/
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Transformations between composites of three homomorphisms

The two composites of three homomorphisms of bicategories have the same values, but their
constraints are written differently. So a transformation to or from one of them is also one to or
from the other, with the same components and the same naturality cells.

* `CategoryTheory.Pseudofunctor.StrongTrans.rebracketSource`,
  `CategoryTheory.Pseudofunctor.StrongTrans.rebracketTarget`: the transformations.
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {D : Type u₄} [Bicategory.{w₄, v₄} D]
  (P : A ⥤ᵖ B) (Q : B ⥤ᵖ C) (T : C ⥤ᵖ D)

/-- The constraint of a composite of three homomorphisms at an object. -/
theorem comp_comp_mapId (a : A) : (P.comp (Q.comp T)).mapId a = ((P.comp Q).comp T).mapId a :=
  Iso.ext ((T.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _)).symm

/-- The constraint of a composite of three homomorphisms at a composite. -/
theorem comp_comp_mapComp {a b c : A} (f : a ⟶ b) (g : b ⟶ c) :
    (P.comp (Q.comp T)).mapComp f g = ((P.comp Q).comp T).mapComp f g :=
  Iso.ext ((T.map₂_comp _ _ =≫ _).trans (Category.assoc _ _ _)).symm

variable {P Q T} {F : A ⥤ᵖ D}

/-- A transformation from a composite of three homomorphisms, with other brackets. -/
def StrongTrans.rebracketSource (σ : (P.comp Q).comp T ⟶ F) : P.comp (Q.comp T) ⟶ F where
  app := σ.app
  naturality f := σ.naturality f
  naturality_naturality η := σ.naturality_naturality η
  naturality_id a := by
    rw [comp_comp_mapId]
    exact σ.naturality_id a
  naturality_comp f g := by
    rw [comp_comp_mapComp]
    exact σ.naturality_comp f g

/-- A transformation to a composite of three homomorphisms, with other brackets. -/
def StrongTrans.rebracketTarget (σ : F ⟶ (P.comp Q).comp T) : F ⟶ P.comp (Q.comp T) where
  app := σ.app
  naturality f := σ.naturality f
  naturality_naturality η := σ.naturality_naturality η
  naturality_id a := by
    rw [comp_comp_mapId]
    exact σ.naturality_id a
  naturality_comp f g := by
    rw [comp_comp_mapComp]
    exact σ.naturality_comp f g

end CategoryTheory.Pseudofunctor
