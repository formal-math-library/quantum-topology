import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-!
# Whiskering a strong transformation with a pseudofunctor

A strong transformation `η : F ⟶ G` of pseudofunctors on `B` gives one of the composites with a
pseudofunctor `K` into `B`, with the same components.

## Main definitions

* `CategoryTheory.Pseudofunctor.StrongTrans.compLeft K η`.
-/

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u₃} [Bicategory.{w₃, v₃} C] {F G : B ⥤ᵖ C}

/-- A strong transformation, whiskered with a pseudofunctor into its source. -/
def compLeft (K : A ⥤ᵖ B) (η : StrongTrans F G) : StrongTrans (K.comp F) (K.comp G) where
  app a := η.app (K.obj a)
  naturality f := η.naturality (K.map f)
  naturality_naturality τ := η.naturality_naturality (K.map₂ τ)
  naturality_id a :=
    have h : (η.naturality (K.map (𝟙 a))).hom ≫
        η.app (K.obj a) ◁ (G.map₂ (K.mapId a).hom ≫ (G.mapId _).hom) =
        (F.map₂ (K.mapId a).hom ≫ (F.mapId _).hom) ▷ η.app (K.obj a) ≫
          (λ_ (η.app (K.obj a))).hom ≫ (ρ_ (η.app (K.obj a))).inv := by
      simp [← η.naturality_naturality_assoc, η.naturality_id]
    h
  naturality_comp {a b c} f g :=
    have h : (η.naturality (K.map (f ≫ g))).hom ≫
        η.app (K.obj a) ◁ (G.map₂ (K.mapComp f g).hom ≫ (G.mapComp (K.map f) (K.map g)).hom) =
        (F.map₂ (K.mapComp f g).hom ≫ (F.mapComp (K.map f) (K.map g)).hom) ▷ η.app (K.obj c) ≫
          (α_ _ _ _).hom ≫ F.map (K.map f) ◁ (η.naturality (K.map g)).hom ≫
            (α_ _ _ _).inv ≫ (η.naturality (K.map f)).hom ▷ G.map (K.map g) ≫
              (α_ _ _ _).hom := by
      simp [← η.naturality_naturality_assoc, η.naturality_comp]
    h

end CategoryTheory.Pseudofunctor.StrongTrans
