/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Center.lean
  Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison
-/
import Mathlib.CategoryTheory.Monoidal.Functor

universe u v

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable {T : Type u} [Category.{v} T] [MonoidalCategory T]

structure TwistedHalfBraiding (Φ : T ⥤ T) [Φ.Monoidal] (X : T) where
  β : ∀ U, X ⊗ U ≅ Φ.obj U ⊗ X
  monoidal : ∀ U U', (β (U ⊗ U')).hom = (α_ _ _ _).inv ≫ ((β U).hom ▷ U') ≫ (α_ _ _ _).hom ≫
    (Φ.obj U ◁ (β U').hom) ≫ (α_ _ _ _).inv ≫ (Functor.LaxMonoidal.μ Φ U U' ▷ X)
  naturality : ∀ {U U'} (f : U ⟶ U'), (X ◁ f) ≫ (β U').hom = (β U).hom ≫ (Φ.map f ▷ X)

def TwistedCenter (Φ : T ⥤ T) [Φ.Monoidal] : Type (max u v) := Σ X : T, TwistedHalfBraiding Φ X

@[ext] structure TwistedCenter.Hom {Φ : T ⥤ T} [Φ.Monoidal] (A B : TwistedCenter Φ) where
  f : A.1 ⟶ B.1
  comm : ∀ U, (f ▷ U) ≫ (B.2.β U).hom = (A.2.β U).hom ≫ (Φ.obj U ◁ f)

instance (Φ : T ⥤ T) [Φ.Monoidal] : Category (TwistedCenter Φ) where
  Hom := TwistedCenter.Hom
  id A := ⟨𝟙 A.1, fun U => by
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]⟩
  comp f g := ⟨f.f ≫ g.f, fun U => by
    simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, g.comm, reassoc_of% f.comm]⟩
  id_comp f := TwistedCenter.Hom.ext (Category.id_comp f.f)
  comp_id f := TwistedCenter.Hom.ext (Category.comp_id f.f)
  assoc f g h := TwistedCenter.Hom.ext (Category.assoc f.f g.f h.f)

def Functor.monoidalPow (F : T ⥤ T) : ℕ → T ⥤ T
  | 0 => 𝟭 T
  | m + 1 => F.monoidalPow m ⋙ F

instance Functor.monoidalPow.monoidal (F : T ⥤ T) [F.Monoidal] : ∀ m, (F.monoidalPow m).Monoidal
  | 0 => inferInstanceAs (𝟭 T).Monoidal
  | m + 1 => letI := monoidal F m; inferInstanceAs (F.monoidalPow m ⋙ F).Monoidal

end CategoryTheory
