/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/CategoryTheory/Monoidal/Category.lean
  Copyright (c) 2018 Michael Jendrusch. Authors: Michael Jendrusch, Kim Morrison, Bhavik Mehta, Jakob von Raumer
-/
import Canon.CategoryTheory.Monoidal.Fusion.Grothendieck
import Canon.CategoryTheory.Dagger.Basic
import Mathlib.Data.Complex.Basic


noncomputable section

universe v u

namespace CategoryTheory.MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

def vacuumSplitRight (a : C) : a ⟶ a ⊗ 𝟙_ C := (ρ_ a).inv

def vacuumSplitLeft (a : C) : a ⟶ 𝟙_ C ⊗ a := (λ_ a).inv

structure QuadrilateralEquations (F : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z))
    (αm : ∀ X : C, X ⟶ X ⊗ 𝟙_ C) (βm : ∀ X : C, X ⟶ 𝟙_ C ⊗ X) : Prop where
  F_left {X X' : C} (f : X ⟶ X') (Y Z : C) :
    f ▷ Y ▷ Z ≫ (F X' Y Z).hom = (F X Y Z).hom ≫ f ▷ (Y ⊗ Z)
  F_middle (X : C) {Y Y' : C} (f : Y ⟶ Y') (Z : C) :
    (X ◁ f) ▷ Z ≫ (F X Y' Z).hom = (F X Y Z).hom ≫ X ◁ f ▷ Z
  F_right (X Y : C) {Z Z' : C} (f : Z ⟶ Z') :
    (X ⊗ Y) ◁ f ≫ (F X Y Z').hom = (F X Y Z).hom ≫ X ◁ Y ◁ f
  α_natural {X X' : C} (f : X ⟶ X') : f ≫ αm X' = αm X ≫ f ▷ 𝟙_ C
  β_natural {X X' : C} (f : X ⟶ X') : f ≫ βm X' = βm X ≫ 𝟙_ C ◁ f

section Preadditive

variable [Preadditive C]

def PentagonEquation (F : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z)) : Prop :=
  ∀ (x y z w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ ((x ⊗ y) ⊗ z) ⊗ w),
    ψ ≫ (F x y z).hom ▷ w ≫ (F x (y ⊗ z) w).hom ≫ x ◁ (F y z w).hom =
      ψ ≫ (F (x ⊗ y) z w).hom ≫ (F x y (z ⊗ w)).hom

structure TriangleEquations (F : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ≅ X ⊗ (Y ⊗ Z))
    (αm : ∀ X : C, X ⟶ X ⊗ 𝟙_ C) (βm : ∀ X : C, X ⟶ 𝟙_ C ⊗ X) : Prop where
  middle (x w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ x ⊗ w) :
    ψ ≫ αm x ▷ w ≫ (F x (𝟙_ C) w).hom = ψ ≫ x ◁ βm w
  left (x w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ x ⊗ w) :
    ψ ≫ βm x ▷ w ≫ (F (𝟙_ C) x w).hom = βm u.1.out ≫ 𝟙_ C ◁ ψ
  right (x w : C) (u : SimpleClass C) (ψ : u.1.out ⟶ x ⊗ w) :
    ψ ≫ x ◁ αm w ≫ (F x w (𝟙_ C)).inv = αm u.1.out ≫ ψ ▷ 𝟙_ C

variable [DaggerCategory C]

def splitFuseSum [Fintype (SimpleClass C)] (a b : C) {ι : SimpleClass C → Type*}
    [∀ c, Fintype (ι c)] (ψ : ∀ c, ι c → (c.1.out ⟶ a ⊗ b)) : a ⊗ b ⟶ a ⊗ b :=
  ∑ c, ∑ j, (ψ c j)† ≫ ψ c j

variable [Linear ℂ C]

end Preadditive

section Linear

variable [Preadditive C] [Linear ℂ C]

abbrev multiParticleSpace (as bs : List C) : Type _ :=
  DirectSum (SimpleClass C) fun c =>
    TensorProduct ℂ (c.1.out ⟶ tensorList as) (tensorList bs ⟶ c.1.out)

end Linear

end CategoryTheory.MonoidalCategory
