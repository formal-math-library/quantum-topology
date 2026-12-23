/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Category/AlgCat/Basic.lean
  Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison
-/
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Prod
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

open CategoryTheory

universe v u

variable (R : Type u) [CommRing R]

structure LieAlgCat where
  carrier : Type v
  [isLieRing : LieRing carrier]
  [isLieAlgebra : LieAlgebra R carrier]

attribute [instance] LieAlgCat.isLieRing LieAlgCat.isLieAlgebra

namespace LieAlgCat

instance : CoeSort (LieAlgCat.{v} R) (Type v) := ⟨LieAlgCat.carrier⟩

attribute [coe] LieAlgCat.carrier

abbrev of (X : Type v) [LieRing X] [LieAlgebra R X] : LieAlgCat.{v} R := ⟨X⟩

variable {R}

@[ext]
structure Hom (A B : LieAlgCat.{v} R) where
  hom' : A →ₗ⁅R⁆ B

instance instCategory : Category (LieAlgCat.{v} R) where
  Hom A B := Hom A B
  id _ := ⟨LieHom.id⟩
  comp f g := ⟨g.hom'.comp f.hom'⟩
  id_comp f := Hom.ext (LieHom.comp_id f.hom')
  comp_id f := Hom.ext (LieHom.id_comp f.hom')
  assoc _ _ _ := rfl

instance instConcreteCategoryLieHom : ConcreteCategory (LieAlgCat.{v} R) (· →ₗ⁅R⁆ ·) where
  hom := Hom.hom'
  ofHom := Hom.mk

abbrev Hom.hom {A B : LieAlgCat.{v} R} (f : Hom A B) :=
  ConcreteCategory.hom (C := LieAlgCat R) f

abbrev ofHom {A B : Type v} [LieRing A] [LieAlgebra R A] [LieRing B] [LieAlgebra R B]
    (f : A →ₗ⁅R⁆ B) : of R A ⟶ of R B :=
  ConcreteCategory.ofHom (C := LieAlgCat R) f

instance hasForgetToModule : HasForget₂ (LieAlgCat.{v} R) (ModuleCat.{v} R) where
  forget₂ :=
    { obj := fun A ↦ ModuleCat.of R A
      map := fun f ↦ ModuleCat.ofHom f.hom.toLinearMap }

@[simp]
lemma hom_id {A : LieAlgCat.{v} R} : (𝟙 A : A ⟶ A).hom = LieHom.id := rfl

@[simp]
lemma hom_comp {A B C : LieAlgCat.{v} R} (f : A ⟶ B) (g : B ⟶ C) :
    (f ≫ g).hom = g.hom.comp f.hom := rfl

@[ext]
lemma hom_ext {A B : LieAlgCat.{v} R} {f g : A ⟶ B} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
lemma hom_ofHom {X Y : Type v} [LieRing X] [LieAlgebra R X] [LieRing Y] [LieAlgebra R Y]
    (f : X →ₗ⁅R⁆ Y) : (ofHom f).hom = f := rfl

@[simp]
lemma ofHom_hom {A B : LieAlgCat.{v} R} (f : A ⟶ B) : ofHom (Hom.hom f) = f := rfl

section Products

open Limits

def binaryProductFan (A B : LieAlgCat.{v} R) : BinaryFan A B :=
  BinaryFan.mk (P := of R (A × B)) (ofHom (LieHom.fst R A B)) (ofHom (LieHom.snd R A B))

def isLimitBinaryProductFan (A B : LieAlgCat.{v} R) : IsLimit (binaryProductFan A B) :=
  BinaryFan.IsLimit.mk _ (fun f g ↦ ⟨f.hom.prod g.hom⟩) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ _ _ h₁ h₂ ↦ hom_ext <| LieHom.ext fun x ↦
      Prod.ext (congrArg (fun h : _ ⟶ A ↦ h.hom x) h₁) (congrArg (fun h : _ ⟶ B ↦ h.hom x) h₂)

instance hasBinaryProducts : HasBinaryProducts (LieAlgCat.{v} R) :=
  @hasBinaryProducts_of_hasLimit_pair _ _ fun {A B} ↦ HasLimit.mk
    ⟨_, (IsLimit.equivOfNatIsoOfIso (diagramIsoPair (pair A B)).symm _ _
      (Cone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩ <;> rfl))) (isLimitBinaryProductFan A B)⟩

instance hasBinaryProductsCosimplicialObject :
    HasBinaryProducts (CosimplicialObject (LieAlgCat.{v} R)) :=
  inferInstanceAs (HasLimitsOfShape (Discrete WalkingPair) (SimplexCategory ⥤ LieAlgCat.{v} R))

end Products

end LieAlgCat
