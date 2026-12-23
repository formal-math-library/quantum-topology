import Mathlib.CategoryTheory.Endofunctor.Algebra
import Mathlib.CategoryTheory.InducedCategory
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open MonoidalCategory

structure Involution (C : Type u₁) [Category.{v₁} C] where
  τ : C ⥤ C
  η : 𝟭 C ≅ τ ⋙ τ
  map_η : ∀ X : C, τ.map (η.hom.app X) = η.hom.app (τ.obj X)

structure SymmetricMonoidalInvolution (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    [SymmetricCategory C] extends Involution C where
  [braided : τ.Braided]
  isMonoidal_η : NatTrans.IsMonoidal η.hom

attribute [instance] SymmetricMonoidalInvolution.braided

namespace Involution

variable {C : Type u₁} [Category.{v₁} C]

structure Equivariance {B : Type u₂} [Category.{v₂} B] (I : Involution B) (J : Involution C)
    (F : B ⥤ C) where
  φ : I.τ ⋙ F ≅ F ⋙ J.τ
  comm : ∀ X : B, F.map (I.η.hom.app X) ≫ φ.hom.app (I.τ.obj X) ≫ J.τ.map (φ.hom.app X) =
    J.η.hom.app (F.obj X)

structure FixedPoint (I : Involution C) where
  obj : C
  θ : obj ≅ I.τ.obj obj
  comp_map_θ : θ.hom ≫ I.τ.map θ.hom = I.η.hom.app obj

def FixedPoint.toCoalgebra {I : Involution C} (P : I.FixedPoint) : Endofunctor.Coalgebra I.τ :=
  ⟨P.obj, P.θ.hom⟩

abbrev FixedPointCategory (I : Involution C) : Type _ :=
  InducedCategory (Endofunctor.Coalgebra I.τ) FixedPoint.toCoalgebra

def FixedPointCategory.forget (I : Involution C) : I.FixedPointCategory ⥤ C :=
  inducedFunctor _ ⋙ Endofunctor.Coalgebra.forget I.τ

end Involution

structure TwistedInvolution (C : Type u₁) [Category.{v₁} C] where
  δ : C ⥤ Cᵒᵖ
  η : 𝟭 C ≅ δ ⋙ δ.leftOp
  map_η : ∀ X : C, η.hom.app (δ.obj X).unop ≫ (δ.map (η.hom.app X)).unop = 𝟙 (δ.obj X).unop

namespace TwistedInvolution

variable {C : Type u₁} [Category.{v₁} C]

structure FixedPoint (D : TwistedInvolution C) where
  obj : C
  θ : obj ≅ (D.δ.obj obj).unop
  comp_map_θ : D.η.hom.app obj ≫ (D.δ.map θ.hom).unop = θ.hom

@[ext]
structure FixedPoint.Hom {D : TwistedInvolution C} (P Q : D.FixedPoint) where
  hom : P.obj ⟶ Q.obj
  w : P.θ.hom = hom ≫ Q.θ.hom ≫ (D.δ.map hom).unop

instance (D : TwistedInvolution C) : Category D.FixedPoint where
  Hom := FixedPoint.Hom
  id P := ⟨𝟙 _, by simp only [Functor.map_id, unop_id, Category.comp_id, Category.id_comp]⟩
  comp f g := ⟨f.hom ≫ g.hom, by
    rw [f.w, g.w]; simp only [Category.assoc, Functor.map_comp, unop_comp]⟩
  id_comp f := FixedPoint.Hom.ext (Category.id_comp f.hom)
  comp_id f := FixedPoint.Hom.ext (Category.comp_id f.hom)
  assoc f g h := FixedPoint.Hom.ext (Category.assoc f.hom g.hom h.hom)

def FixedPoint.forget (D : TwistedInvolution C) : D.FixedPoint ⥤ C where
  obj P := P.obj
  map f := f.hom

end TwistedInvolution

namespace SymmetricMonoidalInvolution

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]

structure Equivariance {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] [SymmetricCategory B]
    (I : SymmetricMonoidalInvolution B) (J : SymmetricMonoidalInvolution C) (F : B ⥤ C)
    [F.Braided] extends I.toInvolution.Equivariance J.toInvolution F where
  isMonoidal_φ : NatTrans.IsMonoidal φ.hom

structure HermitianStructure (I : SymmetricMonoidalInvolution C) (X Xd : C)
    [ExactPairing X Xd] where
  h : I.τ.obj X ≅ Xd
  hermitian : (β_ (I.τ.obj X) X).hom ≫ I.η.hom.app X ▷ I.τ.obj X ≫
      Functor.LaxMonoidal.μ I.τ (I.τ.obj X) X ≫ I.τ.map (h.hom ▷ X ≫ ε_ X Xd) ≫
      Functor.OplaxMonoidal.η I.τ = h.hom ▷ X ≫ ε_ X Xd

end SymmetricMonoidalInvolution

end CategoryTheory
