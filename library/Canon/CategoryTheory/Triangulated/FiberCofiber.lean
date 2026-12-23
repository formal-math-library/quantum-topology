import Canon.Algebra.Homology.HomotopyCategory.Additive
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square


universe w u
open CategoryTheory Limits Opposite

namespace SSet

open Simplicial MonoidalCategory

section Sequences

variable {X : SSet.{u}} {x'' x y'' y : X _⦋0⦌} {f'' : Edge x'' y''} {g : Edge y'' y}
  {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}

def IsFiberSequenceSquare (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : Prop :=
  IsZeroVertex X y'' ∧ IsPullbackSquare τ₁ τ₂

def IsCofiberSequence (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) : Prop :=
  IsZeroVertex X y'' ∧ IsPushoutSquare τ₁ τ₂

end Sequences

variable {X : SSet.{u}}

structure Edge.Fiber {x y : X _⦋0⦌} (f : Edge x y) where
  obj : X _⦋0⦌
  zero : X _⦋0⦌
  ι : Edge obj x
  toZero : Edge obj zero
  fromZero : Edge zero y
  diag : Edge obj y
  τ₁ : Edge.CompStruct toZero fromZero diag
  τ₂ : Edge.CompStruct ι f diag
  isFiberSequence : IsFiberSequenceSquare τ₁ τ₂

structure Edge.Cofiber {x x' : X _⦋0⦌} (g : Edge x x') where
  obj : X _⦋0⦌
  zero : X _⦋0⦌
  π : Edge x' obj
  toZero : Edge x zero
  fromZero : Edge zero obj
  diag : Edge x obj
  τ₁ : Edge.CompStruct toZero fromZero diag
  τ₂ : Edge.CompStruct g π diag
  isCofiberSequence : IsCofiberSequence τ₁ τ₂

noncomputable def suspensionSquares (C : SSet.{u}) :
    ((ihom (Δ[1] ⊗ Δ[1])).obj C).Subcomplex :=
  fullSubcomplex _ fun F ↦ ∃ (x'' x y'' y : C _⦋0⦌) (f'' : Edge x'' y'') (g : Edge y'' y)
    (g'' : Edge x'' x) (f : Edge x y) (h : Edge x'' y) (τ₁ : Edge.CompStruct f'' g h)
    (τ₂ : Edge.CompStruct g'' f h), τ₁.simplex = squareTriangle (homOfVertex F) 1 ∧
      τ₂.simplex = squareTriangle (homOfVertex F) 0 ∧ IsZeroVertex C x ∧
      IsZeroVertex C y'' ∧ IsPushoutSquare τ₁ τ₂

end SSet

namespace CategoryTheory

namespace Square

variable {C : Type*} [Category* C]

def IsFiberSequence (sq : Square C) : Prop := IsZero sq.X₃ ∧ sq.IsPullback

def IsCofiberSequence (sq : Square C) : Prop := IsZero sq.X₃ ∧ sq.IsPushout

end Square

namespace Limits

variable {C : Type*} [Category* C]

structure Fiber {X Y : C} (g : X ⟶ Y) where
  obj : C
  zero : C
  ι : obj ⟶ X
  toZero : obj ⟶ zero
  fromZero : zero ⟶ Y
  w : ι ≫ g = toZero ≫ fromZero
  isFiberSequence : (Square.mk ι toZero g fromZero w).IsFiberSequence

structure Cofiber {X Y : C} (g : X ⟶ Y) where
  obj : C
  zero : C
  π : Y ⟶ obj
  toZero : X ⟶ zero
  fromZero : zero ⟶ obj
  w : g ≫ π = toZero ≫ fromZero
  isCofiberSequence : (Square.mk g toZero π fromZero w).IsCofiberSequence

end Limits

section Boundary

variable {C : Type*} [Category* C] {A : Type*} [Category* A]

def cohomologyBoundary (S : C ⥤ C) (H : ℤ → Cᵒᵖ ⥤ A) (δ : ∀ n, H n ≅ S.op ⋙ H (n + 1))
    {C' C'' : C} (c : C'' ⟶ S.obj C') (n : ℤ) :
    (H n).obj (op C') ⟶ (H (n + 1)).obj (op C'') :=
  (δ n).hom.app (op C') ≫ (H (n + 1)).map c.op

namespace Pretriangulated

variable [HasShift C ℤ]

def cohomologyBoundary (H : ℤ → Cᵒᵖ ⥤ A)
    (δ : ∀ n, H n ≅ (shiftFunctor C (1 : ℤ)).op ⋙ H (n + 1)) (T : Triangle C) (n : ℤ) :
    (H n).obj (op T.obj₁) ⟶ (H (n + 1)).obj (op T.obj₃) :=
  _root_.CategoryTheory.cohomologyBoundary (shiftFunctor C (1 : ℤ)) H δ T.mor₃ n

variable [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

def distCohomologyBoundary (H : ℤ → Cᵒᵖ ⥤ A)
    (δ : ∀ n, H n ≅ (shiftFunctor C (1 : ℤ)).op ⋙ H (n + 1)) (T : Triangle C)
    (_hT : T ∈ distTriang C) (n : ℤ) :
    (H n).obj (op T.obj₁) ⟶ (H (n + 1)).obj (op T.obj₃) :=
  _root_.CategoryTheory.cohomologyBoundary (shiftFunctor C (1 : ℤ)) H δ T.mor₃ n

end Pretriangulated

end Boundary

end CategoryTheory

namespace DerivedCategory

variable (A : Type*) [Category* A] [Abelian A] [HasDerivedCategory.{w} A]

/-- An object of the derived category of an abelian category `A` is *perfect* when it is
isomorphic to a bounded complex of finitely generated projective objects of `A`. An object is
finitely generated when it is not the union of a directed family of proper subobjects. In a
category of finite-dimensional modules every object is finitely generated, so the perfect objects
are those of finite projective dimension. For sheaves on a scheme, where projective objects are
rare, this is not the local notion of a perfect complex. -/
def perfect : ObjectProperty (DerivedCategory A) :=
  fun X ↦ ∃ K : CochainComplex A ℤ, CochainComplex.bounded A K ∧
    (∀ i, Projective (K.X i) ∧ IsCompactElement (⊤ : Subobject (K.X i))) ∧
    Nonempty (Q.obj K ≅ X)

end DerivedCategory

namespace AlgebraicGeometry.Scheme

variable (X : Scheme.{u}) [HasDerivedCategory.{w} X.Modules]

def boundedCoherent : ObjectProperty (DerivedCategory X.Modules) :=
  fun K ↦
    (DerivedCategory.TStructure.t : Triangulated.TStructure (DerivedCategory X.Modules)).bounded
      K ∧
    ∀ n : ℤ, SheafOfModules.IsFinitePresentation (R := X.ringCatSheaf)
      ((DerivedCategory.homologyFunctor X.Modules n).obj K)

abbrev BoundedCoherent : Type _ := (boundedCoherent X).FullSubcategory

end AlgebraicGeometry.Scheme
