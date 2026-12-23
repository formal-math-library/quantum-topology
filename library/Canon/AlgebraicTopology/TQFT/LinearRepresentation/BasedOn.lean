import Canon.AlgebraicTopology.TQFT.LinearRepresentation
import Canon.RingTheory.Frobenius.Comultiplication
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Functor


open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

noncomputable section

universe v u₁ v₁

namespace CategoryTheory.LinearRepresentation

variable {K : Type v} [Field K] {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]
  [SymmetricCategory V]

def IsBasedOn (Z : LinearRepresentation K V) {Y : V} (m : Y ⊗ Y ⟶ Y) (e : 𝟙_ V ⟶ Y)
    (c : Y ⟶ 𝟙_ V) (A : Type*) [CommRing A] [Algebra K A] (τ : A →ₗ[K] K) : Prop :=
  ∃ f : Z.toFunctor.obj Y ≃ₗ[K] A,
    (∀ x y : Z.toFunctor.obj Y,
      f ((μ Z.toFunctor Y Y ≫ Z.toFunctor.map m).hom (x ⊗ₜ[K] y)) = f x * f y) ∧
    f ((ε Z.toFunctor ≫ Z.toFunctor.map e).hom (1 : K)) = 1 ∧
    ∀ x, τ (f x) = (Z.toFunctor.map c ≫ η Z.toFunctor).hom x

def IsSimple (Z : LinearRepresentation K V) {Y : V} (m : Y ⊗ Y ⟶ Y) (e : 𝟙_ V ⟶ Y)
    (c : Y ⟶ 𝟙_ V) : Prop :=
  ∃ l : Kˣ, IsBasedOn Z m e c K (LinearMap.oneDimFrobeniusCounit l)

def IsNilpotent (Z : LinearRepresentation K V) {Y : V} (m : Y ⊗ Y ⟶ Y) (e : 𝟙_ V ⟶ Y)
    (c : Y ⟶ 𝟙_ V) : Prop :=
  ∃ (A : Type v) (_ : CommRing A) (_ : Algebra K A) (τ : A →ₗ[K] K),
    LinearMap.IsNilpotentFrobenius K τ ∧ IsBasedOn Z m e c A τ

end CategoryTheory.LinearRepresentation
