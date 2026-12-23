import Canon.AlgebraicTopology.TQFT.LinearRepresentation
import Canon.RingTheory.Frobenius.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct

noncomputable section

universe v u₁ v₁

namespace CategoryTheory.LinearRepresentation

section

variable {K : Type v} [Field K] {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]
  [SymmetricCategory V]

/-- `f : Z(Y) ≅ A` carries product `Z(m)`, unit `Z(e)`, counit `Z(c)` to those of `(A, τ)`, for
an object `Y` of `V` and bordisms `m : Y ⊔ Y → Y`, `e : ∅ → Y`, `c : Y → ∅`. In the source `Y`
is the circle and `m`, `e`, `c` are the pair of pants `Σ_β`, the disc `Σ_g` and the co-disc
`Σ_f`; the statement that uses this notion names them in its bordism category.
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §5,
proof of Theorem 3.
Catalogue: qt-con-inverse-functor-g-frob-k-tqft-k. -/
def IsFrobeniusEquiv (Z : LinearRepresentation K V) {A : Type*} [CommRing A] [Algebra K A]
    (τ : A →ₗ[K] K) {Y : V} (m : Y ⊗ Y ⟶ Y) (e : 𝟙_ V ⟶ Y) (c : Y ⟶ 𝟙_ V)
    (f : Z.toFunctor.obj Y ≃ₗ[K] A) : Prop :=
  (∀ x y, f ((μ Z.toFunctor Y Y ≫ Z.toFunctor.map m).hom (x ⊗ₜ[K] y)) = f x * f y) ∧
    f ((ε Z.toFunctor ≫ Z.toFunctor.map e).hom (1 : K)) = 1 ∧
    ∀ x, τ (f x) = (Z.toFunctor.map c ≫ η Z.toFunctor).hom x

end

/-- Abrams' quasi-inverse `G : Frob/K ⥤ Repr_K(V)` through the object `Y` and the bordisms
`m : Y ⊔ Y → Y`, `e : ∅ → Y`, `c : Y → ∅` of `V`: a functor together with one family
`f_A : G(A, f)(Y) ≅ A`, chosen before any morphism, with `m ↦` product, `e ↦` unit, `c ↦ f`,
and `f_B ∘ G(φ)_Y = φ ∘ f_A`, i.e. `G(φ)_Y = f_B⁻¹ ∘ φ ∘ f_A`. The morphisms of `Repr_K(V)` are
the monoidal natural transformations (`CategoryTheory.BraidedFunctor.Hom`).
See more: Abrams, Two-dimensional topological quantum field theories and Frobenius algebras, §5,
proof of Theorem 3 (p. 14).
Catalogue: qt-con-inverse-functor-g-frob-k-tqft-k. -/
structure OfFrobenius (K : Type v) [Field K] {V : Type u₁} [Category.{v₁} V] [MonoidalCategory V]
    [SymmetricCategory V] {Y : V} (m : Y ⊗ Y ⟶ Y) (e : 𝟙_ V ⟶ Y) (c : Y ⟶ 𝟙_ V) where
  /-- The functor `G`. -/ functor : CommFrobeniusAlgebra.{v, v} K ⥤ LinearRepresentation K V
  map_app : ∃ f : ∀ A : CommFrobeniusAlgebra.{v, v} K, (functor.obj A).toFunctor.obj Y ≃ₗ[K] A,
    (∀ A, IsFrobeniusEquiv (functor.obj A) A.form m e c (f A)) ∧
    ∀ {A B : CommFrobeniusAlgebra.{v, v} K} (φ : A ⟶ B) x,
      f B (((functor.map φ).hom.app Y).hom x) = φ.toAlgEquiv (f A x)

end CategoryTheory.LinearRepresentation
