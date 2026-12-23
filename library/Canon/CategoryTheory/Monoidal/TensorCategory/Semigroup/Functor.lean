import Canon.Lemmas.Links2.Semigroupal.Examples

/-!
# Functors of semigroup categories

A semigroup category is a monoidal category without its unit. A semigroup functor carries tensor
products to tensor products, compatibly with the associativity constraints: it is a monoidal functor
without its condition on units.

## Main definitions

* `ComplementaryLemmas.SemigroupFunctor F`: the structure of a semigroup functor on a functor `F`.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory
open CategoryTheory.SemigroupCategory (tensor associator)
open scoped CategoryTheory.Prod

namespace ComplementaryLemmas

/-- A monoidal category, without its unit, is a semigroup category. -/
instance (priority := low) semigroupCategoryOfMonoidal (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] : SemigroupCategory C :=
  SemigroupCategory.ofMonoidal C

/-- The structure of a **semigroup functor** on a functor `F` between semigroup categories: a
natural isomorphism `F(X) ⊗ F(Y) ≅ F(X ⊗ Y)` such that the two ways from `(F(X) ⊗ F(Y)) ⊗ F(Z)` to
`F(X ⊗ (Y ⊗ Z))` agree. Nothing is said about units, which need not exist.
See more: Etingof–Gelaki–Nikshych–Ostrik, Tensor categories, Definition 2.4.1 without the unit. -/
class SemigroupFunctor {C : Type u₁} [Category.{v₁} C] [SemigroupCategory C] {D : Type u₂}
    [Category.{v₂} D] [SemigroupCategory D] (F : C ⥤ D) where
  /-- The natural isomorphism `F(X) ⊗ F(Y) ≅ F(X ⊗ Y)`. -/
  tensorIso : F.prod F ⋙ tensor ≅ tensor ⋙ F
  associativity (X Y Z : C) :
    tensor.map (tensorIso.hom.app (X, Y) ×ₘ 𝟙 (F.obj Z)) ≫
        tensorIso.hom.app (tensor.obj (X, Y), Z) ≫ F.map (associator X Y Z).hom =
      (associator (F.obj X) (F.obj Y) (F.obj Z)).hom ≫
        tensor.map (𝟙 (F.obj X) ×ₘ tensorIso.hom.app (Y, Z)) ≫
          tensorIso.hom.app (X, tensor.obj (Y, Z))

/-- A monoidal functor is a semigroup functor. -/
instance SemigroupFunctor.ofMonoidal {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] :
    SemigroupFunctor F where
  tensorIso := Functor.Monoidal.μNatIso F
  associativity X Y Z := by
    have h := Functor.LaxMonoidal.associativity F X Y Z
    rw [← tensorHom_id, ← id_tensorHom] at h
    exact h

end ComplementaryLemmas
