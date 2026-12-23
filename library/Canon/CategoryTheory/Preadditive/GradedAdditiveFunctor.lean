/-
Graded additive functors between graded preadditive categories, as bundled functors.
-/
import Canon.CategoryTheory.Preadditive.Graded

/-!
# Graded additive functors

A graded additive functor between categories whose hom groups are graded by the integers is an
additive functor that sends morphisms of degree `s` to morphisms of degree `s`.

## Main definition

* `CategoryTheory.GradedAdditiveFunctor C D`: the graded additive functors from `C` to `D`.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

open GradedPreadditive

/-- A graded additive functor from `C` to `D`, two categories whose hom groups are graded abelian
groups: a functor `F : C ⥤ D` that is additive, that is, a homomorphism of groups on every hom
group, and that respects degrees, that is, maps the morphisms of degree `s` from `X` to `Y` to
morphisms of degree `s` from `F X` to `F Y`, for all objects `X`, `Y` of `C` and every integer
`s`.

The source takes `C` and `D` graded additive.  Direct sums and a zero object are not needed to
state the definition, and an additive functor preserves those that exist.

See more: lauda-categorification-quantum-sl2 p.25 -/
structure GradedAdditiveFunctor (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [GradedPreadditive C] (D : Type u₂) [Category.{v₂} D] [Preadditive D] [GradedPreadditive D]
    extends C ⥤ D where
  /-- The functor is additive on every hom group. -/
  map_add : ∀ {X Y : C} (f g : X ⟶ Y), map (f + g) = map f + map g
  /-- The functor respects degrees. -/
  map_mem : ∀ {X Y : C} {s : ℤ} {f : X ⟶ Y},
    f ∈ homDeg X Y s → map f ∈ homDeg (obj X) (obj Y) s

end CategoryTheory
