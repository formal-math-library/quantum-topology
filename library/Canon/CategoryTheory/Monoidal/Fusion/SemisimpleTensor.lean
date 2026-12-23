import Canon.CategoryTheory.GradedVecCategories
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Semisimple tensor categories

For a set `M` of labels, `Vec_M` is the category of families of finite-dimensional complex vector
spaces indexed by `M`, almost all of them zero; it is a `ℂ`-linear category, the second component
of `CategoryTheory.gradedVecCategories M`.

A tensor category is a category with a product functor `✷`, a unit object, an associativity
isomorphism and two unit isomorphisms subject to the pentagon and triangle equations, that is a
`MonoidalCategory`. It is *semisimple* when its base category is `Vec_M` for some `M` and `✷` is
`ℂ`-bilinear on morphisms. This file defines the type `SemisimpleTensorCategory M` of such
structures on `Vec_M`.
-/

universe w v

open CategoryTheory MonoidalCategory

namespace CategoryTheory

/-- A *semisimple tensor category* with label set `M`: a tensor category whose base category is
`Vec_M`, the second component of `gradedVecCategories M`, of families `(X_a)_{a ∈ M}` of
finite-dimensional complex vector spaces with almost all `X_a` zero, and whose product functor
`✷` is `ℂ`-bilinear on morphisms:
`(λ f + μ f') ✷ g = λ (f ✷ g) + μ (f' ✷ g)` and `f ✷ (λ g + μ g') = λ (f ✷ g) + μ (f ✷ g')`.

The product `✷`, the unit object, the associativity isomorphism `(A ✷ B) ✷ C ≅ A ✷ (B ✷ C)` and
the unit isomorphisms, with the pentagon and triangle equations, form the `MonoidalCategory`
structure that this structure extends. The source's `α_A : A ⟶ A ✷ 1` and `β_A : A ⟶ 1 ✷ A` are
the inverses `(ρ_ A).inv` and `(λ_ A).inv` of Mathlib's unitors.

See more: kitaev-anyons p.100 -/
structure SemisimpleTensorCategory (M : Type w) extends
    MonoidalCategory (gradedVecCategories.{w, v} M).2 where
  /-- The product is `ℂ`-linear in its first argument. -/
  add_smul_tensorHom :
    ∀ {A A' B B' : (gradedVecCategories.{w, v} M).2} (f f' : A ⟶ A') (g : B ⟶ B') (c d : ℂ),
      (c • f + d • f') ⊗ₘ g = c • (f ⊗ₘ g) + d • (f' ⊗ₘ g)
  /-- The product is `ℂ`-linear in its second argument. -/
  tensorHom_add_smul :
    ∀ {A A' B B' : (gradedVecCategories.{w, v} M).2} (f : A ⟶ A') (g g' : B ⟶ B') (c d : ℂ),
      f ⊗ₘ (c • g + d • g') = c • (f ⊗ₘ g) + d • (f ⊗ₘ g')

end CategoryTheory
