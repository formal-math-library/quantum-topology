import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Strong monoidal functors

A strong monoidal functor between monoidal categories is a functor `ψ` together with an
isomorphism `ψ₀ : 𝟙 ≅ ψ 𝟙` and isomorphisms `ψ₂ : ψ X ⊗ ψ Y ≅ ψ (X ⊗ Y)`, natural in `X` and
`Y`, that are compatible with the associators and the unitors. Mathlib has these data and
conditions, for a given functor `F`, as the structure `F.CoreMonoidal`, and as the class
`F.Monoidal`. `CategoryTheory.StrongMonoidalFunctor C D` bundles the functor with them, in the
way Mathlib's `LaxMonoidalFunctor` bundles lax monoidal functors.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

/-- A strong monoidal functor from a monoidal category `C` to a monoidal category `D`: a
functor `ψ : C ⥤ D` with isomorphisms `ψ₀ : 𝟙_ D ≅ ψ (𝟙_ C)` and
`ψ₂ X Y : ψ X ⊗ ψ Y ≅ ψ (X ⊗ Y)`, the latter natural in `X` and `Y`, subject to the
associativity condition
`ψ (α_ X Y Z) ∘ ψ₂ (X ⊗ Y) Z ∘ (ψ₂ X Y ⊗ id) = ψ₂ X (Y ⊗ Z) ∘ (id ⊗ ψ₂ Y Z) ∘ α_ (ψ X) (ψ Y) (ψ Z)`
and to the unit conditions `λ_ (ψ X) = ψ (λ_ X) ∘ ψ₂ (𝟙_ C) X ∘ (ψ₀ ⊗ id)` and
`ρ_ (ψ X) = ψ (ρ_ X) ∘ ψ₂ X (𝟙_ C) ∘ (id ⊗ ψ₀)`.

See more: lauda-pfeiffer-open-closed-strings p.45 -/
structure StrongMonoidalFunctor (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] extends C ⥤ D where
  /-- The isomorphisms `ψ₀` (the field `εIso`) and `ψ₂` (the field `μIso`), with the naturality
  of `ψ₂`, the associativity condition and the two unit conditions. -/
  core : toFunctor.CoreMonoidal

end CategoryTheory
