import Mathlib.CategoryTheory.Functor.Basic

/-!
# Cartesian morphisms of a category over another

For a functor `p : F ⥤ C` (a category `F` over `C`), the morphisms of `F` with the strong
lifting property.
-/

namespace CategoryTheory.Functor

variable {C F : Type*} [Category C] [Category F]

/-- A morphism `φ : ξ ⟶ η` of `F` is *cartesian* for `p : F ⥤ C` when for every object `ζ`,
every `ψ : ζ ⟶ η` and every `h : p(ζ) ⟶ p(ξ)` with `p(φ) ∘ h = p(ψ)` there is exactly one
`θ : ζ ⟶ ξ` with `p(θ) = h` and `φ ∘ θ = ψ`. In Mathlib's terms `φ` is strongly cartesian
over `p(φ)`.

See more: schommer-pries-thesis-2d-extended-tqft p.293 -/
def IsCartesianMorphism (p : F ⥤ C) {ξ η : F} (φ : ξ ⟶ η) : Prop :=
  ∀ ⦃ζ : F⦄ (ψ : ζ ⟶ η) (h : p.obj ζ ⟶ p.obj ξ), h ≫ p.map φ = p.map ψ →
    ∃! θ : ζ ⟶ ξ, p.map θ = h ∧ θ ≫ φ = ψ

end CategoryTheory.Functor
