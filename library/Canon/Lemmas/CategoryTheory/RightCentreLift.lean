import Canon.CategoryTheory.Monad.CentralHopfMonad

/-!
# Functors to the centre of right half-braidings

* `CategoryTheory.MonoidalOpposite.existsUnique_eq_liftToRightCenter`: they are functors with
  right half-braidings.
-/

namespace CategoryTheory.MonoidalOpposite

open MonoidalCategory

universe v u v' u'

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {D : Type u'} [Category.{v'} D]

/-- A functor to the centre of right half-braidings is the same as a functor `U` to the category
with a right half-braiding on every `U d` that the morphisms `U f` respect. -/
theorem existsUnique_eq_liftToRightCenter (F : D ⥤ (Center Cᴹᵒᵖ)ᴹᵒᵖ) :
    ∃! p : Σ U : D ⥤ C, ∀ d, HalfBraiding ((U ⋙ mopFunctor C).obj d),
      ∃ h, F = liftToRightCenter p.1 p.2 h := by
  refine ⟨⟨F ⋙ unmopFunctor _ ⋙ Center.forget _ ⋙ unmopFunctor C, fun d => (F.obj d).unmop.2⟩,
    ⟨fun f Y => (F.map f).unmop.comm Y, rfl⟩, ?_⟩
  rintro ⟨U, β⟩ ⟨h, rfl⟩
  rfl

end CategoryTheory.MonoidalOpposite
