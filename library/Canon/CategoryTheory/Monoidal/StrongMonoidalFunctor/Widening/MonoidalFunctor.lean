import Canon.CategoryTheory.Monoidal.StrongMonoidalFunctor.Sanity
import Canon.CategoryTheory.Monoidal.CategoricalGroup.Basic

/-!
# Strong monoidal functors and `CategoryTheory.MonoidalFunctor`

`CategoryTheory.MonoidalFunctor C D` bundles a functor with Mathlib's class `Functor.Monoidal`,
and `CategoryTheory.StrongMonoidalFunctor C D` bundles it with the structure
`Functor.CoreMonoidal`. The two are in bijection, by maps that keep the functor and the
structure isomorphisms.
-/

namespace CategoryTheory.StrongMonoidalFunctor

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The monoidal functor, in the sense of `CategoryTheory.MonoidalFunctor`, given by a strong
monoidal functor. -/
def toMonoidalFunctor (F : StrongMonoidalFunctor C D) : MonoidalFunctor C D where
  toFunctor := F.toFunctor
  monoidal := F.core.toMonoidal

/-- The strong monoidal functor given by a monoidal functor in the sense of
`CategoryTheory.MonoidalFunctor`. -/
def ofMonoidalFunctor (G : MonoidalFunctor C D) : StrongMonoidalFunctor C D :=
  ofMonoidal G.toFunctor

/-- Strong monoidal functors are the monoidal functors in the sense of
`CategoryTheory.MonoidalFunctor`: the two passages are inverse to each other. -/
theorem ofMonoidalFunctor_toMonoidalFunctor (F : StrongMonoidalFunctor C D)
    (G : MonoidalFunctor C D) :
    ofMonoidalFunctor (toMonoidalFunctor F) = F ∧ toMonoidalFunctor (ofMonoidalFunctor G) = G := by
  refine ⟨rfl, ?_⟩
  cases G with
  | mk G inst => exact congrArg (fun i => MonoidalFunctor.mk G i) (toMonoidal_ofMonoidal G)

end CategoryTheory.StrongMonoidalFunctor
