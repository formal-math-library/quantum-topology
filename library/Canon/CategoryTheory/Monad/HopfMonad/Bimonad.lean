/-
Bimonads (opmonoidal monads).
-/
import Mathlib.CategoryTheory.Monad.Basic
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Bimonads

Let `T` be a monad on a monoidal category whose functor is opmonoidal (comonoidal), that is,
an instance of Mathlib's `Functor.OplaxMonoidal`, with comultiplication `δ` and counit `η`.

## Main definitions

* `CategoryTheory.Monad.IsBimonad T`: the unit and the multiplication of `T` are opmonoidal
  natural transformations.
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory
open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : Monad C) [T.toFunctor.OplaxMonoidal]

/-- A **bimonad** (opmonoidal monad) on a monoidal category: a monad `T` with an opmonoidal
structure `(T₂, T₀)` on its functor, here `(δ, η)` of `Functor.OplaxMonoidal`, for which the unit
and the multiplication are opmonoidal natural transformations:
`T₂(X,Y) μ_{X⊗Y} = (μ_X ⊗ μ_Y) T₂(TX,TY) T(T₂(X,Y))`, `T₀ μ_𝟙 = T₀ T(T₀)`,
`T₂(X,Y) η_{X⊗Y} = η_X ⊗ η_Y` and `T₀ η_𝟙 = id`.

See more: bruguieres-virelizier-quantum-double-hopf p.10 -/
class IsBimonad : Prop where
  /-- The unit respects the comultiplications. -/
  unit_δ : ∀ X Y : C, T.η.app (X ⊗ Y) ≫ δ T.toFunctor X Y = T.η.app X ⊗ₘ T.η.app Y
  /-- The unit respects the counits. -/
  unit_counit : T.η.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η T.toFunctor = 𝟙 (𝟙_ C)
  /-- The multiplication respects the comultiplications. -/
  mul_δ : ∀ X Y : C, T.μ.app (X ⊗ Y) ≫ δ T.toFunctor X Y =
    T.map (δ T.toFunctor X Y) ≫ δ T.toFunctor (T.obj X) (T.obj Y) ≫
      (T.μ.app X ⊗ₘ T.μ.app Y)
  /-- The multiplication respects the counits. -/
  mul_counit : T.μ.app (𝟙_ C) ≫ Functor.OplaxMonoidal.η T.toFunctor = T.map (Functor.OplaxMonoidal.η T.toFunctor) ≫ Functor.OplaxMonoidal.η T.toFunctor

end CategoryTheory.Monad
