import Canon.InfinityCat.AlgebraObjects

/-!
# Functors of underlying monoidal infinity-categories

A functor over `N(Fin_*)`, such as a symmetric monoidal functor, induces one of the underlying
monoidal infinity-categories over `N(Δᵒᵖ)`.

## Main definitions

* `FurtherTheory.associativeFunctor F h`: the induced functor.
-/

universe u

open CategoryTheory SSet InfinityCat

namespace FurtherTheory

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {q' : W ⟶ NFin.{u}}

/-- A map over `N(Fin_*)`, restricted along the cut functor to a map of the underlying monoidal
infinity-categories over `N(Δᵒᵖ)`. -/
noncomputable def associativeFunctor (F : V ⟶ W) (h : F ≫ q' = q) :
    associativeMonoidalTotal q ⟶ associativeMonoidalTotal q' :=
  Limits.pullback.lift (Limits.pullback.fst _ _ ≫ F) (Limits.pullback.snd _ _)
    (by rw [Category.assoc, h, Limits.pullback.condition])

end FurtherTheory
