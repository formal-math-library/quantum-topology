import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Weak equivalences of the Joyal model structure

Joyal's criterion: a map of simplicial sets inducing equivalences of homotopy categories of
maps into every quasicategory.
-/

universe u

open CategoryTheory

namespace Export

/-- A map `f : X ⟶ Y` of simplicial sets is a *categorical equivalence* (a weak equivalence of
the Joyal model structure) if for every quasicategory `Q` precomposition with `f` induces an
equivalence from the homotopy category of `Fun(Y, Q)` to that of `Fun(X, Q)`.

See more: lurie-htt p.112
Convention: Joyal's definition of weak categorical equivalences, with test quasicategories in the universe of `X` and `Y`. -/
def IsJoyalEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (Q : SSet.{u}) [SSet.Quasicategory Q],
    ((SSet.hoFunctor.map ((MonoidalClosed.pre f).app Q)).toFunctor).IsEquivalence

end Export
