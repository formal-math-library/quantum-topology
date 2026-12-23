import Mathlib.CategoryTheory.Functor.Basic
import Mathlib.Topology.Order

/-!
# Continuous functors between topological categories

A topological category has a topology on each of its sets of morphisms. Where the sets of morphisms
of `D` are discrete, every functor on `D` is continuous.

## Main definitions

* `CategoryTheory.Functor.ContinuousOnHoms`: the continuous functors.
-/

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {D : Type u₁} [Category.{v₁} D] [∀ d e : D, TopologicalSpace (d ⟶ e)]
  {V : Type u₂} [Category.{v₂} V] [∀ a b : V, TopologicalSpace (a ⟶ b)]

/-- A functor `X : D ⥤ V` between categories whose sets of morphisms are spaces is *continuous* if
the maps `D(d, e) → V(X(d), X(e))` are.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, §1, unnumbered (p. 7,
prose, before Definition 1.1). -/
def ContinuousOnHoms (X : D ⥤ V) : Prop :=
  ∀ d e : D, Continuous fun f : d ⟶ e => X.map f

/-- On a category with discrete sets of morphisms every functor is continuous. -/
theorem continuousOnHoms_of_discreteTopology [∀ d e : D, DiscreteTopology (d ⟶ e)] (X : D ⥤ V) :
    X.ContinuousOnHoms :=
  fun _ _ => continuous_of_discreteTopology

end CategoryTheory.Functor
