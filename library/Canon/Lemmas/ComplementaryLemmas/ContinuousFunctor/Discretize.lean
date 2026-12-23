import Canon.Topology.PointedTop

/-!
# Based spaces with the discrete topology

The functor which keeps the points of a based space and gives them the discrete topology.  It does
not carry continuous families of based maps to continuous families.
-/

universe u

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas

/-- The functor which keeps the points of a based space and gives them the discrete topology. -/
def discretize : PointedTop.{u} ⥤ PointedTop.{u} where
  obj X := @PointedTop.mk X ⊥ X.base
  map f := ⟨@ContinuousMap.mk _ _ ⊥ ⊥ f.1 continuous_bot, f.2⟩

end ComplementaryLemmas
