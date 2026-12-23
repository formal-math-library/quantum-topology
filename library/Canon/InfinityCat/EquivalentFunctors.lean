import Canon.AlgebraicTopology.Quasicategory.Colimit

/-!
# Naturally equivalent functors

Functors between infinity-categories are maps of simplicial sets.  The functors from `C` to `D`
are the vertices of `Fun(C, D) = (ihom C).obj D`, and two of them are naturally equivalent when
they are equivalent as objects of that infinity-category.

## Main definition

* `InfinityCat.AreEquivalentFunctors F G`: the functors `F` and `G` are naturally equivalent.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed SSet

namespace InfinityCat

/-- The functors `F, G : C ⟶ D` are *naturally equivalent*: the vertices that they give in
`Fun(C, D)` are isomorphic in the homotopy category of `Fun(C, D)`.  When `D` is an
infinity-category so is `Fun(C, D)`, and these are the objects joined by an equivalence.

See more: lurie-htt p.57
Convention: `D` is any simplicial set, the source's being the infinity-categories among them; for others the same condition on the homotopy category of the simplicial set of maps is the default. -/
def AreEquivalentFunctors {C D : SSet.{u}} (F G : C ⟶ D) : Prop :=
  Nonempty ((hoFunctor.obj.equiv _).symm (diagramVertex F) ≅
    (hoFunctor.obj.equiv _).symm (diagramVertex G))

end InfinityCat
