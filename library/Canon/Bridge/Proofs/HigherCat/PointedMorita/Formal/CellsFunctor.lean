import Canon.HigherCat.Adjoints

/-!
# The cells of uple simplicial spaces as a functor

## Main definitions

* `HigherCat.Bridge.cellsFunctor`: the bisimplicial space of `j`- and `(j + 1)`-cells of an n-uple
  simplicial space, as a functor.
-/

universe u

open CategoryTheory

namespace HigherCat.Bridge

/-- The bisimplicial spaces of cells, functorially in the n-uple simplicial space. -/
def cellsFunctor (j N : ℕ) :
    NUpleSimplicialSpace.{u} N ⥤ SimplicialObject (SimplicialObject SSet.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj
      ((prodOpEquiv SimplexCategory).inverse ⋙ (cellIndexFunctor j N).op) ⋙ Functor.curry

end HigherCat.Bridge
