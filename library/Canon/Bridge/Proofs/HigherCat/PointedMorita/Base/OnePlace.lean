import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.Cells

/-!
# Levels at one place followed by zeros

The bisimplicial space of a simplicial object of multisimplicial spaces with the indices after the
second at `⦋0⦌`.

## Main definitions

* `HigherCat.Bridge.onePlace`, `onePlaceEach`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

/-- A simplex followed by the zero multi-index. -/
abbrev onePlace (n : ℕ) : SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) :=
  Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n

/-- The bisimplicial space of a simplicial object with the indices after the second at `⦋0⦌`. -/
abbrev onePlaceEach (n : ℕ) :
    SimplicialObject (NUpleSimplicialSpace.{u} (n + 1)) ⥤
      SimplicialObject (SimplicialObject SSet.{u}) :=
  (Functor.whiskeringRight _ _ _).obj ((Functor.whiskeringLeft _ _ _).obj (onePlace n).op)

end HigherCat.Bridge
