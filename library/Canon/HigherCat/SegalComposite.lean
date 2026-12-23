import Canon.Lemmas.HigherCat.FibreCategory

/-!
# The composite of two arrows of an n-fold Segal space, `n ≥ 2`

Two composable arrows are the short edges of a triangle, uniquely up to a unique isomorphism;
their composite is its long edge, functorially in both arrows.

## Main definitions

* `HigherCat.NUpleSimplicialSpace.horizontalComp`: composition, as a functor on pairs.
-/

universe u

open CategoryTheory

namespace HigherCat

namespace NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X)

/-- Horizontal composition of arrows and 2-morphisms, from the pairs of an arrow from `x` to
`y` and one from `y` to `z` to the arrows from `x` to `z`: the functor of the two short edges on
triangles over `x, y, z` is an equivalence by the Segal condition, and composition is an inverse
of it followed by the long edge.

See more: calaque-scheimbauer-infinity-n-cobordisms p.14
See more: lurie-classification-tft-cobordism-hypothesis p.41
Convention: the inverse equivalence is a choice; every triangle has its long edge isomorphic to the composite of its short edges, naturally, so other choices give isomorphic functors. The triangles are taken over the fixed middle vertex `y`, that is, in the fibre of the space of triangles over the three vertices. -/
noncomputable def horizontalComp (x y z : X.Obj) :
    ArrowCat X x y × ArrowCat X y z ⥤ ArrowCat X x z :=
  have := isEquivalence_twoEdges hX x y z
  (X.twoEdges x y z).inv ⋙ X.longEdge x y z

end NUpleSimplicialSpace

end HigherCat
