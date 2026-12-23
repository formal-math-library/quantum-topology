import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping

universe u

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.NFoldSimplicialObject

variable {m : ℕ}

/-- The 2-morphisms from `f` to `g` in the homotopy 2-category `h₂X` of an (m+2)-fold simplicial
space `X`, for 1-morphisms `f g : x → y` (points of `Hom_X(x, y)` at level `(0,…,0)`): the path
components of the space of 2-morphisms `Hom_{Hom_X(x,y)}(f, g)` at level `(0,…,0)`. In the source's
regime (`X` a complete Segal space) these are the isomorphism classes of 2-morphisms from `f` to
`g`; for other `X` the value is still the set of path components.
See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-homotopy-2-category-of-an-n-category. -/
def HomotopyTwoCell (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{u})
    {x y : X.obj fun _ => op ⦋0⦌} (f g : (homObject X x y).obj fun _ => op ⦋0⦌) : Type u :=
  ZerothHomotopy ((homObject (homObject X x y) f g).obj fun _ => op ⦋0⦌)

/-- The identity 2-morphism of a 1-morphism `f` of `h₂X`: the class of the degenerate 2-morphism
`idLoop (homObject X x y) f` (constant paths at `f` and the degeneracy of `f`).
See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-homotopy-2-category-of-an-n-category. -/
def HomotopyTwoCell.id (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{u})
    {x y : X.obj fun _ => op ⦋0⦌} (f : (homObject X x y).obj fun _ => op ⦋0⦌) :
    HomotopyTwoCell X f f :=
  ZerothHomotopy.mk (idLoop (homObject X x y) f)

end CategoryTheory.NFoldSimplicialObject
