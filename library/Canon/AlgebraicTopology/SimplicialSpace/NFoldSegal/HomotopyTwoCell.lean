import Canon.AlgebraicTopology.SimplicialSpace.NFoldSegal.Looping

universe u

open CategoryTheory Opposite Simplicial

namespace CategoryTheory.NFoldSimplicialObject

variable {m : ℕ}

/-- The 2-cells `f ⇒ g` of the homotopy 2-category `h₂X` of an (∞,m+2)-category `X`, between
1-morphisms `f g : x → y` (points of `Hom_X(x, y)` at level `(0,…,0)`): the path components of
the space of 2-morphisms from `f` to `g`, the level `(0,…,0)` of `Hom_{Hom_X(x, y)}(f, g)`. Lurie
asks isomorphism classes of 2-morphisms; for a complete Segal space these are the path
components (not proved here), and for a general `X` this is only the path-component reading.

See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-having-adjoints-for-k-morphisms. -/
def homotopyTwoCell (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{u})
    {x y : X.obj fun _ => op ⦋0⦌} (f g : (homObject X x y).obj fun _ => op ⦋0⦌) : Type u :=
  ZerothHomotopy ((homObject (homObject X x y) f g).obj fun _ => op ⦋0⦌)

/-- The identity 2-cell `f ⇒ f` of `h₂X` at a 1-morphism `f : x → y`: the path component of the
identity 2-morphism `1_f = (f, s₀ f, f)`, the identity loop of `Hom_X(x, y)` at `f`.

See more: Lurie, On the classification of topological field theories, Definition 2.3.13.
Catalogue: qt-def-having-adjoints-for-k-morphisms. -/
def homotopyTwoCell.id (X : NFoldSimplicialObject (m + 2) DeltaGenerated.{u})
    {x y : X.obj fun _ => op ⦋0⦌} (f : (homObject X x y).obj fun _ => op ⦋0⦌) :
    homotopyTwoCell X f f :=
  ZerothHomotopy.mk (idLoop (homObject X x y) f)

end CategoryTheory.NFoldSimplicialObject
