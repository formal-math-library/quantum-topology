import Canon.CobordismLow.Framed.TensorFunctor
import Canon.CategoryTheory.Bicategory.Monoidal.SymMonBicat
import Canon.Lemmas.CobordismLow.Companions.ExplicitStructure

/-!
# The symmetric monoidal bicategory of framed bordisms

The framed bordism bicategory is symmetric monoidal under disjoint union: the unit is the empty
0-manifold, and the associator, the unitors and the braiding are the arcs over the canonical
bijections of disjoint unions, with the cells that relabel bordisms and 2-bordisms along them;
the pentagonator, the 2-unitors, the hexagonators and the syllepsis are the comparisons of arcs
over one bijection.

## Main definitions

* `CobordismLow.framedBord`: the framed bordism bicategory as a symmetric monoidal bicategory.
-/

open CategoryTheory Bicategory

noncomputable section

namespace CobordismLow

/-- The framed bordism bicategory: framed 0-manifolds, framed 1-bordisms and classes of framed
2-bordisms up to isomorphism-isotopy, composed by gluing, with the symmetric monoidal structure
of disjoint union and the empty manifold as unit.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: the objects and bordisms lie in a space of positions; the structure 1-cells are the arcs over the canonical bijections of the positions of disjoint unions and their 2-cells are transfers along them. -/
def framedBord : SymMonBicat.{0, 0, 0} where
  carrier := FramedPoints
  monoidal := FramedPoints.monoidalStructure
  sylleptic := FramedPoints.syllepticStructure
  isSymmetric := FramedPoints.symmetric_syllepsis

end CobordismLow
