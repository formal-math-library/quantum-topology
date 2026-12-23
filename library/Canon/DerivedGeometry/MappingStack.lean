import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.PrestackFibreProduct
import Canon.InfinityCat.FibrewisePower.Maps
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Mapping stacks out of spaces and loop stacks

A space `K` gives a constant stack, and the maps from it to a prestack `X` form the mapping stack
`X^K`: over an animated algebra its points are the maps from `K` to the space of points of `X`.
The loop stack of `X` is the self-intersection of the diagonal `X ⟶ X ×_k X`: its points are the
pairs of points with two paths between them.

## Main definitions

* `DerivedGeometry.Prestack.mappingStack K X`, with `mappingStack.precomp` and `mappingStack.map`.
* `DerivedGeometry.Prestack.mappingStackOfSpace M X`: the case of a topological space.
* `DerivedGeometry.Prestack.diagonalOverGround X` and `DerivedGeometry.Prestack.loopStack X`.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- The *mapping stack* `X^K = Map(K, X)` out of a space `K`, given by a simplicial set: over an
animated algebra its points are the maps from `K` to the points of `X`.

See more: ben-zvi-francis-nadler-integral-transforms p.33 ; ben-zvi-francis-nadler-integral-transforms p.15
Convention: it is the cotensor of the left fibration of points by the simplicial set; any simplicial set and any prestack are allowed. -/
def mappingStack (K : SSet.{u + 1}) (X : Prestack k) : Prestack k :=
  ⟨InfinityCat.fibrewisePower K X.obj,
    InfinityCat.fibrewisePower.leftFibrations_hom X.property K⟩

/-- Precomposition of mapping stacks with a map of spaces. -/
def mappingStack.precomp {K K' : SSet.{u + 1}} (g : K ⟶ K') (X : Prestack k) :
    mappingStack K' X ⟶ mappingStack K X :=
  ObjectProperty.homMk (InfinityCat.fibrewisePower.precomp g X.obj)

/-- The map of mapping stacks induced by a map of prestacks. -/
def mappingStack.map (K : SSet.{u + 1}) {X Y : Prestack k} (f : X ⟶ Y) :
    mappingStack K X ⟶ mappingStack K Y :=
  ObjectProperty.homMk (InfinityCat.fibrewisePower.map _ f.hom)

/-- The mapping stack `X^M = Map(M, X)` out of a topological space: the mapping stack out of its
singular simplicial set.

See more: ben-zvi-francis-nadler-integral-transforms p.15
Convention: the constant stack of a space is given by its singular simplicial set, lifted to the universe of the points of prestacks; any prestack is allowed. -/
abbrev mappingStackOfSpace (M : TopCat.{u}) (X : Prestack k) : Prestack k :=
  mappingStack (SSet.uliftFunctor.{u + 1, u}.obj (TopCat.toSSet.obj M)) X

/-- The diagonal `X ⟶ X ×_k X`.

See more: ben-zvi-francis-nadler-integral-transforms p.6
Convention: the product over k is the fibre product over the point, by fibrewise paths; the diagonal takes constant paths. -/
def diagonalOverGround (X : Prestack k) : X ⟶ fibreProduct (toPoint X) (toPoint X) :=
  ObjectProperty.homMk (InfinityCat.pathFibreProduct.lift (𝟙 X.obj) (𝟙 X.obj) rfl)

/-- The *loop stack* `LX = X ×_{X ×_k X} X`: the self-intersection of the diagonal, whose points
are the pairs of points of `X` with two paths between them.

See more: ben-zvi-francis-nadler-integral-transforms p.15 ; ben-zvi-francis-nadler-integral-transforms p.6
Convention: fibre products of prestacks are formed by fibrewise paths; it is the second of the source's two descriptions, and any prestack is allowed. -/
def loopStack (X : Prestack k) : Prestack k :=
  fibreProduct (diagonalOverGround X) (diagonalOverGround X)

/-- The projection of a loop to its base point. -/
def loopStack.basePoint (X : Prestack k) : loopStack X ⟶ X :=
  fibreProduct.fst _ _

end DerivedGeometry.Prestack
