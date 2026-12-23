/-
The points of a realisation at vertices and the classifying space of a group.
-/
import Canon.Topology.Homotopy.Basic
import Canon.Topology.Homotopy.UnderOver
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.CategoryTheory.SingleObj

/-!
# Based realisations

* `SSet.realizationPoint v`: the point of the realisation at a vertex.
* `SSet.pointedRealization v`: the realisation based at that point.
* `AlgebraicTopology.PointedHomotopyClasses X Y`: based maps up to based homotopy.
* `AlgebraicTopology.nerveClassifyingSpace G`: the classifying space of a group, based.
-/

noncomputable section

universe u

open CategoryTheory

open scoped Simplicial

/-- The point of the geometric realisation of a simplicial set at a vertex: the image of the point
of the realised `0`-simplex under the map that the vertex defines.

See more: standard textbooks -/
def SSet.realizationPoint {X : SSet.{u}} (v : X _⦋0⦌) : SSet.toTop.obj X :=
  (SSet.toTop.map (SSet.yonedaEquiv.symm v)).hom default

/-- The realisation of a simplicial set, based at the point of a vertex.

See more: standard textbooks -/
def SSet.pointedRealization {X : SSet.{u}} (v : X _⦋0⦌) : PointedTopCat.{u} :=
  PointedTopCat.of (SSet.toTop.obj X) (SSet.realizationPoint v)

namespace AlgebraicTopology

/-- The set of based homotopy classes of based maps between pointed spaces, the underlying set of
`PointedTopCat.homotopyClasses X Y`.

See more: standard textbooks -/
abbrev PointedHomotopyClasses (X Y : PointedTopCat.{u}) : Type u :=
  (PointedTopCat.homotopyClasses X Y).X

/-- The classifying space `BG` of a group: the realisation of the nerve of `G` viewed as a category
with one object, based at the vertex of that object.

See more: egno-tensor-categories p.282
Convention: the nerve model of the classifying space; any other is pointed homotopy equivalent to it. -/
def nerveClassifyingSpace (G : Type u) [Group G] : PointedTopCat.{u} :=
  SSet.pointedRealization (X := nerve (SingleObj G)) (ComposableArrows.mk₀ (SingleObj.star G))

end AlgebraicTopology

end
