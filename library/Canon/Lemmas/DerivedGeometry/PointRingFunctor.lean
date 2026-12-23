import Canon.DerivedGeometry.ZariskiOpen
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# The rings of points, as a functor

Each point of a prestack lies over an ordinary algebra, and an edge between points gives a map of
these algebras.  Identities and triangles are respected, so the algebras of the points are a functor
on the homotopy category of the points.

## Main definitions

* `DerivedGeometry.pointRingFunctor`: the functor, with its values on the classes of edges,
  `DerivedGeometry.pointRingFunctor_map_homMk`.
-/

universe u

open CategoryTheory SSet Simplicial
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B)

/-- The rings of points, on the homotopy category. -/
def pointRingFunctor : ((truncation 2).obj Y).HomotopyCategory ⥤ CommAlgCat.{u} k :=
  HomotopyCategory.lift (fun y => pointRing π q y) (fun e => pointMap π q (Edge.ofTruncated e))
    (fun _ => (congrArg nerve.homEquiv (Edge.map_id _ _)).trans (nerve.homEquiv_id _))
    (fun h => nerve.homEquiv_comp ((Edge.CompStruct.ofTruncated h).map (q ≫ π)))

/-- On the class of an edge it is the map of rings of the edge. -/
theorem pointRingFunctor_map_homMk {y z : Y _⦋0⦌} (e : Edge y z) :
    (pointRingFunctor π q).map (HomotopyCategory.homMk e.toTruncated) = pointMap π q e :=
  Category.id_comp _

end DerivedGeometry

end
