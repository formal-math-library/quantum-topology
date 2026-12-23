import Canon.Lemmas.DerivedGeometry.DGModule.ZeroBaseChangeHomology
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointHomology

/-!
# Homology in degree zero of a connective sheaf along maps of dg points

Along a map of dg points the value of a sheaf is a base change.  Tensoring being right exact, when
the value at the source is connective the map on homology in degree zero is a base change of
modules over the homology rings, with no flatness.  A sheaf with connective pullback to a smooth
atlas is connective at every dg point, so this holds for it at all maps.

## Main results

* `DerivedGeometry.Prestack.isSemilinearBaseChange_sheafEdge`
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The pair of a sheaf at a dg point is connective when the value there is. -/
theorem connective_sheafPair (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (hc : ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Y F v).obj a).toDGModule.HomologyVanishes n) :
    ∀ n < 0, (sheafPair F v).module.toDGModule.HomologyVanishes n := by
  rw [← tuple_sheafPair] at hc
  exact hc 0

/-- The map of pairs at a map of dg points is a coCartesian edge of the family of modules. -/
theorem isCoCartesianEdge_edge_sheafEdge (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v') :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreePair.edge (sheafEdge F E)) :=
  (congrArg (IsCoCartesianEdge (moduleFamilyProj k))
      (SemifreePair.edge_edgeMap (E.map (sheafSingle F)))).mpr
    (isCoCartesianEdge_sectionMap F E.edge)

/-- **Base change in degree zero.**  Along a map of dg points out of a connective value of a sheaf,
homology in degree zero is base changed. -/
theorem isSemilinearBaseChange_sheafEdge (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)
    {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v')
    (hc : ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple Y F v).obj a).toDGModule.HomologyVanishes n) :
    (RingModule.Hom.semilinear
      (SemifreePair.ringHomologyMap (sheafEdge F E))).IsSemilinearBaseChange :=
  SemifreePair.isSemilinearBaseChange_homologyMapAlong_zero (sheafEdge F E)
    (isCoCartesianEdge_edge_sheafEdge F E) (connective_sheafPair F hc)

end DerivedGeometry.Prestack
