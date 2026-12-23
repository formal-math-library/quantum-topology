import Canon.DerivedGeometry.DG.ModuleMaps
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFamilyMap
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.SheafEdges

/-!
# Homology in degree zero of a sheaf, on the dg points

A quasi-coherent sheaf gives each dg point a semifree module, and each map of dg points a map of
pairs.  Homology in degree zero of these is a functor on the homotopy category of dg points.

## Main definitions and results

* `DerivedGeometry.Prestack.sheafSingle`, `DerivedGeometry.Prestack.sheafPair`: the values.
* `DerivedGeometry.Prestack.sheafPointHomology`: the functor.
* `DerivedGeometry.Prestack.sheafPair_eq`, `DerivedGeometry.Prestack.arrowMk_sheafEdge`: what
  determines the values at points and at maps.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)

/-- The values of a sheaf at dg points, as single modules. -/
def sheafSingle : (dgPoints Y : SSet.{u + 1}) ⟶ (singleModules k : SSet.{u + 1}) :=
  SSet.Subcomplex.lift (sectionMap Y F) (range_le_fibre _ _ _ (by
    have h := sectionMap_proj F =≫ CartesianMonoidalCategory.snd _ _
    rw [Category.assoc, moduleFamilyProj, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.lift_snd] at h
    exact h))

/-- The values lie over the algebras of the points. -/
theorem sheafSingle_proj :
    sheafSingle F ≫ singleModulesProj k = dgPoints.algebra Y := by
  rw [sheafSingle, singleModulesProj, SSet.Subcomplex.lift_ι_assoc]
  have h := sectionMap_proj F =≫ CartesianMonoidalCategory.fst _ _
  rw [Category.assoc, moduleFamilyProj, CartesianMonoidalCategory.lift_fst,
    CartesianMonoidalCategory.lift_fst] at h
  exact h

/-- The pair of the value of a sheaf at a dg point. -/
abbrev sheafPair (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) : SemifreePair k :=
  SemifreePair.ofVertex ((sheafSingle F).app _ v)

/-- The map of pairs of a map of dg points. -/
abbrev sheafEdge {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v') :
    sheafPair F v ⟶ sheafPair F v' :=
  SemifreePair.edgeMap (E.map (sheafSingle F))

/-- Homology in degree zero of a sheaf, on the homotopy category of dg points. -/
def sheafPointHomology :
    ((SSet.truncation 2).obj (dgPoints Y : SSet.{u + 1})).HomotopyCategory ⥤ RingModule k :=
  mapHomotopyCategory ((SSet.truncation 2).map (sheafSingle F)) ⋙ singleHomologyIn k 0

/-- On the class of an edge it is the map on homology of its map of pairs. -/
theorem sheafPointHomology_map_homMk {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge v v') :
    (sheafPointHomology F).map (HomotopyCategory.homMk E.toTruncated) =
      SemifreePair.ringHomologyMap (sheafEdge F E) :=
  HomotopyCategory.lift_map_homMk (V := (SSet.truncation 2).obj (singleModules k : SSet.{u + 1}))
    (fun v => (SemifreePair.ofVertex v).ringHomologyIn 0)
    (fun e => SemifreePair.ringHomologyMapIn 0 (SemifreePair.edgeMap (SSet.Edge.ofTruncated e)))
    (fun v => SemifreePair.ringHomologyMap_edgeMap_id v)
    (fun h => ringHomologyMap_edgeMap_comp (SSet.Edge.CompStruct.ofTruncated h))
    (E.map (sheafSingle F)).toTruncated

/-- The value of a sheaf at a dg point is a pair of the tuple of that value. -/
theorem tuple_sheafPair (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (sheafPair F v).tuple = valueTuple Y F v :=
  (congrArg (fun S : (singleModules k : SSet.{u + 1}) _⦋0⦌ => tupleOf S.1)
    (SemifreePair.toSingle_ofVertex ((sheafSingle F).app _ v))).trans (tupleOf_sectionMap F v)

/-- The algebra of the pair at a dg point is that of the point. -/
theorem alg_sheafPair (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (sheafPair F v).alg = algebraOf ((dgPoints.algebra Y).app _ v) :=
  (SemifreePair.alg_ofVertex_eq_algebraOf _).trans (congrArg algebraOf
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (sheafSingle_proj F) (op ⦋0⦌)) v))

/-- A module that represents the value of a sheaf at a dg point gives its pair. -/
theorem sheafPair_eq {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ v)).1.obj}
    (hM : ((underlyingEvaluation Y v).app _ F).1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ v)) M).1.1) :
    (⟨algebraOf ((dgPoints.algebra Y).app _ v), M⟩ : SemifreePair k) = sheafPair F v :=
  SemifreePair.tuple_injective
    ((congrArg tupleOf hM).symm.trans (tuple_sheafPair F v).symm)

/-- A map of pairs whose edge is the value of a sheaf at a map of dg points is the map there. -/
theorem arrowMk_sheafEdge {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v')
    {X X' : SemifreePair k} (f : X ⟶ X')
    (hf : SemifreePair.edge f = (sectionMap Y F).app _ E.edge) :
    Arrow.mk (sheafEdge F E) = Arrow.mk f :=
  SemifreePair.arrowMk_edgeMap (E.map (sheafSingle F)) f hf

/-- The map of algebras at a map of dg points lies over that map. -/
theorem algebraEdge_sheafEdge {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v') :
    (algebraEdge (SemifreePair.algMap (sheafEdge F E))).edge =
      (dgPoints.algebra Y).app _ E.edge :=
  (SemifreePair.algebraEdge_edgeMap _).trans
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (sheafSingle_proj F) (op ⦋1⦌)) E.edge)

end DerivedGeometry.Prestack

end
