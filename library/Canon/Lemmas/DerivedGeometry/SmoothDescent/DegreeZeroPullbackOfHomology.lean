import Canon.DerivedGeometry.AtlasAmplitude
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ModuleAtPoint
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointRings

/-!
# Degree-zero pullbacks from the homology of a sheaf

At each dg point a sheaf is represented by a module.  A descent datum whose base changes to the dg
points are the homology in degree zero of these modules, compatibly with gluing and with maps of
points, is the degree-zero pullback of the sheaf.

## Main results

* `DerivedGeometry.Prestack.exists_module_eq`, `DerivedGeometry.Prestack.exists_isMapAlong`: the
  module of a sheaf at a dg point and its map along a map of dg points.
* `DerivedGeometry.Prestack.isDegreeZeroPullback_of_pointEquiv`: the degree-zero pullback.
-/

universe u

open CategoryTheory Simplicial SSet Opposite

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace SemifreePair

/-- Equal pairs have the same homology in degree zero. -/
noncomputable def homologyEquivOfEq {X X' : SemifreePair k} (h : X = X') :
    X.ringHomology.module ≃+ X'.ringHomology.module :=
  h ▸ AddEquiv.refl _

/-- It is linear over the identification of the rings. -/
theorem homologyEquivOfEq_smul {X X' : SemifreePair k} (h : X = X') (r : X.ringHomology.ring)
    (r' : X'.ringHomology.ring) (hr : r ≍ r') (n : X.ringHomology.module) :
    homologyEquivOfEq h (r • n) = r' • homologyEquivOfEq h n := by
  subst h
  obtain rfl := eq_of_heq hr
  rfl

/-- It commutes with maps that are equal as arrows. -/
theorem homologyEquivOfEq_map {X X' Z Z' : SemifreePair k} (h : X = X') (h' : Z = Z')
    {g : X ⟶ Z} {g' : X' ⟶ Z'} (e : Arrow.mk g = Arrow.mk g') (n : X.ringHomology.module) :
    homologyEquivOfEq h' ((ringHomologyMap g).map n) =
      (ringHomologyMap g').map (homologyEquivOfEq h n) := by
  subst h h'
  obtain rfl := Arrow.mk_injective _ _ e
  rfl

end SemifreePair

namespace Prestack

variable [Algebra ℚ k] {Y : Prestack k} (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)

/-- At a dg point a sheaf is represented by a module. -/
theorem exists_module_eq (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    ∃ M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ w)).1.obj,
      ((underlyingEvaluation Y w).app _ F).1.1 =
        (moduleObject (algebraOf ((dgPoints.algebra Y).app _ w)) M).1.1 :=
  ⟨alg_sheafPair F w ▸ (sheafPair F w).module, (underlyingEvaluation_eq_iff Y F w _).2 <|
    (tuple_sheafPair F w).symm.trans <| by
      generalize alg_sheafPair F w = h
      revert h
      generalize algebraOf ((dgPoints.algebra Y).app _ w) = R
      rintro rfl
      rfl⟩

variable {F}

/-- Along a map of dg points a sheaf gives a map of the modules that represent it. -/
theorem exists_isMapAlong {v v' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (E : SSet.Edge v v')
    {M : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ v)).1.obj}
    {M' : SemifreeModule (algebraOf ((dgPoints.algebra Y).app _ v')).1.obj}
    (hM : ((underlyingEvaluation Y v).app _ F).1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ v)) M).1.1)
    (hM' : ((underlyingEvaluation Y v').app _ F).1.1 =
      (moduleObject (algebraOf ((dgPoints.algebra Y).app _ v')) M').1.1) :
    ∃ f : (⟨algebraOf ((dgPoints.algebra Y).app _ v), M⟩ : SemifreePair k) ⟶
        ⟨algebraOf ((dgPoints.algebra Y).app _ v'), M'⟩, IsMapAlong Y F E f := by
  rw [sheafPair_eq F hM, sheafPair_eq F hM']
  exact ⟨sheafEdge F E, SemifreePair.edge_edgeMap _⟩

variable {ι : Type (u + 1)} {v : ι → Y.points _⦋0⦌}

/-- A descent datum is the degree-zero pullback of a sheaf when its base changes to the dg points
are the homology of the sheaf there, compatibly with gluing and with maps of points. -/
theorem isDegreeZeroPullback_of_pointEquiv
    {D : ModuleDescentDatum (animatedAlgebras.piZero k) Y.proj v}
    (φ : ∀ (i : ι) (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (x : PointOver v i ((dgPoints.point Y).app _ w)),
      ((ModuleCat.extendScalars (projectionMap (animatedAlgebras.piZero k) Y.proj v x)).obj
        (D.obj i) : ModuleCat.{u} _) ≃ₗ[pointRing (animatedAlgebras.piZero k) Y.proj
          ((dgPoints.point Y).app _ w)]
        TuplePoints.pointModule (dgPoints.point Y) (sheafPointHomology F) (sheafPointRingIso F) w)
    (hφ : ∀ i i' w x y m, φ i' w y ((D.iso i i' _ x y).hom m) = φ i w x m)
    (hφn : ∀ (i : ι) (w w' : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) (E : SSet.Edge w w')
      (x : PointOver v i ((dgPoints.point Y).app _ w))
      (x' : PointOver v i ((dgPoints.point Y).app _ w')) (s : SSet.Edge x.1 x'.1),
      (atlasMap v i).app _ s.edge = (E.map (dgPoints.point Y)).edge → ∀ m,
        φ i w' x' (ModuleCat.oneTmul
            (projectionMap (animatedAlgebras.piZero k) Y.proj v x') (D.obj i) m) =
          ((sheafPointHomology F).map (Truncated.HomotopyCategory.homMk E.toTruncated)).map
            (φ i w x (ModuleCat.oneTmul
              (projectionMap (animatedAlgebras.piZero k) Y.proj v x) (D.obj i) m))) :
    IsDegreeZeroPullback Y v F D := by
  choose N hN using exists_module_eq F
  choose f hf using fun w w' E => exists_isMapAlong E (hN w) (hN w')
  refine ⟨N, f, fun i w x => (φ i w x).toAddEquiv.trans
    (SemifreePair.homologyEquivOfEq (sheafPair_eq F (hN w)).symm), hN, hf, fun i w x c m => ?_,
    fun i i' w x y m => (AddEquiv.eq_symm_apply _).2 (congrArg
      (SemifreePair.homologyEquivOfEq (sheafPair_eq F (hN w)).symm) (hφ i i' w x y m)),
    fun i w w' E x x' s hs m => ?_⟩
  · refine (congrArg (SemifreePair.homologyEquivOfEq (sheafPair_eq F (hN w)).symm)
      ((φ i w x).map_smul (dgPoints.cycleComponent w c) m)).trans ?_
    refine SemifreePair.homologyEquivOfEq_smul (sheafPair_eq F (hN w)).symm
      (TuplePoints.pointRingHom (π := animatedAlgebras.piZero k) (q := Y.proj) (dgPoints.point Y)
        (sheafPointHomology F) (sheafPointRingIso F) w (dgPoints.cycleComponent w c))
      (CommDGAlgCat.toZeroHomology _ c) ?_ (φ i w x m)
    unfold TuplePoints.pointRingHom
    rw [sheafPointRingIso_hom_app]
    refine (sheafPointRing_hom_heq F w _).trans (heq_of_eq ?_)
    rw [← dgPoints.pointRingEquiv_toZeroHomology]
    exact AlgEquiv.symm_apply_apply _ _
  · refine (congrArg (SemifreePair.homologyEquivOfEq (sheafPair_eq F (hN w')).symm)
      ((hφn i w w' E x x' s hs m).trans (congrArg
        (fun g : (sheafPointHomology F).obj (hoObj w) ⟶ (sheafPointHomology F).obj (hoObj w') =>
          g.map (φ i w x (ModuleCat.oneTmul _ _ m))) (sheafPointHomology_map_homMk F E)))).trans ?_
    exact SemifreePair.homologyEquivOfEq_map (sheafPair_eq F (hN w)).symm
      (sheafPair_eq F (hN w')).symm (arrowMk_sheafEdge F E _ (hf w w' E)) _

end Prestack

end DerivedGeometry
