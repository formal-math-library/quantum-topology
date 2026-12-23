import Canon.Lemmas.DerivedGeometry.SmoothDescent.DGPointRing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartPointArrows
import Canon.Lemmas.DerivedGeometry.SmoothDescent.SheafPointHomology
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.LevelScalars

/-!
# The rings of the homology of a sheaf at dg points

The algebra of the value of a sheaf at a dg point has the ring of the point as its homology in
degree zero, naturally in the dg point.

## Main definitions and results

* `DerivedGeometry.Prestack.componentsEquiv_symm_heq`: the two readings of the identification
  agree.
* `DerivedGeometry.Prestack.sheafPointRingIso`: the identification, natural on the homotopy
  category.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}

/-- The components of the animated algebra of a dg algebra, read at the vertex of its algebra. -/
theorem componentsEquiv_symm_heq_zeroHomologyPointRing (v : (DGAlgebra k) _⦋0⦌)
    (y : (algebraOf v).1.zeroHomology) :
    (componentsEquiv v).symm y ≍ zeroHomologyPointRing (algebraOf v) y := by
  have key : ∀ {R S : CommAlgCat.{u} k} (h : R = S) {H : Type u} [CommRing H] [Algebra k H]
      (e : S ≃ₐ[k] H) (y : H),
      ((CommAlgCat.algEquivOfIso (eqToIso h)).trans e).symm y ≍ e.symm y := by
    rintro R _ rfl H _ _ e y
    rfl
  exact key _ (zeroHomologyPointRing (algebraOf v)).symm y

/-- The class of a cycle, at the vertex of its algebra. -/
theorem zeroHomologyPointRing_toZeroHomology_heq (v : (DGAlgebra k) _⦋0⦌)
    (a : CommDGAlgCat.zeroCycles (algebraOf v).1) :
    zeroHomologyPointRing (algebraOf v) (CommDGAlgCat.toZeroHomology _ a) ≍
      piZeroClass v (0 : Fin 1) a :=
  HEq.trans (heq_of_eq (zeroHomologyEquiv_toZeroHomology (algebraVertex (algebraOf v))
    (0 : Fin 1) a)) (piZeroClass_vertex_heq (algebraVertex (algebraOf v)) (0 : Fin 1) v rfl a a
      HEq.rfl)

/-- The components of the animated algebra of a dg point are read as the ring of the point. -/
theorem componentsEquiv_symm_heq (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (y : (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology) :
    (componentsEquiv ((dgPoints.algebra Y).app _ w)).symm y ≍ dgPoints.pointRingEquiv w y := by
  obtain ⟨a, rfl⟩ : ∃ a, CommDGAlgCat.toZeroHomology _ a = y := Ideal.Quotient.mk_surjective y
  exact (componentsEquiv_symm_heq_zeroHomologyPointRing _ _).trans
    ((zeroHomologyPointRing_toZeroHomology_heq _ a).trans (dgPoints.piZeroEquiv_heq w a).symm)

variable (F : (QCoh Y : SSet.{u + 1}) _⦋0⦌)

/-- The ring of a dg point, as the homology in degree zero of the algebra of the value there. -/
def sheafPointRing (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w) ≅
      CommAlgCat.of k (sheafPair F w).alg.1.zeroHomology :=
  CommAlgCat.isoMk ((dgPoints.pointRingEquiv w).symm.trans (CommAlgCat.algEquivOfIso
    (eqToIso (congrArg (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} =>
      CommAlgCat.of k R.1.zeroHomology) (alg_sheafPair F w).symm))))

/-- The identification is that of the ring of the point. -/
theorem sheafPointRing_hom_heq (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (x : pointRing (animatedAlgebras.piZero k) Y.proj ((dgPoints.point Y).app _ w)) :
    (sheafPointRing F w).hom.hom x ≍ (dgPoints.pointRingEquiv w).symm x :=
  trans_algEquivOfEq_heq
    (A := CommAlgCat.of k (algebraOf ((dgPoints.algebra Y).app _ w)).1.zeroHomology)
    (dgPoints.pointRingEquiv w).symm _ x

/-- It commutes with the maps of rings of maps of dg points. -/
theorem sheafPointRing_naturality {v w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    (E : SSet.Edge v w) :
    pointMap (animatedAlgebras.piZero k) Y.proj (E.map (dgPoints.point Y)) ≫
        (sheafPointRing F w).hom =
      (sheafPointRing F v).hom ≫ CommAlgCat.ofHom
        (CommDGAlgCat.zeroHomologyMap (SemifreePair.algMap (sheafEdge F E))) := by
  refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
  suffices h : ∀ {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (_ : algebraOf ((dgPoints.algebra Y).app _ v) = R)
      (_ : algebraOf ((dgPoints.algebra Y).app _ w) = S) (f : R.1 ⟶ S.1),
      (algebraEdge f).edge = (dgPoints.algebra Y).app _ E.edge →
      ∀ (a : R.1.zeroHomology) (b : S.1.zeroHomology),
      a ≍ (dgPoints.pointRingEquiv v).symm x →
      b ≍ (dgPoints.pointRingEquiv w).symm
        ((pointMap (animatedAlgebras.piZero k) Y.proj (E.map (dgPoints.point Y))).hom x) →
      b = CommDGAlgCat.zeroHomologyMap f a from
    h (alg_sheafPair F v).symm (alg_sheafPair F w).symm _ (algebraEdge_sheafEdge F E) _ _
      (sheafPointRing_hom_heq F v x) (sheafPointRing_hom_heq F w _)
  rintro R S rfl rfl f hf a b ha hb
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  refine (dgPoints.pointRingEquiv w).injective (((dgPoints.pointRingEquiv w).apply_symm_apply
    _).trans ?_)
  refine Eq.trans ?_ (dgPoints.pointMap_pointRingEquiv E hf.symm _)
  exact congrArg _ ((dgPoints.pointRingEquiv v).apply_symm_apply x).symm

/-- **The rings of the points are those of the homology of a sheaf at them.** -/
def sheafPointRingIso :
    (hoFunctor.map (dgPoints.point Y)).toFunctor ⋙
        pointRingFunctor (animatedAlgebras.piZero k) Y.proj ≅
      sheafPointHomology F ⋙ RingModule.ringFunctor :=
  HomotopyCategory.mkNatIso (fun v => sheafPointRing F v) fun v w e => by
    let E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) v w := SSet.Edge.ofTruncated e
    refine (congrArg (· ≫ _) (pointRingFunctor_map_homMk _ _ (E.map (dgPoints.point Y)))).trans
      ((sheafPointRing_naturality F E).trans ?_)
    exact congrArg (_ ≫ ·) (congrArg RingModule.Hom.ring (sheafPointHomology_map_homMk F E)).symm

/-- At a dg point it is the identification of the ring of the point. -/
theorem sheafPointRingIso_hom_app (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌) :
    (sheafPointRingIso F).hom.app (hoObj v) = (sheafPointRing F v).hom :=
  rfl

end DerivedGeometry.Prestack

end
