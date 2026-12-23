import Canon.CobordismSingularities.Collar.Proofs.PointBord
import Canon.CobordismSingularities.Proofs.Looping.FramedTower
import Canon.CobordismSingularities.Proofs.Looping.Geometry.ThickeningInclusion
import Canon.CobordismSingularities.Structured.Proofs.Looping.SourceCells

/-!
# The suspensions of the end of the half-interval and the point datum

Suspended `k` times, the bordisms of the end of the half-interval of dimension `m + 1` map to the
bordisms of the datum of the point of codimension `k + 1` in dimension `m + 1 + k`, and the framed
bordisms to those of the datum below it.  The two maps commute with the inclusions and targets
with duals see both as equivalences.

## Main definitions

* `CobordismSingularities.Looping.pointTower m k`: into the bordisms of the point datum.

## Main results

* `CobordismSingularities.Looping.iterSusp_map_frInclusion_pointTower`: the square of inclusions.
* `CobordismSingularities.Looping.isEquivFor_pointTower`: it is seen as an equivalence.
-/

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)
open CobordismSingularities.Collar (sourceSub toSource toSource_ι pointBordHom pointBelowHom
  isIso_pointBordHom toSource_pointBordHom)
open CobordismSingularities.Test (baseInclusion_forgetStratum isPointLink_halfIntervalEnd)

noncomputable section

namespace CobordismSingularities.Looping

variable (m : ℕ)

/-- Forgetting the stratum carries the framed bordisms of the end of the half-interval to their
inclusion in the source. -/
theorem frInclusion_halfEndSource :
    (Functor.uncurry.map (halfIntervalEnd m).frInclusion ≫ halfEndSource m :) =
      toSource m (m + 1) := by
  refine NatTrans.ext (funext fun U => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
    fun p => Subtype.ext ?_)
  exact ConcreteCategory.congr_hom (congrArg
    (fun η : PBordFrGamma (m + 1) (m + 1) ⟶ PBordFrBdryGamma m (m + 1) =>
      ((η.app U.1).app U.2).app L) (baseInclusion_forgetStratum (halfEndDatum m)
      (Link.regularLabel 0) (isPointLink_halfIntervalEnd m))) p

/-- **The square of the iterated suspensions**: thickening commutes with the inclusions. -/
theorem iterSusp_map_frInclusion_sourceTower (i : ℕ) :
    (iterSusp i).map (Functor.uncurry.map (halfIntervalEnd m).frInclusion) ≫ sourceTower m i =
      thickenTower (EuclideanSpace ℝ (Fin (m + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (m + 1) (m + 1) i ≫
        toSource m (m + 1 + i) := by
  induction i with
  | zero => exact (frInclusion_halfEndSource m).trans (Category.id_comp _).symm
  | succ i ih =>
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ suspSource m (m + 1 + i))
      (((arrowSusp (m + 1 + i)).map_comp _ _).symm.trans
        ((congrArg (arrowSusp (m + 1 + i)).map ih).trans
          ((arrowSusp (m + 1 + i)).map_comp _ _)))).trans
      ((Category.assoc _ _ _).trans ((congrArg _ (arrowSusp_map_toSource_suspSource m _)).trans
        (Category.assoc _ _ _).symm)))

/-- The suspended bordisms of the end of the half-interval, as bordisms of the point datum of
codimension `k + 1`. -/
def pointTower (k : ℕ) :
    (iterSusp k).obj (Functor.uncurry.obj (halfEndDatum m).bord) ⟶
      Functor.uncurry.obj
        (Collar.pointDatum (m + 1 + k) k (show k + 1 ≤ m + 1 + k by omega)).bord :=
  sourceTower m k ≫
    eqToHom (congrArg (fun j => (sourceSub j (m + 1 + k)).toDiagram)
      (show m = m + 1 + k - (k + 1) by omega)) ≫
    pointBordHom _

/-- A change of name of the dimension commutes with the inclusion in the source. -/
theorem toSource_eqToHom {j j' d : ℕ} (h : j = j') :
    toSource j d ≫ eqToHom (congrArg (fun j => (sourceSub j d).toDiagram) h) =
      eqToHom (congrArg (fun j => Functor.uncurry.obj (PBordFrGamma (j + 1) d)) h) ≫
        toSource j' d := by
  subst h
  simp

/-- **The square of the inclusions** of the shorter data. -/
theorem iterSusp_map_frInclusion_pointTower (k : ℕ) :
    (iterSusp k).map (Functor.uncurry.map (halfIntervalEnd m).frInclusion) ≫ pointTower m k =
      pointBelowTower m k ≫ Functor.uncurry.map
        (Collar.pointDatum (m + 1 + k) k (show k + 1 ≤ m + 1 + k by omega)).inclusion := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (iterSusp_map_frInclusion_sourceTower m k)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (toSource_eqToHom (show m = m + 1 + k - (k + 1) by omega))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toSource_pointBordHom _)).trans
        (Category.assoc _ _ _).symm)))

/-- **It is seen as an equivalence** by targets with duals. -/
theorem isEquivFor_pointTower (k : ℕ) {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1 + k)}
    (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C) :
    IsEquivFor C (pointTower m k) :=
  have hk : k + 1 ≤ m + 1 + k := by omega
  have hT := isTarget_of_isSymmetricMonoidalComplete hC
  have hI : ∀ {A B : Local.Diagram (m + 1 + k)} (e : A = B), IsEquivFor C (eqToHom e) :=
    fun e => by subst e; exact IsEquivFor.of_isLocal (isLocal_of_isIso (𝟙 _)) hT
  (isEquivFor_sourceTower m k hC hD).comp ((hI _).comp
    (.of_isLocal (@isLocal_of_isIso _ _ _ (pointBordHom hk) (isIso_pointBordHom hk)) hT))

end CobordismSingularities.Looping

end
