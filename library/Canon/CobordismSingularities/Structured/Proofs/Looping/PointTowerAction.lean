import Canon.CobordismSingularities.Structured.Proofs.Looping.FramedTowerAction
import Canon.CobordismSingularities.Structured.Proofs.Looping.PointAction
import Canon.CobordismSingularities.Structured.Proofs.Looping.PointDatum
import Canon.CobordismSingularities.Structured.Proofs.Looping.SourceEquivariance

/-!
# The suspended end of the half-interval goes equivariantly to the point datum

Suspended `k` times, the bordisms of the end of the half-interval of dimension `m + 1` map to the
bordisms of the datum of the point of codimension `k + 1` in dimension `m + 1 + k`.  The map
commutes with `O(m)`, which rotates there all strata by `diag(g, 1)`.

## Main definitions

* `CobordismSingularities.Looping.pointBlockModObj hc h X`: that action on the point datum.

## Main results

* `CobordismSingularities.Looping.isModHom_pointTower_app`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherCat HigherBord CobordismLow
  CobordismLow.Local
open CobordismSingularities.Collar (sourceSub pointBordHom blockMatrix)

noncomputable section

namespace CobordismSingularities.Looping

variable {d N c : ℕ}

/-- The action of `O(d)`, `d ≤ N - (c + 1)`, on the bordisms of the datum of the point of
codimension `c + 1`. -/
abbrev pointBlockModObj (hc : c + 1 ≤ N) (h : d ≤ N - (c + 1)) (X : Local.Index N) :
    ModObj (orthSimplices d) ((Functor.uncurry.obj (Collar.pointDatum N c hc).bord).obj X) :=
  ((Mod.comap (extSing.map (blockMatrix h))).obj
    (((Collar.pointMod N c hc).obj X.1).obj X.2)).mod

/-- The source of as many frame vectors goes equivariantly to the point datum. -/
theorem isModHom_eqToHom_pointBordHom (hc : c + 1 ≤ N) (e : d = N - (c + 1))
    (he : (sourceSub d N).toDiagram = (sourceSub (N - (c + 1)) N).toDiagram)
    (X : Local.Index N) :
    letI := pointBlockModObj hc e.le X
    IsModHom (orthSimplices d) ((eqToHom he ≫ pointBordHom hc).app X) := by
  subst e
  let _ := pointBlockModObj hc (le_refl _) X
  rw [eqToHom_refl, Category.id_comp]
  refine (isModHom_iff_smulApp _ _ _ _).2 fun L g p ↦ ?_
  refine (pointBordHom_rotate hc g p).trans ?_
  exact congrArg (fun γ => Collar.rotateShapeTuple (X := (Collar.pointDatum N c hc).toShape)
    (Collar.isRotationStableGraphs_pointShape hc) γ (((pointBordHom hc).app X).app L p))
    (ContinuousMap.ext fun s => (blockMatrix_self _ _).symm)

/-- **The suspended bordisms of the end of the half-interval go equivariantly to the bordisms of
the point datum.** -/
theorem isModHom_pointTower_app (m k : ℕ) (X : Local.Index (m + 1 + k)) :
    letI := iterSuspModObj (orthSimplices m) (Functor.uncurry.obj (halfEndDatum m).bord) k X
    letI := pointBlockModObj (show k + 1 ≤ m + 1 + k by omega)
      (show m ≤ m + 1 + k - (k + 1) by omega) X
    IsModHom (orthSimplices m) ((pointTower m k).app X) := by
  let _ := iterSuspModObj (orthSimplices m) (Functor.uncurry.obj (halfEndDatum m).bord) k X
  let _ := pointBlockModObj (show k + 1 ≤ m + 1 + k by omega)
      (show m ≤ m + 1 + k - (k + 1) by omega) X
  have _ := isModHom_sourceTower m k X
  have e : m = m + 1 + k - (k + 1) := by omega
  have _ := isModHom_eqToHom_pointBordHom (show k + 1 ≤ m + 1 + k by omega) e
    (congrArg (fun j => (sourceSub j (m + 1 + k)).toDiagram) e) X
  exact (inferInstance : IsModHom (orthSimplices m) ((sourceTower m k).app X ≫
    (eqToHom (congrArg (fun j => (sourceSub j (m + 1 + k)).toDiagram) e) ≫
      pointBordHom _).app X))

end CobordismSingularities.Looping

end
