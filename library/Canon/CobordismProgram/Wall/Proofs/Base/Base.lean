import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Assembly
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.SidesHomotopy
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TurnedPaths
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TriangleStart
import Canon.CobordismProgram.Wall.Proofs.Base.Crossing
import Canon.CobordismProgram.Wall.Proofs.Base.Evaluation
import Canon.CobordismProgram.Wall.Proofs.Base.LowerPart

/-!
# The base of the step: pairs of a theory with a regular wall and a cap

In each dimension of the wall from two on, let the cobordism hypothesis hold, framed in every
dimension and with domain walls in lower ones, and let theories with a wall one dimension down be
pairs with the cap on the wall.  Then evaluation at the crossing is a weak equivalence on pairs
of a theory of the regular walls and a universal cap: over the lower and the upper part of these
walls the cap's sides are the turned sheared sides, and the turned hemispheres join them to the
turned cap one dimension down.  The collared bordisms of the first class map to the regular walls
by a local map, so the same holds for them and a collared crossing.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_collarPairs`: from regular walls to collared bordisms.
* `CobordismProgram.Walls.isWeakEquivalence_basePairs`: pairs over the regular walls.
* `CobordismProgram.Walls.isWeakEquivalence_wallBase`: **the base of the step.**
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherBord CobordismLow
open CobordismLow.Local (part part_mono Sub.homOfLE capPairs pairCorner)
open CobordismLow.Slices (elementMap)
open Canon (mapSpace componentsSubcomplex)
open CobordismGeneral.Generation (cubeCorner cubeCornerBoundary cubeCornerBoundary_le
  exists_isPushout_cubeCorner)
open CobordismGeneral.Values (presentedCaps cubeAll hasDuals_revTarget
  isSymmetricMonoidalComplete_revTarget)
open CobordismProgram.Collar (collarFiltration wallCapBoundary)
open CobordismProgram.Wall (crossingIndex)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismProgram.Walls

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 3)}

/-- **Evaluation at the collared crossing from evaluation at the crossing among regular walls.** -/
theorem isWeakEquivalence_collarPairs (hC : IsSymmetricMonoidalComplete C)
    (h : Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp (capBoundaryBase (j + 1)) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))
        (presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
          (cubeAll pairCorner (j + 1)))).ι ≫
        pullback.fst _ _ ≫
          mapSpace.precomp (elementMap (crossingBase (j + 1))) (Local.model C))) :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp (wallCapBoundary (j + 1)) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹'
            presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
              (cubeAll pairCorner (j + 1)))).ι ≫
        pullback.fst _ _ ≫
          mapSpace.precomp (elementMap (collarCrossing (j + 1))) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  refine isWeakEquivalence_capPairs_of_precomp (φ := collarToBase (j + 1 + 1))
    (Local.isInjectivelyFibrant_model hT) ((isLocal_collarToBase _).isWeakEquivalence hT) _ _ _ _ ?_
  exact h.congr_isHomotopic (((Slices.isHomotopic_precomp_elementMap
    (π₀_mk_collarToBase_collarCrossing (j + 1)) (Local.model C)).symm.precomp _).precomp _)

variable (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (hframed : ∀ m, ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} m,
    IsSymmetricMonoidalComplete D → HasDuals D →
      HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint m D))
  (hwalls : ∀ m ≤ j + 1, ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1),
    IsSymmetricMonoidalComplete D → HasDuals D →
      HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing m D))
  (hpairs : ∀ (D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 2))
    (hD : IsSymmetricMonoidalComplete D), HasDuals D → IsWallPairsForm j D hD)

include hd hframed hwalls hpairs

/-- **Evaluation at the crossing on pairs of a theory of the regular walls and a universal cap.** -/
theorem isWeakEquivalence_basePairs :
    Canon.IsWeakEquivalence
      ((capPairs (mapSpace.precomp (capBoundaryBase (j + 1)) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))
        (presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
          (cubeAll pairCorner (j + 1)))).ι ≫ pullback.fst _ _ ≫
          mapSpace.precomp (elementMap (crossingBase (j + 1))) (Local.model C)) := by
  have hTr := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC
  have hdT := CobordismGeneral.Slices.hasDuals_truncation (j + 1).succ_pos hd
  have hevL := isWeakEquivalence_precomp_lowerCrossing j hC hd (hwalls (j + 1) le_rfl)
    (isWeakEquivalence_precomp_lowerWallMap hC hd (hframed _) (hframed _ C hC hd))
  obtain ⟨e, k, -, hk, sq⟩ := exists_isPushout_cubeCorner (j := j)
  exact isWeakEquivalence_cubeCapPairs_of_cover hC hd.2 (iL := Sub.homOfLE lowerBase_le_baseSub)
    (iR := Sub.homOfLE (regularClass_le_baseSub (n := j + 1 + 1) (InWallHalf 1))) rfl
    (isWeakEquivalence_restrictBase hC) hevL
    (isHomotopic_precomp_lowerCrossing j rfl _) homOfLE_turnedSides
    cubeEdgeFace_turnedSides cubeEdgeEnds_turnedLeftSide turnedRightEnds_homOfLE
    (isHomotopic_precomp_turnedSides j _)
    (fun z ↦ π₀_mk_cubeSide_turnedLeftSide_mem hC hd.2 z)
    (isPairsForm_turnedCap hTr (hpairs _ hTr hdT))
    (isPairsForm_turnedCap (isSymmetricMonoidalComplete_revTarget (Fin.last (j + 1)) hTr)
      (hpairs _ _ (hasDuals_revTarget hTr hdT (Fin.last (j + 1)))))
    (overlapReversalMap_homOfLE _) (isWeakEquivalence_precomp_upperReversalMap hC)
    (isWeakEquivalence_precomp_overlapReversalMap hC hd (fun m _ ↦ hframed m) hwalls) sq hk
    (turnedOverlapPath_comp j) ι₁_turnedOverlapPath ι₁_turnedUpperPath
    (ι₀_reversedCube_turnedUpperPath hk) (turnedLowerPath j) ι₀_turnedLowerPath
    ι₁_turnedLowerPath leftEdgePoint_turnedLowerStart ι₀_turnedOverlapPath
    turnedOverlapStart_topPoint

/-- **The base of the step**: evaluation at a collared crossing on pairs of a theory of the
collared bordisms with regular wall and a universal cap. -/
theorem isWeakEquivalence_wallBase :
    Canon.IsWeakEquivalence
      ((componentsSubcomplex (pullback (mapSpace.precomp (wallCapBoundary (j + 1)) (Local.model C))
        (mapSpace.precomp (Sub.homOfLE (part_mono (cubeCornerBoundary_le (j + 1))))
          (Local.model C))) (SSet.mapπ₀ (pullback.snd _ _) ⁻¹'
            presentedCaps (B := (part (cubeCorner (j + 1))).toDiagram) hC
              (cubeAll pairCorner (j + 1)))).ι ≫
        pullback.fst _ _ ≫
          mapSpace.precomp (elementMap (collarCrossing (j + 1))) (Local.model C)) :=
  isWeakEquivalence_collarPairs hC (isWeakEquivalence_basePairs hC hd hframed hwalls hpairs)

end CobordismProgram.Walls
