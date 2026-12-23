import Canon.CobordismProgram.Wall.Proofs.Base.Cap.UpperTurn
import Canon.CobordismProgram.Wall.Proofs.Base.Halves

/-!
# Walls read backwards into the upper part

The upper hemisphere of a cap ends at the cap one dimension down read backwards, tilted at height
one and descended at the height.  So these reflections, tilts and descents, read in one direction
more, map the walls read backwards into the upper part and those which are regular into the
overlap, and targets with duals see both as equivalences.

## Main definitions

* `CobordismProgram.Walls.descendHalf k`, `descendBoth k`: descending on the halves of sliced
  walls.
* `CobordismProgram.Walls.upperReversalMap k`, `overlapReversalMap k`: the maps.

## Main results

* `CobordismProgram.Walls.overlapReversalMap_homOfLE`: they agree.
* `CobordismProgram.Walls.isWeakEquivalence_precomp_upperReversalMap`,
  `isWeakEquivalence_precomp_overlapReversalMap`
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism
open CobordismLow (Local.Sub Local.model Local.isTarget_of_isSymmetricMonoidalComplete)
open CobordismLow.Opens (fieldBord)
open CobordismGeneral.Slices (forgetLast slicedType)
open CobordismGeneral.Values (revIndex)
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Wall (wallSide)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ}

/-- Both halves are even in the times off the height. -/
theorem InBothHalves.of_neg_off_height {x : ℝ} {b b' : Fin (k + 1 + 1) → ℝ}
    (h : InBothHalves x b) (hi : ∀ i, i ≠ heightIndex k → b' i = -b i)
    (hh : b' (heightIndex k) = b (heightIndex k)) : InBothHalves x b' :=
  ⟨h.1.of_neg_off_height hi hh, h.2.imp_right fun h ↦ h.of_neg_off_height hi hh⟩

variable (k)

/-- **Descending on the upper half of sliced walls.** -/
def descendHalf : (slicedWallSubOn (InWallHalf (k := k) 1)).toDiagram ⟶
    (slicedWallSubOn (InWallHalf (k := k) 1)).toDiagram :=
  Local.Sub.restrictMap (heightDescend k) _ _
    fun z h ↦ mem_heightDescend (fun _ _ _ hi hh h ↦ h.of_neg_off_height hi hh) z h

/-- **Descending on the sliced walls in both halves.** -/
def descendBoth : (slicedWallSubOn (InBothHalves (k := k))).toDiagram ⟶
    (slicedWallSubOn (InBothHalves (k := k))).toDiagram :=
  Local.Sub.restrictMap (heightDescend k) _ _
    fun z h ↦ mem_heightDescend (fun _ _ _ hi hh h ↦ h.of_neg_off_height hi hh) z h

/-- Descending on the upper half is an isomorphism. -/
theorem isIso_descendHalf : IsIso (descendHalf k) := by
  have e : descendHalf k ≫ descendHalf k = 𝟙 _ :=
    (cancel_mono (slicedWallSubOn (InWallHalf (k := k) 1)).ι).1
      (congrArg ((slicedWallSubOn (InWallHalf (k := k) 1)).ι ≫ ·) (heightDescend_heightDescend k))
  exact ⟨descendHalf k, e, e⟩

/-- So is it on both halves. -/
theorem isIso_descendBoth : IsIso (descendBoth k) := by
  have e : descendBoth k ≫ descendBoth k = 𝟙 _ :=
    (cancel_mono (slicedWallSubOn (InBothHalves (k := k))).ι).1
      (congrArg ((slicedWallSubOn (InBothHalves (k := k))).ι ≫ ·) (heightDescend_heightDescend k))
  exact ⟨descendBoth k, e, e⟩

/-- **The walls read backwards into the upper part.** -/
def upperReversalMap :
    forgetLast (k + 1) ⋙ revIndex (Fin.last k) ⋙ (sideSub (wallSide k)).toDiagram ⟶
      (upperBase k).toDiagram :=
  Functor.whiskerLeft (forgetLast (k + 1))
      ((wallReversal (Fin.last k)).inv ≫ halfWallTilt k one_ne_zero ≫ descendHalf k) ≫
    wallProduct (InWallHalf 1)

/-- **The regular walls read backwards into the overlap.** -/
def overlapReversalMap :
    forgetLast (k + 1) ⋙ revIndex (Fin.last k) ⋙ (baseSub k).toDiagram ⟶
      (overlapBase k).toDiagram :=
  Functor.whiskerLeft (forgetLast (k + 1))
      ((baseReversal (Fin.last k)).inv ≫ baseTilt k ≫ descendBoth k) ≫
    wallProduct InBothHalves

/-- **The two maps agree.** -/
theorem overlapReversalMap_homOfLE :
    Functor.whiskerLeft (forgetLast (k + 1)) (Functor.whiskerLeft (revIndex (Fin.last k))
        (Local.Sub.homOfLE (baseSub_le_wallSide k))) ≫ upperReversalMap k =
      overlapReversalMap k ≫ Local.Sub.homOfLE overlapBase_le_upperBase := by
  have e : wallProduct (InBothHalves (k := k)) ≫ Local.Sub.homOfLE overlapBase_le_upperBase =
      Functor.whiskerLeft (forgetLast (k + 1))
        (Local.Sub.homOfLE (slicedWallSubOn_inBothHalves_le k)) ≫ wallProduct (InWallHalf 1) := rfl
  have e' : descendBoth k ≫ Local.Sub.homOfLE (slicedWallSubOn_inBothHalves_le k) =
      Local.Sub.homOfLE (slicedWallSubOn_inBothHalves_le k) ≫ descendHalf k := rfl
  rw [upperReversalMap, overlapReversalMap, Category.assoc, e, ← Functor.whiskerLeft_comp_assoc,
    ← Functor.whiskerLeft_comp_assoc]
  refine congrArg (fun f ↦ Functor.whiskerLeft (forgetLast (k + 1)) f ≫
    wallProduct (InWallHalf 1)) ?_
  simp only [Category.assoc]
  rw [← reassoc_of% baseReversal_ι (Fin.last k), ← reassoc_of% baseTilt_homOfLE k, ← e']

variable {k}

section Upper

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (k + 1 + 1)}
  (hC : IsSymmetricMonoidalComplete C)

include hC in
/-- **A target sees the upper part as the walls read backwards.** -/
theorem isWeakEquivalence_precomp_upperReversalMap :
    Canon.IsWeakEquivalence (mapSpace.precomp (upperReversalMap k) (Local.model C)) := by
  have := isIso_descendHalf k
  rw [upperReversalMap, Canon.mapSpace.precomp_comp]
  exact ((isLocal_wallProduct _).isWeakEquivalence
      (Local.isTarget_of_isSymmetricMonoidalComplete hC)).comp
    (CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast
      ((CobordismLow.Local.isLocal_of_isIso _).comp
        ((isLocal_halfWallTilt k _).comp (CobordismLow.Local.isLocal_of_isIso _))) hC)

end Upper

section Overlap

variable {j : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 1 + 1)}
  (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (hframed : ∀ m ≤ j + 2, ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} m,
    IsSymmetricMonoidalComplete D → HasDuals D →
      HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint m D))
  (hwalls : ∀ m ≤ j + 1, ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (m + 1),
    IsSymmetricMonoidalComplete D → HasDuals D →
      HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing m D))

include hC hd hframed hwalls in
/-- **A target with duals sees the overlap as the regular walls read backwards.** -/
theorem isWeakEquivalence_precomp_overlapReversalMap :
    Canon.IsWeakEquivalence (mapSpace.precomp (overlapReversalMap (j + 1)) (Local.model C)) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hTr := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC
  have hTrT := Local.isTarget_of_isSymmetricMonoidalComplete hTr
  have hdT := CobordismGeneral.Slices.hasDuals_truncation (j + 1).succ_pos hd
  have := isIso_descendBoth (j + 1)
  have hB : Canon.IsWeakEquivalence (mapSpace.precomp
      ((baseReversal (Fin.last (j + 1))).inv ≫ baseTilt (j + 1) ≫ descendBoth (j + 1))
      (Local.model (C ⋙ NUpleSimplicialSpace.truncation (j + 1 + 1) 1))) := by
    rw [Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
    exact (((CobordismLow.Local.isLocal_of_isIso (descendBoth (j + 1))).isWeakEquivalence hTrT).comp
      (isWeakEquivalence_precomp_baseTilt hTr hdT (hwalls j j.le_succ)
        (hwalls (j + 1) le_rfl _ hTr hdT) (hframed (j + 1) (j + 1).le_succ)
        (hframed (j + 2) le_rfl _ hTr hdT))).comp
      ((CobordismLow.Local.isLocal_of_isIso _).isWeakEquivalence hTrT)
  have hA := (isLocal_wallProduct (InBothHalves (k := j + 1))).isWeakEquivalence hT
  rw [overlapReversalMap, Canon.mapSpace.precomp_comp]
  exact hA.comp (CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast_of hC hB)

end Overlap

end CobordismProgram.Walls
