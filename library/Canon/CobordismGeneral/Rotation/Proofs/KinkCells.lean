import Canon.CobordismGeneral.Rotation.Proofs.DiscNull
import Canon.Lemmas.CobordismGeneral.Rotation.KinkMoves

/-!
# The cells of the kink

The kink, its halves, its bands and the families that move the folds to the halves of the circle
are the cells the sign of a kink is computed from; at the end of the moves the two folds are the
halves of the circle cut through its middle.

## Main definitions

* `CobordismGeneral.Rotation.kinkCells n`: the cells.

## Main results

* `CobordismGeneral.Rotation.kinkCells_lowerMove_end`, `kinkCells_upperMove_end`: the ends of the
  moves.
* `CobordismGeneral.Rotation.kinkCells_upperBands_first`, `kinkCells_lowerBands_last`: the outer
  bands.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord Bundle
open CobordismGeneral.GammaHom (exchange joinLeft joinRight keepLeft keepRight)

noncomputable section

namespace CobordismGeneral.Rotation

variable {n : ℕ}

/-- The weight of the second vertex vanishes at the first one. -/
theorem ofVertex_one_start (s : ExtSimplex 0) :
    (FoldWeight.ofVertex (1 : Fin 2)).toFun (ExtSimplex.map (Fin.succAbove (1 : Fin 2)) s).1 =
      (FoldWeight.zero 0).toFun s.1 := by
  refine (weight_one_map 0 _ rfl s).trans ?_
  simp [FoldWeight.zero, FoldWeight.const]

/-- The weight of the second vertex is one there. -/
theorem ofVertex_one_end (s : ExtSimplex 0) :
    (FoldWeight.ofVertex (1 : Fin 2)).toFun (ExtSimplex.map (Fin.succAbove (0 : Fin 2)) s).1 =
      (FoldWeight.one 0).toFun s.1 := by
  refine (weight_one_map 1 _ rfl s).trans ?_
  simp [FoldWeight.one, FoldWeight.const]

variable (n)

/-- **The cells of the kink.** -/
def kinkCells : KinkCells (PBordFrGamma (n + 2) (n + 2)) (sourceHom n) (targetHom n) (upperHom n)
    (outerHom n) (lowerHom n) where
  cell := kink n 0
  lower := lowerHalf n (FoldWeight.zero 0)
  upper := upperHalf n (FoldWeight.zero 0)
  bottom := ((lowerHalf n (FoldWeight.zero 0)).reindex (endFace n 0)).gamma ![0, 1, 0]
  top := ((upperHalf n (FoldWeight.zero 0)).reindex (endFace n 1)).gamma ![0, 0, 1]
  bands := bands n (FoldWeight.zero 0) (FoldWeight.zero 0) (FoldWeight.zero 0) fun _ => Or.inl rfl
  lowerMove := lowerFoldTuple n (FoldWeight.ofVertex 1)
  upperMove := upperFoldTuple n (FoldWeight.ofVertex 1)
  lowerBands := lowerBandPair n (FoldWeight.ofVertex 1)
  upperBands := upperBandPair n (FoldWeight.ofVertex 1)
  emptyBottom := emptyEnd n 0
  emptyTop := emptyEnd n 1
  map_cell_lower := kink_reindex_lower _ (by decide)
  map_cell_upper := kink_reindex_upper _ (by decide)
  source_lower := (gamma_left_unit _ (lowerHalf_end _) _ (by decide)).symm
  target_lower := lowerHalf_middle _ _ (by decide) (by decide) (by decide)
  source_upper := upperHalf_middle _ _ (by decide) (by decide) (by decide)
  target_upper := (gamma_right_unit _ (upperHalf_end _) _ (by decide)).symm
  forget_bottom := Subtype.ext (Prod.ext
    (funext fun i => (lowerIntervals_start n 0 i).trans (spatial_point _ _))
    (funext fun β => β.elim0))
  forget_top := Subtype.ext (Prod.ext
    (funext fun i => (upperIntervals_stop n 0 i).trans (spatial_point _ _))
    (funext fun β => β.elim0))
  lowerMove_start := (lowerFoldTuple_spatial _ _ _ ofVertex_one_start).trans
    (congrArg (StableStrTuple.gamma · _) (funext (by decide)))
  upperMove_start := (upperFoldTuple_spatial _ _ _ ofVertex_one_start).trans
    (congrArg (StableStrTuple.gamma · _) (funext (by decide)))
  source_lowerMove := Subtype.ext (Prod.ext
    (funext fun i => (lowerIntervals_start n 1 i).trans (spatial_constant _ _ _))
    (funext fun j =>
      (lowerFoldTuple_end (FoldWeight.ofVertex 1) j).trans (fromZero_empty _ j).symm))
  target_lowerMove := lowerFoldTuple_middle _ _ (by decide) (by decide)
  source_upperMove := upperFoldTuple_middle _ _ (by decide) (by decide)
  target_upperMove := Subtype.ext (Prod.ext
    (funext fun i => (upperIntervals_stop n 1 i).trans (spatial_constant _ _ _))
    (funext fun j =>
      (upperFoldTuple_end (FoldWeight.ofVertex 1) j).trans (fromZero_empty _ j).symm))
  lowerBands_start := (lowerBandPair_spatial _ _ _ ofVertex_one_start).trans
    (congrArg (StableStrTuple.gamma · _) (funext (by decide)))
  upperBands_start := (upperBandPair_spatial _ _ _ ofVertex_one_start).trans
    (congrArg (StableStrTuple.gamma · _) (funext (by decide)))
  middle_band := lowerBandPair_middle _ _ _ (by decide) (by decide) (by decide) (by decide)
  bands_end := (lowerBandPair_spatial _ _ _ ofVertex_one_end).trans
    ((lowerBandPair_one n 0 _ (by decide) (by decide)).trans
      (congrArg (fun p => StableStrTuple.gamma exchange.hom.toFun p)
        (upperBandPair_spatial _ _ _ ofVertex_one_end).symm))

/-- At the end of its move the lower fold is the lower half of the circle. -/
theorem kinkCells_lowerMove_end :
    (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (arrowLevel n)).δ 0 (kinkCells n).lowerMove =
      (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (lowerHom n)).app (op ⦋0⦌) (cutCircle n) :=
  (lowerFoldTuple_spatial _ _ _ ofVertex_one_end).trans (cutCircle_lowerFoldTuple n).symm

/-- At the end of its move the upper fold is the upper half of the circle. -/
theorem kinkCells_upperMove_end :
    (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).obj (arrowLevel n)).δ 0 (kinkCells n).upperMove =
      (((PBordFrGamma (n + 2) (n + 2)).obj (1 : ℕ)).map (upperHom n)).app (op ⦋0⦌) (cutCircle n) :=
  (upperFoldTuple_spatial _ _ _ ofVertex_one_end).trans (cutCircle_upperFoldTuple n).symm

/-- The band of the upper fold away from the lower one is the first band. -/
theorem kinkCells_upperBands_first :
    (((PBordFrGamma (n + 2) (n + 2)).map (SegalGamma.segalMorphism 2 0)).app
        (objectLevel n)).app (op ⦋1⦌) (kinkCells n).upperBands =
      ArcFamily.tuple (fun _ : Fin 1 => band n (FoldWeight.ofVertex (1 : Fin 2)) 0)
        (ArcFamily.areDisjoint_of_subsingleton _) :=
  upperBandPair_first _ _ (by decide) (by decide)

/-- The band of the lower fold away from the upper one is the last band. -/
theorem kinkCells_lowerBands_last :
    (((PBordFrGamma (n + 2) (n + 2)).map (SegalGamma.segalMorphism 2 1)).app
        (objectLevel n)).app (op ⦋1⦌) (kinkCells n).lowerBands =
      ArcFamily.tuple (fun _ : Fin 1 => band n (FoldWeight.ofVertex (1 : Fin 2)) 2)
        (ArcFamily.areDisjoint_of_subsingleton _) :=
  lowerBandPair_last _ _ (by decide) (by decide)

/-- At the end of its move that band is the first band of the circle. -/
theorem kinkCells_upperBands_end :
    (((PBordFrGamma (n + 2) (n + 2)).map (SegalGamma.segalMorphism 2 0)).app
        (objectLevel n)).app (op ⦋0⦌)
          ((((PBordFrGamma (n + 2) (n + 2)).obj (2 : ℕ)).obj (objectLevel n)).δ 0
            (kinkCells n).upperBands) =
      ArcFamily.tuple (fun _ : Fin 1 => band n (FoldWeight.one 0) 0)
        (ArcFamily.areDisjoint_of_subsingleton _) :=
  (congrArg (StableStrTuple.gamma (SegalGamma.segalMorphism 2 0).hom.toFun)
    (upperBandPair_spatial _ _ _ ofVertex_one_end)).trans
    (upperBandPair_first _ _ (by decide) (by decide))

end CobordismGeneral.Rotation

end
