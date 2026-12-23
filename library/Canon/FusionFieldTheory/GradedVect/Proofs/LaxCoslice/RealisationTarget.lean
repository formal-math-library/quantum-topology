/-
The category under the unit along a map of targets.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.DecalageMap
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisationBase
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# The realisation along a map of targets

A map of targets carries the unit points to those of the image of the point, and the map of
décalages carries the diagonal of the décalage at the unit to that at the image. So the functors
realising objects under the units commute strictly with the maps.

## Main results

* `FusionFieldTheory.Codiagonal.diagonalTotal_target`: the diagonals commute with the maps.
* `FusionFieldTheory.Codiagonal.realiseUnder_target`: **so do the realisations.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Extension (targetMap targetMarkMap)

noncomputable section

namespace FusionFieldTheory.Codiagonal

open MarkedDecalage PinnedDecalage
open Dualizable (levelsMap zeroFunctor)

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (F : C ⟶ C')
  {e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
  {e' : ((C'.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌}
  (he : ((F.app (0 : ℕ)).app (op pointIndex)).app (op ⦋0⦌) e = e')

include he in
/-- A map of targets carries the unit points to those of the image. -/
theorem mapPoint_unitPoint_target (r : SegalGamma) :
    mapPoint (HigherCat.Bridge.cellsMap 1 (F.app r)) (unitPoint C e r) = unitPoint C' e' r := by
  subst he
  let k : cellPlace ⦋0⦌ ⦋0⦌ ⟶ pointIndex := entriesHom (𝟙 _) (𝟙 _)
  have h : ((C.map (SegalGamma.unitHom r)).app (op pointIndex) ≫ (C.obj r).map k.op) ≫
        (F.app r).app (op (cellPlace ⦋0⦌ ⦋0⦌)) =
      (F.app (0 : ℕ)).app (op pointIndex) ≫ (C'.map (SegalGamma.unitHom r)).app (op pointIndex) ≫
        (C'.obj r).map k.op := by
    rw [Category.assoc, (F.app r).naturality, ← Category.assoc, ← NatTrans.comp_app, F.naturality,
      NatTrans.comp_app, Category.assoc]
  exact congrArg (fun t => t.app (op ⦋0⦌) e) h

/-- The levels of the cells of the cone are natural in the target. -/
theorem coneCellsApp_target (r : SegalGamma) (a q : SimplexCategory) :
    ((coneMap (HigherCat.Bridge.cellsMap 1 (F.app r))
        (mapPoint_unitPoint_target F he r)).app (op a)).app (op q) ≫ coneCellsApp e' r a q =
      coneCellsApp e r a q ≫
        (((decalageMap F).app r).app (op (cellPlace a q))) := by
  let k := cellPlace a q
  refine map_sq (f₁ := ((coneSource ((C.obj r).cells 1)).app (op a)).app (op q))
    (g₁ := ((coneTarget ((C.obj r).cells 1) (unitPoint C e r)).app (op a)).app (op q))
    (δ' := (cellsOf F shiftLevels).app (r, op k))
    (ε' := (pairOf (cellsOf F rowLevels) (unitOf F)).app (r, op k))
    (η' := (pairOf (cellsOf F (𝟭 _)) (cellsOf F colLevels)).app (r, op k))
    (congrArg (fun t => (t.app (op a)).app (op q))
      (coneSource_naturality (HigherCat.Bridge.cellsMap 1 (F.app r))))
    (congrArg (fun t => (t.app (op a)).app (op q))
      (coneTarget_naturality (HigherCat.Bridge.cellsMap 1 (F.app r))
        (mapPoint_unitPoint_target F he r)))
    _ _ _ _ (NatTrans.congr_app (decalageLeg_cellsOf F) (r, op k))
    (NatTrans.congr_app (unitLeg_cellsOf F) (r, op k)) ?_ ?_ ?_
  · exact ((F.app r).naturality _).symm
  · refine (tensorHom_comp_tensorHom _ _ (rowCell C' r a q)
      (SSet.const e')).trans ((congrArg₂ (· ⊗ₘ ·) ((F.app r).naturality _).symm ?_).trans
      (tensorHom_comp_tensorHom _ _ _ _).symm)
    exact (SSet.comp_const _ _).trans ((congrArg SSet.const he).symm.trans
      (SSet.const_comp e _).symm)
  · refine (tensorHom_comp_tensorHom _ _ (𝟙 _) (colCell C' r a q)).trans
      ((congrArg₂ (· ⊗ₘ ·) ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((F.app r).naturality _).symm).trans (tensorHom_comp_tensorHom _ _ _ _).symm)

/-- The diagonal as squares is natural in the target. -/
theorem diagonalSquares_target {D D' : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (G : D ⟶ D')
    (r : SegalGamma) :
    diagonalSpaceMap (HigherCat.Bridge.cellsMap 1 (G.app r)) ≫ diagonalSquares D' r =
      diagonalSquares D r ≫ Functor.whiskerLeft lineFunctor.op ((squaresMap G).app r) := by
  refine NatTrans.ext (funext ?_)
  rintro ⟨n⟩
  exact ((G.app r).naturality _).symm

variable (hC : IsSymmetricMonoidalComplete C) (hC' : IsSymmetricMonoidalComplete C')

/-- **The diagonals commute with a map of targets.** -/
theorem diagonalTotal_target (r : SegalGamma) :
    diagonalSpaceMap (spaceMap (targetMarkMap hC hC' F r) (mapPoint_unitPoint_target F he r)) ≫
        diagonalTotal C' e' r =
      diagonalTotal C e r ≫
        Functor.whiskerLeft lineFunctor.op ((map (decalageMap F)).app r) := by
  have h := toCone_map (u := unitPoint C e r) (HigherCat.Bridge.cellsMap 1 (F.app r))
    (targetMarkMap hC hC' F r) rfl (mapPoint_unitPoint_target F he r)
    (mapPoint_unitPoint_target F he r)
  have hc : coneMap (HigherCat.Bridge.cellsMap 1 (F.app r)) (mapPoint_unitPoint_target F he r) ≫
        coneCells e' r =
      coneCells e r ≫ HigherCat.Bridge.cellsMap 1 ((decalageMap F).app r) :=
    ofLevels_comm _ _ (coneCellsApp_target F he r)
  have hn : (squaresMap (decalageMap F)).app r ≫ (ofSquares (decalage C')).app r =
      (ofSquares (decalage C)).app r ≫ (map (decalageMap F)).app r :=
    (NatTrans.congr_app (ofSquares_map (decalageMap F)) r).symm
  have hd : diagonalSpaceMap (spaceMap (targetMarkMap hC hC' F r)
          (mapPoint_unitPoint_target F he r)) ≫
        diagonalSpaceMap (toCone (unitPoint C' e' r) ≫ coneCells e' r) =
      diagonalSpaceMap (toCone (unitPoint C e r) ≫ coneCells e r) ≫
        diagonalSpaceMap (HigherCat.Bridge.cellsMap 1 ((decalageMap F).app r)) :=
    ((diagonalSpaceMap_comp _ _).symm.trans (congrArg diagonalSpaceMap
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coneCells e' r) h).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hc).trans
          (Category.assoc _ _ _).symm)))))).trans (diagonalSpaceMap_comp _ _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hd).trans ?_)
  rw [diagonalTotal, Category.assoc, Category.assoc,
    reassoc_of% (diagonalSquares_target (decalageMap F) r), Category.assoc,
    ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, hn]

include he in
/-- **The realisations commute with a map of targets.** -/
theorem realiseUnder_target (r : SegalGamma)
    (hr : (targetMap hC hC' F r).obj ⟨unitPoint C e r⟩ = ⟨unitPoint C' e' r⟩) :
    BicatCoslice.map (targetMap hC hC' F r) hr ⋙ realiseUnder e' hC' r =
      realiseUnder e hC r ⋙ hoCat.map ((map (decalageMap F)).app r) := by
  have h₁ := realise_natural (targetMarkMap hC hC' F r) (mapPoint_unitPoint_target F he r)
    (isSegalSpace_under hC r) (isSegalSpace_under hC' r)
    (Functor.whiskerLeft lineFunctor.op ((map (decalageMap F)).app r))
    (diagonalTotal_target F he hC hC' r) (fun c _ => isPath_label hC c)
    (fun c _ => isPath_label hC' c) (o := ⟨unitPoint C e r⟩) rfl hr rfl
  have h₃ := strictInverse_natural _ (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC r))
    _ (bijective_zeroFunctor_obj (isCompleteNFoldSegal_under hC' r)) _ _
    (zeroFunctor_natural (isCompleteNFoldSegal_under hC r) (isCompleteNFoldSegal_under hC' r)
      ((map (decalageMap F)).app r))
  have h₂ : HoPoint.map (hZ := isSegalSpace_under hC r) (hZ' := isSegalSpace_under hC' r)
        (Functor.whiskerLeft lineFunctor.op ((map (decalageMap F)).app r)) ⋙
      HoPoint.map (hZ' := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_under hC' r)).1)
        (lineZero _) =
      HoPoint.map (hZ' := (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_under hC r)).1)
        (lineZero _) ⋙ HoPoint.map (levelsMap ((map (decalageMap F)).app r)) := by
    rw [← HoPoint.map_comp, ← HoPoint.map_comp, lineZero_map]
  rw [realiseUnder, realiseUnder, ← Functor.assoc]
  refine (congrArg (· ⋙ _) h₁).trans ?_
  rw [Functor.assoc, ← Functor.assoc (HoPoint.map _), h₂, Functor.assoc, h₃]
  rfl

end FusionFieldTheory.Codiagonal
