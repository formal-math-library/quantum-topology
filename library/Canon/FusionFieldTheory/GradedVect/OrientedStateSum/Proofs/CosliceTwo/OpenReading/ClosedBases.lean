/-
The closed edges of the strict bases read at the units.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.StrictBases
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.UnitValues

/-!
# The closed edges of the strict bases

The rows of the closed edges of the levels, with both ends pinned at the units, factor through
the closed edges of the strict bases, and those of the strict rows are the cells of the rows of
all grids, collapsed, with constant paths.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.basePins`, `rowPins`: the two maps to the pinned edges.
* `FusionFieldTheory.CosliceTwo.closedEdgePins_levelsRowValue`: **the levels factor.**
* `FusionFieldTheory.CosliceTwo.strictClosedUnit_basePins`: **the values on the strict rows.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels colCollapse lineFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable (Z : Canon.GammaSpace.{0} 3)

/-- An end of a cell of a row of one step. -/
abbrev rowCellEnd (m : ℕ) (e : Fin 2) :
    placeRows Z m (pairIndex ⦋1⦌ ⦋0⦌) ⟶ placeRows Z m (pairIndex ⦋0⦌ ⦋0⦌) :=
  placeRowsMove Z m (pairHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) (𝟙 ⦋0⦌))

/-- The unit label on the rows. -/
abbrev rowLabel (p : Fin 2 → SimplexCategory) : placeRows Z 0 p ⟶ placeRows Z 1 p :=
  Functor.whiskerLeft (gridPower Z ⋙ rowsConstant)
    (Functor.whiskerRight ((evaluation SegalGamma (NUpleSimplicialSpace.{0} 2)).map
      (SegalGamma.unitHom (1 : ℕ))) ((evaluation _ _).obj (op p)))

/-- The closed edges of the rows over all grids. -/
abbrev closedRows : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  closedPoints (rowCellEnd Z 1 0) (rowCellEnd Z 1 1) (rowLabel Z (pairIndex ⦋0⦌ ⦋0⦌))

/-- The closed edges of the strict rows. -/
abbrev strictClosedRows : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  closedPoints (Functor.whiskerLeft colLevels.op (rowCellEnd Z 1 0))
    (Functor.whiskerLeft colLevels.op (rowCellEnd Z 1 1))
    (Functor.whiskerLeft colLevels.op (rowLabel Z (pairIndex ⦋0⦌ ⦋0⦌)))

/-- A map of rows commutes with the collapse to the strict ones. -/
theorem whiskerLeft_collapse {F G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (α : F ⟶ G) :
    Functor.whiskerLeft colLevels.op α ≫ Functor.whiskerRight (NatTrans.op colCollapse) G =
      Functor.whiskerRight (NatTrans.op colCollapse) F ≫ α :=
  NatTrans.ext (funext fun q ↦ (α.naturality (colCollapse.app q.unop).op).symm)

/-- The strict rows among the rows. -/
def collapseRows : strictClosedRows Z ⟶ closedRows Z :=
  closedPointsMap (Functor.whiskerRight (NatTrans.op colCollapse) _)
    (Functor.whiskerRight (NatTrans.op colCollapse) _)
    (Functor.whiskerRight (NatTrans.op colCollapse) _)
    (whiskerLeft_collapse _) (whiskerLeft_collapse _) (whiskerLeft_collapse _)

/-- The units of the strict rows move with the ends. -/
theorem strictRowsUnit_rowCellEnd (m : ℕ) (e : Fin 2) :
    Functor.whiskerLeft colLevels.op (rowCellEnd Z m e) ≫ strictRowsUnit Z m ⦋0⦌ =
      strictRowsUnit Z m ⦋1⦌ ≫ familyEnd (baseLevels Z) m e := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let B := Codiagonal.rowCells ((gridPower Z).obj (colLevels.op.obj q))
  refine Eq.trans ?_ (((Codiagonal.baseUnit B).app (m : SegalGamma)).naturality
    (lineFunctor.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op)
  refine congrArg (· ≫ _) ?_
  exact congrArg (((gridPower Z).obj (colLevels.op.obj q)).obj (m : SegalGamma)).map
    (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

/-- The units of the strict rows are natural in the label. -/
theorem strictRowsUnit_rowLabel :
    Functor.whiskerLeft colLevels.op (rowLabel Z (pairIndex ⦋0⦌ ⦋0⦌)) ≫ strictRowsUnit Z 1 ⦋0⦌ =
      strictRowsUnit Z 0 ⦋0⦌ ≫ familyLabel (baseLevels Z) ⦋0⦌ :=
  NatTrans.ext (funext fun q ↦ NatTrans.congr_app ((Codiagonal.baseUnit (Codiagonal.rowCells
    ((gridPower Z).obj (colLevels.op.obj q)))).naturality (SegalGamma.unitHom (1 : ℕ)))
      (op (lineFunctor.obj ⦋0⦌)))

/-- **The units of the closed strict rows.** -/
def strictClosedUnit : strictClosedRows Z ⟶ familyEdges (baseLevels Z) :=
  closedPointsMap (strictRowsUnit Z 1 ⦋1⦌) (strictRowsUnit Z 1 ⦋0⦌) (strictRowsUnit Z 0 ⦋0⦌)
    (strictRowsUnit_rowCellEnd Z 1 0) (strictRowsUnit_rowCellEnd Z 1 1) (strictRowsUnit_rowLabel Z)

/-- The unit label commutes with the vertex of a row. -/
theorem rowLabel_pointTail :
    rowLabel Z (sidePlace ⦋0⦌) ≫ pointTail Z 1 = pointTail Z 0 ≫ stepsUnit Z 1 ⦋0⦌ := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let C := (gridPower Z).obj q
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((C.map (SegalGamma.unitHom (1 : ℕ))).naturality
    (𝟙 _ ≫ Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)).op).symm).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm
  exact label_gridCellValue Z (SegalGamma.unitHom (1 : ℕ)) _ _

variable {Z}
  {ρ₀ : rowsValue Z 0 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 0 ⦋0⦌}
  {ρ : rowsValue Z 1 ⦋0⦌ ⦋0⦌ ⟶ stepCells Z 1 ⦋0⦌}
  {Q : rowsValue Z 1 ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z 1 ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z 1 e ≫ ρ)
  {σ : rowsValue Z 1 ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z 1)}
  (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z 1 0 ≫ ρ) (horEndRows Z 1 1 ≫ ρ))
  {τ₀ : resolved (resolvedImage (stepEnds Z 1)) ⟶ resolved (stepEnds Z 1)}
  (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z 1) = resolvedImage _)
  {K : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {k : K ⟶ stepCells Z 1 ⦋0⦌}
  {j₀ : stepCells Z 0 ⦋0⦌ ⟶ K} (hj : j₀ ≫ k = stepsUnit Z 1 ⦋0⦌)
  (hlabel : familyLabel (baseLevels Z) ⦋0⦌ ≫ baseTail ρ = baseTail ρ₀ ≫ stepsUnit Z 1 ⦋0⦌)

/-- **The closed edges of the strict bases, with both ends pinned.** -/
def basePins : familyEdges (baseLevels Z) ⟶ closedPins k :=
  hoPullbackFunctor.map (baseRowValue hQ hσ' τ₀) ((baseTail ρ₀ ≫ j₀) ⊗ₘ (baseTail ρ₀ ≫ j₀))
    (baseTail ρ ⊗ₘ baseTail ρ)
    (by rw [CartesianMonoidalCategory.lift_map, baseRowValue_image hQ hσ' τ₀ hτ₀'])
    (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hlabel, Category.assoc, hj])

include hj hlabel in
/-- The pins of the units of the levels lie over their rows. -/
theorem levelsPins_spec :
    (objectTail ρ₀ ≫ j₀) ≫ k = familyLabel (levels Z) ⦋0⦌ ≫ objectTail ρ := by
  rw [Category.assoc, hj, ← toBase_baseTail, ← toBase_baseTail, Category.assoc, ← hlabel,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (((toBase Z).app (op ⦋0⦌)).naturality (SegalGamma.unitHom (1 : ℕ))).symm

/-- **The rows of the closed edges of the levels factor through the strict bases.** -/
theorem closedEdgePins_levelsRowValue :
    closedEdgePins (levelsEnd Z 1 0) (levelsEnd Z 1 1) (levelsPins_spec hj hlabel) ≫
        overPins (resolvedImage (stepEnds Z 1)) (k ⊗ₘ k) (levelsRowValue hQ hσ' τ₀)
          (levelsRowValue_image hQ hσ' hτ₀') =
      familyEdgesMap (toBase Z) ≫ basePins hQ hσ' hτ₀' hj hlabel := by
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  refine hoPullbackFunctor.map_congr _ _ ?_ ?_ ?_
  · rw [Category.id_comp, toBase_baseRowValue, levelsRowValue]
  · rw [Category.comp_id, tensorHom_comp_tensorHom, ← Category.assoc, toBase_baseTail]
  · rw [Category.comp_id, tensorHom_comp_tensorHom, toBase_baseTail]

variable (hρ : toRowsValue Z 1 ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z 1)
  (hσ : toRowsValue Z 1 ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z 1 ≫ resolve (stepEnds Z 1))

include hσ' hρ hσ in
/-- The ends of the cell of a row are its vertices. -/
theorem edgeRowValue_rowCellEnd :
    edgeRowValue Z 1 ≫ stepEnds Z 1 =
      lift (rowCellEnd Z 1 0 ≫ pointTail Z 1) (rowCellEnd Z 1 1 ≫ pointTail Z 1) := by
  rw [← resolve_image (stepEnds Z 1), ← Category.assoc, ← hσ, Category.assoc, hσ',
    CartesianMonoidalCategory.comp_lift]
  exact congrArg₂ lift
    (by rw [reassoc_of% toRowsValue_move Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 ⦋0⦌), hρ])
    (by rw [reassoc_of% toRowsValue_move Z 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌), hρ])

/-- **The closed edges of the rows, with both ends pinned.** -/
def rowPins (he : edgeRowValue Z 1 ≫ stepEnds Z 1 =
    lift (rowCellEnd Z 1 0 ≫ pointTail Z 1) (rowCellEnd Z 1 1 ≫ pointTail Z 1)) :
    closedRows Z ⟶ closedPins k :=
  hoPullbackFunctor.map (edgeRowValue Z 1 ≫ resolve (stepEnds Z 1))
    ((pointTail Z 0 ≫ j₀) ⊗ₘ (pointTail Z 0 ≫ j₀)) (pointTail Z 1 ⊗ₘ pointTail Z 1)
    (by rw [CartesianMonoidalCategory.lift_map, Category.assoc, resolve_image, he])
    (by rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.assoc, hj,
      rowLabel_pointTail])

/-- **On the strict rows the closed edges of the bases are the cells of the rows.** -/
theorem strictClosedUnit_basePins (hρ₀ : toRowsValue Z 0 ⦋0⦌ ⦋0⦌ ≫ ρ₀ = pointTail Z 0)
    (hQ' : toRowsValue Z 1 ⦋0⦌ ⦋1⦌ ≫ Q =
      rowsVertex Z 1 (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
        constPaths _)
    (hτ₀ : resolve (resolvedImage (stepEnds Z 1)) ≫ τ₀ = 𝟙 _) :
    strictClosedUnit Z ≫ basePins hQ hσ' hτ₀' hj hlabel =
      collapseRows Z ≫ rowPins hj (edgeRowValue_rowCellEnd hσ' hρ hσ) := by
  rw [strictClosedUnit, basePins, collapseRows, rowPins, closedPointsMap, closedPointsMap,
    hoPullbackFunctor.map_comp, hoPullbackFunctor.map_comp]
  refine hoPullbackFunctor.map_congr _ _ ?_ ?_ ?_
  · exact strictRowsUnit_baseRowValue hQ hσ' τ₀ hρ hQ' hσ hτ₀
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← Category.assoc,
      strictRowsUnit_baseTail hρ₀, Category.assoc]
  · rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, strictRowsUnit_baseTail hρ]

end FusionFieldTheory.CosliceTwo
