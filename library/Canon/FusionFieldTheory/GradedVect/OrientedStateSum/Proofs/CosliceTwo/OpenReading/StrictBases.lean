/-
The strict rows in the bases over the strict grids.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.StrictSection
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.FamilySteps
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ForgetBase
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LevelsReading
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.PinnedUnits

/-!
# The strict rows at a unit

The rows of an edge of the levels are read on the bases over the strict grids.  There the rows of
an object are the vertex of its row, and those of an edge are its cell with no move: on a row
constant in the columns the paths of the vertical edge are constant.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.baseTail`, `baseRowValue`: objects and edges of the strict bases.
* `FusionFieldTheory.CosliceTwo.toBase_baseTail`, `toBase_baseRowValue`: **the levels factor.**
* `FusionFieldTheory.CosliceTwo.strictRowsUnit_baseTail`, `strictRowsUnit_baseRowValue`:
  **their values on the strict rows.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom colLevels colCollapse lineFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The base at one label moves with the length by the maps of lines. -/
private theorem baseFunctor_map_line (m : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)
    {n n' : SimplexCategory} (f : n ⟶ n') :
    ((Codiagonal.baseFunctor.obj C).obj (m : SegalGamma)).map (lineFunctor.map f).op =
      (totalEvalMap m f).app (rowsConstant.obj C) :=
  rfl

/-- Simplicial spaces over grids, read by length, move with the length by the maps of lines. -/
private theorem byLength_flip_map_app (m : ℕ)
    (G : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 1))
    {n n' : SimplexCategory} (f : n ⟶ n') (q : (Fin 2 → SimplexCategory)ᵒᵖ) :
    (((byLength.obj G).flip.map f.op).app (m : SegalGamma)).app q =
      ((G.obj q).obj (m : SegalGamma)).map (lineFunctor.map f).op :=
  rfl

variable (Z : Canon.GammaSpace.{0} 3) (m : ℕ)

/-- The rows of the strict grids, restricted to a rectangle. -/
theorem strictRowsUnit_restrict {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : Codiagonal.IsBelow f g) :
    strictRowsUnit Z m n ≫ Functor.whiskerLeft colLevels.op
        (gridValueMap Z rowsConstant (restrictNat m f g h)) =
      Functor.whiskerLeft colLevels.op
        (placeRowsMove Z m (pairHom f (SimplexCategory.const b ⦋0⦌ 0)) ≫ toRowsValue Z m a b) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  let B := Codiagonal.rowCells ((gridPower Z).obj (colLevels.op.obj q))
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Codiagonal.ofSquares_restrict (Codiagonal.constantColumns B) m
    f g h)).trans ?_
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  refine Eq.trans ((B.obj (m : SegalGamma)).map_comp _ _).symm ?_
  exact congrArg (((gridPower Z).obj (colLevels.op.obj q)).obj (m : SegalGamma)).map
    (Quiver.Hom.unop_inj (funext fun i ↦ by
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

/-- The totals over the strict grids, over all grids. -/
def baseStrict (n : SimplexCategory) :
    ((baseLevels Z).obj (op n)).obj (m : SegalGamma) ⟶ gridValue Z rowsConstant (totalEval m n) :=
  strictValue Z (totalEval m n)

/-- The rows of the levels are those of their strict bases. -/
theorem levelsReading_image (n : SimplexCategory) :
    levelsReading Z m n ≫ resolvedImage _ =
      ((toBase Z).app (op n)).app (m : SegalGamma) ≫ baseStrict Z m n := by
  have h : pinnedToResolved Z (totalEval m n) ≫ resolvedImage _ =
      hoPullbackFunctor.snd _ _ ≫ strictValue Z (totalEval m n) :=
    hoPullbackMap_snd ..
  rw [levelsReading, Category.assoc, Category.assoc, h]
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine (congrArg (_ ≫ ·) (Category.id_comp _)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (toBase_app_app_app Z m (op n) q).symm)

variable {Z} {m}

/-- The rows of the objects of the strict bases. -/
def baseTail (ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌) :
    ((baseLevels Z).obj (op ⦋0⦌)).obj (m : SegalGamma) ⟶ stepCells Z m ⦋0⦌ :=
  baseStrict Z m ⦋0⦌ ≫ gridValueMap Z rowsConstant (pointEval m) ≫ ρ

/-- **The rows of the objects of the levels factor through the strict bases.** -/
theorem toBase_baseTail (ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌) :
    ((toBase Z).app (op ⦋0⦌)).app (m : SegalGamma) ≫ baseTail ρ = objectTail ρ := by
  rw [objectTail, objectReading, Category.assoc, resolvedValueMap_image_comp, ← Category.assoc
    (levelsReading Z m ⦋0⦌), levelsReading_image, Category.assoc, baseTail]

/-- The objects at an end of the edges of the strict bases. -/
theorem familyEnd_baseStrict (e : Fin 2) :
    familyEnd (baseLevels Z) m e ≫ baseStrict Z m ⦋0⦌ =
      baseStrict Z m ⦋1⦌ ≫
        gridValueMap Z rowsConstant (totalEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)) := by
  refine NatTrans.ext (funext fun q ↦ ?_)
  refine Eq.trans (congrArg (· ≫ _) ((byLength_flip_map_app m (colLevels.op ⋙ gridBase Z)
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ e) q).trans
      (baseFunctor_map_line m ((gridPower Z).obj (colLevels.op.obj q)) _))) ?_
  exact (NatTrans.congr_app (strictValue_naturality Z
    (totalEvalMap m (SimplexCategory.const ⦋0⦌ ⦋1⦌ e))) q).symm

variable {ρ : rowsValue Z m ⦋0⦌ ⦋0⦌ ⟶ stepCells Z m ⦋0⦌}
  {Q : rowsValue Z m ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z m ⦋0⦌)}
  (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z m e ≫ ρ)
  {σ : rowsValue Z m ⦋1⦌ ⦋0⦌ ⟶ resolved (stepEnds Z m)}
  (hσ' : σ ≫ resolvedImage _ = lift (horEndRows Z m 0 ≫ ρ) (horEndRows Z m 1 ≫ ρ))
  (τ₀ : resolved (resolvedImage (stepEnds Z m)) ⟶ resolved (stepEnds Z m))

/-- Equal composites of maps of invariants, read on the rows before a map out of them. -/
private theorem gridValueMap_comp_congr
    {E E₁ E₂ E' : (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) ⥤ SSet.{0}} {a : E ⟶ E₁}
    {b : E₁ ⟶ E'} {a' : E ⟶ E₂} {b' : E₂ ⟶ E'} (h : a ≫ b = a' ≫ b')
    {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (y : gridValue Z rowsConstant E' ⟶ Y) :
    gridValueMap Z rowsConstant a ≫ gridValueMap Z rowsConstant b ≫ y =
      gridValueMap Z rowsConstant a' ≫ gridValueMap Z rowsConstant b' ≫ y := by
  rw [← Category.assoc, ← Category.assoc, gridValueMap, gridValueMap, gridValueMap, gridValueMap,
    ← Functor.whiskerLeft_comp, ← Functor.whiskerLeft_comp, h]

/-- The rows of the edges of the strict bases, with ends at those of the edge. -/
def baseRowValue : ((baseLevels Z).obj (op ⦋1⦌)).obj (m : SegalGamma) ⟶ resolved (stepEnds Z m) :=
  baseStrict Z m ⦋1⦌ ≫ totalRowValue hQ hσ' τ₀

/-- **The rows of the edges of the levels factor through the strict bases.** -/
theorem toBase_baseRowValue :
    ((toBase Z).app (op ⦋1⦌)).app (m : SegalGamma) ≫ baseRowValue hQ hσ' τ₀ =
      levelsReading Z m ⦋1⦌ ≫ resolvedImage _ ≫ totalRowValue hQ hσ' τ₀ := by
  rw [← Category.assoc (levelsReading Z m ⦋1⦌), levelsReading_image, Category.assoc, baseRowValue]

/-- The ends of the rows of an edge of the strict bases. -/
theorem baseRowValue_image (hτ₀' : τ₀ ≫ resolvedImage (stepEnds Z m) = resolvedImage _) :
    baseRowValue hQ hσ' τ₀ ≫ resolvedImage _ =
      lift (familyEnd (baseLevels Z) m 0 ≫ baseTail ρ)
        (familyEnd (baseLevels Z) m 1 ≫ baseTail ρ) := by
  rw [baseRowValue, Category.assoc, totalRowValue_image hQ hσ' τ₀ hτ₀', totalEnds,
    CartesianMonoidalCategory.comp_lift]
  refine congrArg₂ lift ?_ ?_
  · rw [baseTail, ← Category.assoc (familyEnd _ _ _), familyEnd_baseStrict, Category.assoc]
    exact congrArg (baseStrict Z m ⦋1⦌ ≫ ·) (gridValueMap_comp_congr (horEval_start m) ρ)
  · rw [baseTail, ← Category.assoc (familyEnd _ _ _), familyEnd_baseStrict, Category.assoc]
    exact congrArg (baseStrict Z m ⦋1⦌ ≫ ·) (gridValueMap_comp_congr (verEval_finish m) ρ)

/-- A restriction of the strict rows, read over all grids. -/
theorem strictRowsUnit_value {n a b : SimplexCategory} (f : a ⟶ n) (g : b ⟶ n)
    (h : Codiagonal.IsBelow f g) :
    strictRowsUnit Z m n ≫ baseStrict Z m n ≫
        gridValueMap Z rowsConstant (restrictNat m f g h) =
      Functor.whiskerRight (NatTrans.op colCollapse) _ ≫
        placeRowsMove Z m (pairHom f (SimplexCategory.const b ⦋0⦌ 0)) ≫ toRowsValue Z m a b := by
  have e : baseStrict Z m n ≫ gridValueMap Z rowsConstant (restrictNat m f g h) =
      Functor.whiskerLeft colLevels.op (gridValueMap Z rowsConstant (restrictNat m f g h)) ≫
        strictValue Z (levelEval m a b) :=
    (strictValue_naturality Z (restrictNat m f g h)).symm
  refine (congrArg (strictRowsUnit Z m n ≫ ·) e).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (strictRowsUnit_restrict Z m f g h)).trans ?_))
  exact NatTrans.ext (funext fun q ↦
    (((placeRowsMove Z m (pairHom f (SimplexCategory.const b ⦋0⦌ 0)) ≫
      toRowsValue Z m a b).naturality (colCollapse.app q.unop).op)).symm)

/-- **The rows of a strict object are the vertex of its row.** -/
theorem strictRowsUnit_baseTail (hρ : toRowsValue Z m ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z m) :
    strictRowsUnit Z m ⦋0⦌ ≫ baseTail ρ =
      Functor.whiskerRight (NatTrans.op colCollapse) _ ≫ pointTail Z m := by
  rw [baseTail, reassoc_of% strictRowsUnit_value (Z := Z) (m := m) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)
    (Codiagonal.isBelow_point _ _), hρ]
  refine congrArg (_ ≫ ·) ?_
  rw [show pairHom (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 (pairIndex ⦋0⦌ ⦋0⦌) from
    funext fun i ↦ by fin_cases i <;> exact SimplexCategory.isTerminalZero.hom_ext _ _]
  rw [placeRowsMove, op_id, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
  exact Category.id_comp _

/-- **The rows of a strict edge are its cell.** -/
theorem strictRowsUnit_baseRowValue
    (hρ : toRowsValue Z m ⦋0⦌ ⦋0⦌ ≫ ρ = pointTail Z m)
    (hQ' : toRowsValue Z m ⦋0⦌ ⦋1⦌ ≫ Q =
      rowsVertex Z m (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
        constPaths _)
    (hσ : toRowsValue Z m ⦋1⦌ ⦋0⦌ ≫ σ = edgeRowValue Z m ≫ resolve (stepEnds Z m))
    (hτ₀ : resolve (resolvedImage (stepEnds Z m)) ≫ τ₀ = 𝟙 _) :
    strictRowsUnit Z m ⦋1⦌ ≫ baseRowValue hQ hσ' τ₀ =
      Functor.whiskerRight (NatTrans.op colCollapse) _ ≫ edgeRowValue Z m ≫
        resolve (stepEnds Z m) := by
  have hh := strictRowsUnit_value (Z := Z) (m := m) (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)
    (Codiagonal.isBelow_const_zero _ _)
  have hv := strictRowsUnit_value (Z := Z) (m := m) (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
    (Codiagonal.isBelow_const_last _ _)
  rw [show pairHom (𝟙 ⦋1⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 (pairIndex ⦋1⦌ ⦋0⦌) from
    funext fun i ↦ by
      fin_cases i
      · rfl
      · exact SimplexCategory.isTerminalZero.hom_ext _ _] at hh
  have hh' : strictRowsUnit Z m ⦋1⦌ ≫ baseStrict Z m ⦋1⦌ ≫ totalHorRows Z m =
      Functor.whiskerRight (NatTrans.op colCollapse) _ ≫ toRowsValue Z m ⦋1⦌ ⦋0⦌ := by
    refine hh.trans (congrArg (_ ≫ ·) ?_)
    rw [placeRowsMove, op_id, CategoryTheory.Functor.map_id, Functor.whiskerLeft_id']
    exact Category.id_comp _
  rw [baseRowValue, totalRowValue, comp_movedImage, comp_movedImage,
    movedImage_constPaths τ₀ hτ₀]
  · rw [reassoc_of% hh', hσ]
  · refine pathsProduct_ext ?_ ?_
    · simp only [Category.assoc, pairedPaths_fst, constPaths_whiskerRight]
      rw [← Category.assoc σ (resolvedImage _), hσ']
      simp
    · simp only [Category.assoc, pairedPaths_snd, constPaths_whiskerRight]
      rw [← Category.assoc σ (resolvedImage _), hσ', CartesianMonoidalCategory.lift_snd_assoc]
      rw [reassoc_of% hv, hQ', Category.assoc (horEndRows Z m 1), reassoc_of% hh',
        reassoc_of% toRowsValue_move Z m (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋0⦌), reassoc_of% hρ]
      refine congrArg (_ ≫ ·) ?_
      rw [← Category.assoc, ← Category.assoc (placeRowsMove Z m _) (pointTail Z m)]
      refine congrArg (· ≫ constPaths _) (NatTrans.ext (funext fun q ↦ ?_))
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine congrArg (· ≫ _) (((((gridPower Z).obj q).obj (m : SegalGamma)).map_comp _ _).symm.trans
        (Eq.trans ?_ ((((gridPower Z).obj q).obj (m : SegalGamma)).map_comp _ _)))
      exact congrArg (((gridPower Z).obj q).obj (m : SegalGamma)).map
        (Quiver.Hom.unop_inj (funext fun i ↦ by
          fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)))

end FusionFieldTheory.CosliceTwo
