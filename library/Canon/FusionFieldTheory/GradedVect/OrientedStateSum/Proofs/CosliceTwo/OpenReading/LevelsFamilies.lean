/-
The squares of the levels at the units, naturally in the label.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.CornerReadings
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.EdgeFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LevelsLabel

/-!
# The squares of the levels at the units, over all labels

The extensions at the units are natural in the label, so at every label they satisfy the
equations asked of the extensions there, and the squares of the levels which they give come from
the label zero at the units.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.UnitExtensions.levelsSquareAt`: the squares at a label.
* `FusionFieldTheory.CosliceTwo.UnitExtensions.levelsSquareFamily`: **they form a family.**
* `FusionFieldTheory.CosliceTwo.UnitExtensions.levelsSquareAt_label`: their naturality.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CartesianMonoidalCategory (lift fst snd)
open FusionFieldTheory.Codiagonal (pairIndex pairHom)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {Z : Canon.GammaSpace.{0} 3}

/-- The paths of the rows start at the strict ends of the squares of the vertical edges. -/
theorem verRows_start {r : ℕ} {ρ : rowsValue Z r ⦋0⦌ ⦋0⦌ ⟶ stepCells Z r ⦋0⦌}
    {Q : rowsValue Z r ⦋0⦌ ⦋1⦌ ⟶ Canon.pathDiagram (stepCells Z r ⦋0⦌)}
    (hQ : ∀ e, Q ≫ Canon.pathDiagram.eval _ e = verEndRows Z r e ≫ ρ)
    {v : chainsTimes (resolvedValue Z (levelEval r ⦋0⦌ ⦋1⦌)) ⟶ unitResolved Z r}
    (hv' : v ≫ unitTail Z r = snd _ _ ≫ resolvedImage _ ≫ verEndRows Z r 0 ≫ ρ) :
    (snd _ _ ≫ resolvedImage _ ≫ totalVerRows Z r ≫ Q) ≫ Canon.pathDiagram.eval _ 0 =
      (chainsInto ◁ resolvedValueMap Z (verEval r) ≫ v) ≫ unitTail Z r := by
  rw [Category.assoc, Category.assoc, Category.assoc, hQ, Category.assoc, hv', ← Category.assoc
    (chainsInto ◁ resolvedValueMap Z (verEval r)), CartesianMonoidalCategory.whiskerLeft_snd,
    Category.assoc, resolvedValueMap_image_comp]

namespace UnitExtensions

variable (E : UnitExtensions Z) (r : ℕ)

/-- At a label the value of the rows extends the vertices. -/
theorem tail_app_cells : toRowsValue Z r ⦋0⦌ ⦋0⦌ ≫ E.tail.app (r : SegalGamma) = pointTail Z r :=
  NatTrans.congr_app E.tail_cells (r : SegalGamma)

/-- At a label the paths join the rows of the ends. -/
theorem path_app_eval (e : Fin 2) :
    E.path.app (r : SegalGamma) ≫ Canon.pathDiagram.eval _ e =
      verEndRows Z r e ≫ E.tail.app (r : SegalGamma) :=
  NatTrans.congr_app (E.path_eval e) (r : SegalGamma)

/-- At a label the paths are constant on the rows. -/
theorem path_app_cells : toRowsValue Z r ⦋0⦌ ⦋1⦌ ≫ E.path.app (r : SegalGamma) =
    rowsVertex Z r (p := sidePlace ⦋1⦌) (Codiagonal.rowCollapse.app (sidePlace ⦋0⦌)) ≫
      constPaths _ :=
  NatTrans.congr_app E.path_cells (r : SegalGamma)

/-- At a label the points extend the cells. -/
theorem point_app_cells :
    toResolvedValue Z r ⦋0⦌ ⦋0⦌ ≫ E.point.app (r : SegalGamma) = unitPointCell Z r :=
  NatTrans.congr_app E.point_cells (r : SegalGamma)

/-- At a label the strict end of a point is its row. -/
theorem point_app_tail : E.point.app (r : SegalGamma) ≫ unitTail Z r =
    resolvedImage (projValue Z (levelEval r ⦋0⦌ ⦋0⦌)) ≫ E.tail.app (r : SegalGamma) :=
  NatTrans.congr_app E.point_tail (r : SegalGamma)

/-- At a label the squares extend the cells. -/
theorem square_app_cells :
    chainsInto ◁ toResolvedValue Z r ⦋0⦌ ⦋1⦌ ≫ E.square.app (r : SegalGamma) =
      unitSquareCell Z r :=
  NatTrans.congr_app E.square_cells (r : SegalGamma)

/-- At a label the strict end of a square is the row of its start. -/
theorem square_app_tail : E.square.app (r : SegalGamma) ≫ unitTail Z r =
    snd _ _ ≫ resolvedImage (projValue Z (levelEval r ⦋0⦌ ⦋1⦌)) ≫ verEndRows Z r 0 ≫
      E.tail.app (r : SegalGamma) :=
  NatTrans.congr_app E.square_tail (r : SegalGamma)

/-- At a label the transport extends the identity. -/
theorem transport_app_cells :
    resolve (unitTail Z r) ≫ E.transport.app (r : SegalGamma) = 𝟙 _ :=
  NatTrans.congr_app E.transport_cells (r : SegalGamma)

/-- At a label the transport carries the image to the strict end. -/
theorem transport_app_tail :
    E.transport.app (r : SegalGamma) ≫ unitTail Z r = resolvedImage (unitTail Z r) :=
  NatTrans.congr_app E.transport_tail (r : SegalGamma)

/-- The values of the rows are natural in the label. -/
theorem tail_label {r' : ℕ} (f : @Quiver.Hom SegalGamma _ r r') :
    gridValueMap Z rowsConstant (levelEvalLabel f ⦋0⦌ ⦋0⦌) ≫ E.tail.app (r' : SegalGamma) =
      E.tail.app (r : SegalGamma) ≫ (stepFamily Z ⦋0⦌).map f :=
  E.tail.naturality f

/-- The family of cells at the units moves the label zero as `unitResolvedLabel` does. -/
theorem unitResolvedFamily_map_unit :
    (unitResolvedFamily Z).map (SegalGamma.unitHom (r : ℕ)) = unitResolvedLabel Z r :=
  rfl

/-- The points come from the label zero at the units. -/
theorem point_label :
    resolvedValueMap Z (levelEvalLabel (SegalGamma.unitHom (r : ℕ)) ⦋0⦌ ⦋0⦌) ≫
        E.point.app (r : SegalGamma) =
      E.point.app ((0 : ℕ) : SegalGamma) ≫ unitResolvedLabel Z r :=
  E.point.naturality (SegalGamma.unitHom (r : ℕ))

/-- The squares of the levels of the extensions at a label. -/
abbrev levelsSquareAt : chainsTimes (levelsAt Z r ⦋1⦌) ⟶ unitResolved Z r :=
  levelsSquare (fun e ↦ E.path_app_eval r e) (E.square_app_tail r) (E.transport.app (r : SegalGamma))

/-- The paths of the rows start at the strict ends, over all labels. -/
theorem verRowsFamily_start :
    (sndFamily (resolvedTotalFamily Z ⦋1⦌) ≫ hoFamilySnd _ _ ≫
        restrictFamily Z rowsConstant (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
          (Codiagonal.isBelow_const_last _ _) ≫ E.path) ≫ pathFamilyEval _ 0 =
      (chainsMap (resolvedRestrictFamily Z (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 ⦋1⦌)
          (Codiagonal.isBelow_const_last _ _)) ≫ E.square) ≫ unitTailFamily Z := by
  refine NatTrans.ext (funext fun r ↦ ?_)
  exact verRows_start (fun e ↦ E.path_app_eval r e) (E.square_app_tail r)

/-- **The squares of the levels at the units, over all labels.** -/
def levelsSquareFamily : chainsFamily ((levels Z).obj (op ⦋1⦌)) ⟶ unitResolvedFamily Z :=
  chainsMap (levelsTotalFamily Z ⦋1⦌) ≫
    movedFamily E.transport _ _ E.verRowsFamily_start

/-- At a label they are the squares of the levels. -/
theorem levelsSquareFamily_app : E.levelsSquareFamily.app (r : SegalGamma) = E.levelsSquareAt r :=
  rfl

/-- **The squares of the levels come from the label zero at the units.** -/
theorem levelsSquareAt_label :
    chainsInto ◁ ((levels Z).obj (op ⦋1⦌)).map (SegalGamma.unitHom (r : ℕ)) ≫ E.levelsSquareAt r =
      E.levelsSquareAt 0 ≫ unitResolvedLabel Z r :=
  E.levelsSquareFamily.naturality (SegalGamma.unitHom (r : ℕ))

end UnitExtensions

end FusionFieldTheory.CosliceTwo
