/-
Squares and triangles read in shifted cells.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.HeadedLift
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ConfigurationPoint

/-!
# Squares and triangles in shifted cells

A family of shifted cells `W : X ⟶ onLevels shiftLevels ⋙ M`, natural in the index, gives at the
indices `(0, b)` chains of `b` squares of `M` and at `(1, 0)` triangles. The rows of a chain are
the values at its vertices, the first column is the head, and the sides of a triangle are the
values at its two vertices and the cell without the head.

## Main definitions

* `FusionFieldTheory.CircleValue.shiftedValue`: the cells of `M` of shifted cells.
* `FusionFieldTheory.CircleValue.squareIndex`: the join over an interval.

## Main results

* `FusionFieldTheory.CircleValue.shiftedValue_naturality`.
* `FusionFieldTheory.CircleValue.shiftedValue_head`: the first column is the head.
* `FusionFieldTheory.CircleValue.shiftedValue_row`, `shiftedValue_side`: rows and sides.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat (SegalGamma cellIndexFunctor shiftUp)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels shiftHead shiftTail joinIndex
  joinMap joinRight lineIndex lineMap)

noncomputable section

namespace FusionFieldTheory.CircleValue

variable (r : ℕ) {a b a' b' : ℕ}

/-- The index of a cell under a pair of simplicial operators. -/
abbrev cellMap (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    Local.Index.mk r (cellIndex a b) ⟶ Local.Index.mk r (cellIndex a' b') :=
  Local.vertexIndex r ((cellIndexFunctor 1 2).map
    ((θ, θ') : ((⦋a'⦌, ⦋b'⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋a⦌, ⦋b⦌)))

/-- The index of a shifted cell, as that of a cell. -/
def shiftedCell (a b : ℕ) :
    (onLevels shiftLevels).obj (Local.Index.mk r (cellIndex a b)) ⟶
      Local.Index.mk r (cellIndex (a + 1) b) :=
  Local.vertexIndex r fun i ↦ match i with
    | 0 => (𝟙 ⦋a + 1⦌ : _)
    | 1 => (𝟙 ⦋b⦌ : _)

/-- The index of a first column, as that of a cell. -/
def headCell (a b : ℕ) :
    (onLevels colLevels).obj (Local.Index.mk r (cellIndex a b)) ⟶
      Local.Index.mk r (cellIndex 0 b) :=
  Local.vertexIndex r fun i ↦ match i with
    | 0 => (𝟙 ⦋0⦌ : _)
    | 1 => (𝟙 ⦋b⦌ : _)

/-- Shifted operators commute with the indices of shifted cells. -/
theorem map_shiftedCell (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    (onLevels shiftLevels).map (cellMap r θ θ') ≫ shiftedCell r a' b' =
      shiftedCell r a b ≫ cellMap r (shiftUp.map θ) θ' := by
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · exact (Category.id_comp (shiftUp.map θ)).trans (Category.comp_id (shiftUp.map θ)).symm
  · exact (Category.id_comp θ').trans (Category.comp_id θ').symm

variable {r} {X : Local.Index 2 ⥤ SSet.{0}} {M : Local.Diagram 2}
  (W : X ⟶ onLevels shiftLevels ⋙ M)

/-- The cells of `M` of shifted cells. -/
def shiftedValue (r a b : ℕ) :
    X.obj (Local.Index.mk r (cellIndex a b)) ⟶ M.obj (Local.Index.mk r (cellIndex (a + 1) b)) :=
  W.app _ ≫ M.map (shiftedCell r a b)

/-- The image of a cell of shifted cells is a cell of them. -/
theorem shiftedValue_map {d : Local.Index 2}
    (v : Local.Index.mk r (cellIndex (a + 1) b) ⟶ d) :
    shiftedValue W r a b ≫ M.map v = W.app _ ≫ M.map (shiftedCell r a b ≫ v) :=
  (Category.assoc _ _ _).trans (congrArg (W.app _ ≫ ·) (M.map_comp _ _).symm)

/-- A cell of shifted cells at an image index. -/
theorem map_comp_shiftedValue {d : Local.Index 2}
    (u : d ⟶ Local.Index.mk r (cellIndex a b)) :
    X.map u ≫ shiftedValue W r a b =
      W.app d ≫ M.map ((onLevels shiftLevels).map u ≫ shiftedCell r a b) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ M.map _) (W.naturality u)).trans
    ((Category.assoc _ _ _).trans (congrArg (W.app _ ≫ ·) (M.map_comp _ _).symm)))

/-- The cells of shifted cells are natural in both directions. -/
theorem shiftedValue_naturality (θ : ⦋a'⦌ ⟶ ⦋a⦌) (θ' : ⦋b'⦌ ⟶ ⦋b⦌) :
    shiftedValue W r a b ≫ M.map (cellMap r (shiftUp.map θ) θ') =
      X.map (cellMap r θ θ') ≫ shiftedValue W r a' b' :=
  (shiftedValue_map W _).trans ((congrArg (fun v ↦ W.app _ ≫ M.map v)
    (map_shiftedCell r θ θ')).symm.trans (map_comp_shiftedValue W _).symm)

/-- The cells of shifted cells are natural in the labels. -/
theorem shiftedValue_label {r r' : ℕ} (g : @Quiver.Hom SegalGamma _ r r') (a b : ℕ) :
    shiftedValue W r a b ≫ M.map
        ((g, 𝟙 _) : Local.Index.mk r (cellIndex (a + 1) b) ⟶
          Local.Index.mk r' (cellIndex (a + 1) b)) =
      X.map ((g, 𝟙 _) : Local.Index.mk r (cellIndex a b) ⟶ Local.Index.mk r' (cellIndex a b)) ≫
        shiftedValue W r' a b := by
  refine (shiftedValue_map W _).trans (Eq.trans ?_ (map_comp_shiftedValue W _).symm)
  refine congrArg (fun v ↦ W.app _ ≫ M.map v) (Prod.ext
    ((Category.id_comp g).trans (Category.comp_id g).symm)
    (Quiver.Hom.unop_inj (funext fun i ↦ ?_)))
  fin_cases i
  · exact congrArg (𝟙 ⦋a + 1⦌ ≫ ·) (shiftUp.map_id ⦋a⦌).symm
  · rfl

/-- **The first column is the head.** -/
theorem shiftedValue_head (z : (Functor.const _).obj (𝟙_ SSet.{0}) ⟶ onLevels colLevels ⋙ M)
    (hW : ∀ d, W.app d ≫ M.map ((NatTrans.prod (𝟙 (𝟭 SegalGamma))
      (NatTrans.op shiftHead)).app d) = toUnit _ ≫ z.app d) (a b : ℕ) :
    shiftedValue W r a b ≫ M.map (cellMap r (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0) (𝟙 ⦋b⦌)) =
      toUnit _ ≫ z.app (Local.Index.mk r (cellIndex a b)) ≫ M.map (headCell r a b) := by
  refine (shiftedValue_map W _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine Eq.trans ?_ (congrArg (· ≫ M.map _) (hW _))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg (W.app _ ≫ ·) (Eq.trans (congrArg M.map ?_) (M.map_comp _ _))
  refine Prod.ext rfl (Quiver.Hom.unop_inj (funext fun i ↦ ?_))
  fin_cases i
  · exact (Category.comp_id (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)).trans
      (Category.id_comp (SimplexCategory.const ⦋0⦌ ⦋a + 1⦌ 0)).symm
  · rfl

/-- The cell without the head. -/
theorem shiftedValue_tail (a b : ℕ) :
    shiftedValue W r a b ≫ M.map (cellMap r (SimplexCategory.δ (0 : Fin (a + 2))) (𝟙 ⦋b⦌)) =
      W.app _ ≫ M.map ((NatTrans.prod (𝟙 (𝟭 SegalGamma)) (NatTrans.op shiftTail)).app
        (Local.Index.mk r (cellIndex a b))) := by
  refine (shiftedValue_map W _).trans (congrArg (fun v ↦ W.app _ ≫ M.map v)
    (Prod.ext (Category.id_comp _) (Quiver.Hom.unop_inj (funext fun i ↦ ?_))))
  fin_cases i
  · exact Category.comp_id (SimplexCategory.δ (0 : Fin (a + 2)))
  · rfl

/-- A row of a chain is the value at its vertex. -/
theorem shiftedValue_row (j : Fin (b + 1)) :
    shiftedValue W r 0 b ≫
        ((labelCells M r _⦋1⦌).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ j).op) =
      X.map (cellMap r (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ j)) ≫ shiftedValue W r 0 0 := by
  refine Eq.trans ?_ (shiftedValue_naturality W (𝟙 ⦋0⦌) (SimplexCategory.const ⦋0⦌ ⦋b⦌ j))
  exact congrArg (fun v ↦ shiftedValue W r 0 b ≫ M.map (cellMap r v _))
    (shiftUp.map_id ⦋0⦌).symm

/-- A side of a triangle through the head is the value at its vertex. -/
theorem shiftedValue_side (i : Fin 2) :
    shiftedValue W r 1 0 ≫
        (((labelCells M r).map (SimplexCategory.δ (![2, 1] i : Fin 3)).op).app (op ⦋0⦌)) =
      X.map (cellMap r (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌)) ≫ shiftedValue W r 0 0 := by
  refine Eq.trans ?_ (shiftedValue_naturality W (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 ⦋0⦌))
  refine congrArg (fun v ↦ shiftedValue W r 1 0 ≫ M.map (cellMap r v _)) ?_
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun p ↦ ?_))
  fin_cases i <;> fin_cases p <;> rfl

/-! ### Curves on an interval -/

/-- The join over the two ends of an interval with the second one. -/
def squareIndex (r : ℕ) : lineIndex r ⦋1⦌ ⟶ joinIndex.obj (Local.Index.mk r (cellIndex 0 1)) :=
  lineMap r (SimplexCategory.σ (1 : Fin 2) : ⦋2⦌ ⟶ ⦋1⦌)

end FusionFieldTheory.CircleValue
