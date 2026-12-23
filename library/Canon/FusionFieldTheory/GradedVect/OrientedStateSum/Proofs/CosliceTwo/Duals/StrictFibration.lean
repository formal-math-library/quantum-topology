import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Duals.Lines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.LevelsTarget

/-!
# The strict line of the levels over the strict line of the base

The strict lines of the levels of the two-level lax coslice and of the bases over the strict grids
are Segal in the chain length and in the height of the grid.

## Main results

* `FusionFieldTheory.CosliceTwo.isSegalSpace_levelsLine_row`,
  `isSegalSpace_levelsLine_column`: the strict line of the levels.
* `FusionFieldTheory.CosliceTwo.isSegalSpace_baseLine_row`,
  `isSegalSpace_baseLine_column`: the strict line of the base.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (Index)
open FusionFieldTheory.Codiagonal (colLevels lineFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A line of a family at one height is its cells at one index. -/
def cellsLineRowIso (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)) (r : ℕ)
    (i : Fin 2) (m : SimplexCategoryᵒᵖ) :
    cells T (Index.mk r ((sliceFunctor i (zeroIndex 2)).obj m.unop)) ≅
      lineCells T (r : SegalGamma) i ⋙ (evaluation _ _).obj m :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
    (Category.comp_id _).trans (Category.id_comp _).symm

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  (hZ' : Canon.IsInjectivelyFibrant Z)

include hZ hZ'

/-- The strict line of the levels is Segal in the chain length. -/
theorem isSegalSpace_levelsLine_row (r : ℕ) (m : SimplexCategoryᵒᵖ) :
    IsSegalSpace (lineCells (levels Z) (r : SegalGamma) 1 ⋙ (evaluation _ _).obj m) :=
  IsSegalSpace.of_iso (cellsLineRowIso (levels Z) r 1 m) (isSegalSpace_cells_levels hZ hZ' _)

/-- The strict line of the levels is Segal in the height of the grid. -/
theorem isSegalSpace_levelsLine_column (r : ℕ) (n : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((lineCells (levels Z) (r : SegalGamma) 1).obj n) :=
  (isCompleteSegalSpace_slice_levels hZ hZ' n r 1 (zeroIndex 2)).1

/-- The strict line of the base is Segal in the chain length. -/
theorem isSegalSpace_baseLine_row (r : ℕ) (m : SimplexCategoryᵒᵖ) :
    IsSegalSpace (lineCells (baseLevels Z) (r : SegalGamma) 1 ⋙ (evaluation _ _).obj m) := by
  have hB := isSymmetricMonoidal_rowCells
    (isTarget_gridPower hZ hZ'
      (colLevels.op.obj (op ((sliceFunctor (1 : Fin 2) (zeroIndex 2)).obj m.unop))))
  exact IsSegalSpace.of_iso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun _ ↦
      (Category.comp_id _).trans (Eq.trans (by simp) (Category.id_comp _).symm))
    (Codiagonal.isSegalSpace_total (r := r) (Codiagonal.isTarget_constantColumns hB)
      (Codiagonal.isCartesian_constantColumns hB))

/-- The strict line of the base is Segal in the height of the grid. -/
theorem isSegalSpace_baseLine_column (r : ℕ) (n : SimplexCategoryᵒᵖ) :
    IsSegalSpace ((lineCells (baseLevels Z) (r : SegalGamma) 1).obj n) := by
  obtain ⟨a, rfl⟩ : ∃ b : ℕ, n = op ⦋b⦌ := ⟨n.unop.len, rfl⟩
  exact (isCompleteSegalSpace_strictBase hZ hZ' 1 (zeroIndex 2) r a).1

end FusionFieldTheory.CosliceTwo
