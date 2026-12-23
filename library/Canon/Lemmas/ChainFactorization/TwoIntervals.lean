import Canon.Lemmas.FactorizationHomology.GridBoxes
import Canon.Lemmas.ChainFactorization.GridOrder

/-!
# Two intervals and the left one of them

The grid of the left one of the two intervals of `CubeGrid.twoBoxes 1`, with the morphism to it
from the two: the left interval is kept and the right one is discarded.

## Main definitions and results

* `ChainFactorization.leftBox`, `ChainFactorization.leftBoxHom`.
* `ChainFactorization.cells_map_leftBoxHom`: the left interval is the one numbered `0`.
-/

open CategoryTheory Simplicial InfinityCat FactorizationHomology

noncomputable section

namespace ChainFactorization

/-- The grid with the one interval `(-3/4, -1/4)`. -/
def leftBox : CubeGrid.{1} 1 :=
  Grid.single _ _ (-3 / 4) (-1 / 4) fun _ => ⟨by norm_num, by norm_num, by norm_num⟩

/-- The map of the shapes under `leftBoxHom`: one elementary interval as the first of two. -/
def leftMap (k : Fin 1) : (⦋1⦌ : SimplexCategory) ⟶ CubeGrid.twoShape 1 k :=
  SimplexCategory.Hom.mk ⟨fun i => ⟨i, by
    have h : (CubeGrid.twoShape 1 k).len = 2 := by
      rw [Subsingleton.elim k 0]
      rfl
    have hi : (i : ℕ) < 2 := i.isLt
    omega⟩, fun _ _ h => h⟩

/-- The morphism from the two intervals to the left one. -/
def leftBoxHom : CubeGrid.twoBoxes 1 ⟶ leftBox :=
  (⟨Over.homMk (show DeltaN.of.{1} (fun _ => ⦋1⦌) ⟶ DeltaN.of (CubeGrid.twoShape 1) from leftMap)
      (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))),
    fun d l l' h => by
      have hl : (l : ℕ) = 0 := by
        obtain ⟨-, h1⟩ := (HigherCat.cutIndex_eq_succ_iff _ _ _).1 h
        change (l : ℕ) + 1 ≤ (l' : ℕ) + 1 at h1
        have h3 : (l' : ℕ) < 1 := l'.isLt
        omega
      change (-3 / 4 : ℝ) ≤ -3 / 4 + 3 / 4 * (l : ℕ) ∧
        -1 / 4 + 3 / 4 * ((l : ℕ) : ℝ) ≤ -1 / 4
      rw [hl]
      norm_num⟩ : Grid.Hom (CubeGrid.twoBoxes 1) leftBox)

/-- The interval numbered `0` is kept and the one numbered `1` is discarded. -/
theorem cells_map_leftBoxHom (i : Fin (DeltaN.numCells (CubeGrid.twoBoxes 1).shape))
    (a : Fin (DeltaN.numCells leftBox.shape)) :
    Grid.cells.map leftBoxHom i = some a ↔ (i : ℕ) = 0 := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (CubeGrid.twoBoxes 1).shape).surjective i
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv leftBox.shape).surjective a
  refine (DeltaN.cut_map_eq_some_iff _ _ _).trans ?_
  rw [cellEquiv_val, Fin.forall_fin_one]
  have h' : ((c' 0 : Fin _) : ℕ) = 0 := Nat.lt_one_iff.1 (c' 0).isLt
  change ((c' 0 : Fin _) : ℕ) ≤ ((c 0 : Fin _) : ℕ) ∧
    ((c 0 : Fin _) : ℕ) + 1 ≤ ((c' 0 : Fin _) : ℕ) + 1 ↔ _
  omega

end ChainFactorization
