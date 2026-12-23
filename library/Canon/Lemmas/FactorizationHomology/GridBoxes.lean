import Canon.FactorizationHomology.Grid
import Canon.Lemmas.FactorizationHomology.Grid
import Canon.Lemmas.InfinityCat.DeltaCut

/-!
# Some grids of boxes in the standard cube

Grids with one box, with two boxes side by side in the first direction and with none, and
morphisms between them.

## Main definitions

* `FactorizationHomology.CubeGrid.twoBoxes`, `FactorizationHomology.CubeGrid.noBoxes`: grids with
  two boxes and with none, with their morphisms to `FactorizationHomology.CubeGrid.mainBox`.
* `FactorizationHomology.oneBoxHom`: the morphism from the grid of the box `(-1/2, 1/2)^n` to
  that of the box `(-3/4, 3/4)^n`.
-/

open CategoryTheory Simplicial InfinityCat

noncomputable section

namespace FactorizationHomology

universe w

variable {n : ℕ}

namespace CubeGrid

/-- The grid in the standard cube with the one box `(-3/4, 3/4)^n`. -/
def mainBox (n : ℕ) : CubeGrid.{1} n :=
  Grid.single _ _ (-3 / 4) (3 / 4) fun _ => ⟨by norm_num, by norm_num, by norm_num⟩

/-- The shape with two intervals in the first direction and one in each other. -/
def twoShape (n : ℕ) : Fin n → SimplexCategory := fun d => if (d : ℕ) = 0 then ⦋2⦌ else ⦋1⦌

theorem twoShape_len (d : Fin n) : (twoShape n d).len ≤ 2 := by
  unfold twoShape
  split <;> simp

theorem one_le_twoShape_len (d : Fin n) : 1 ≤ (twoShape n d).len := by
  unfold twoShape
  split <;> simp

/-- A grid with two boxes, side by side in the first direction. -/
def twoBoxes (n : ℕ) : CubeGrid.{1} n :=
  ⟨⟨Over.mk (show DeltaN.of.{1} (twoShape n) ⟶ DeltaN.of (fun _ => ⦋0⦌) from
      fun d => SimplexCategory.const (twoShape n d) ⦋0⦌ 0),
      (fun _ l => -3 / 4 + 3 / 4 * (l : ℕ), fun _ l => -1 / 4 + 3 / 4 * (l : ℕ))⟩, fun d l => by
    have h1 : ((l : ℕ) : ℝ) ≤ 1 := by
      have := l.2.trans_le (twoShape_len d)
      exact_mod_cast (show (l : ℕ) ≤ 1 by omega)
    have h0 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith,
    fun d l l' hl => by
      have h : ((l : ℕ) : ℝ) + 1 ≤ (l' : ℕ) := by
        exact_mod_cast (show (l : ℕ) + 1 ≤ (l' : ℕ) from hl)
      simp only
      linarith⟩

/-- The grid with no boxes. -/
def noBoxes (n : ℕ) : CubeGrid.{1} n :=
  ⟨⟨Over.mk (show DeltaN.of.{1} (fun _ : Fin n => ⦋0⦌) ⟶ DeltaN.of (fun _ => ⦋0⦌) from
      fun _ => SimplexCategory.const ⦋0⦌ ⦋0⦌ 0), (fun _ l => (l : ℕ), fun _ l => (l : ℕ))⟩,
    fun _ l => l.elim0, fun _ l => l.elim0⟩

/-- The active map from one interval to the shape of two boxes. -/
def twoMap (d : Fin n) : (⦋1⦌ : SimplexCategory) ⟶ twoShape n d :=
  SimplexCategory.Hom.mk ⟨fun i => if i = 0 then 0 else Fin.last _, fun i i' h => by
    fin_cases i <;> fin_cases i' <;> simp_all⟩

/-- The morphism of grids from the two boxes to the box that contains them. -/
def twoBoxesHom (n : ℕ) : twoBoxes n ⟶ mainBox n :=
  (⟨Over.homMk (show DeltaN.of.{1} (fun _ => ⦋1⦌) ⟶ DeltaN.of (twoShape n) from twoMap)
      (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))),
    fun d l l' _ => by
      have h1 : ((l : ℕ) : ℝ) ≤ 1 := by
        have := l.2.trans_le (twoShape_len d)
        exact_mod_cast (show (l : ℕ) ≤ 1 by omega)
      have h0 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
      change (-3 / 4 : ℝ) ≤ -3 / 4 + 3 / 4 * (l : ℕ) ∧
        -1 / 4 + 3 / 4 * ((l : ℕ) : ℝ) ≤ 3 / 4
      exact ⟨by linarith, by linarith⟩⟩ : Grid.Hom (twoBoxes n) (mainBox n))

/-- The morphism of grids from no boxes to one box. -/
def noBoxesHom (n : ℕ) : noBoxes n ⟶ mainBox n :=
  (⟨Over.homMk (show DeltaN.of.{1} (fun _ => ⦋1⦌) ⟶ DeltaN.of (fun _ : Fin n => ⦋0⦌) from
      fun _ => SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
      (funext fun _ => SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))),
    fun _ l => l.elim0⟩ : Grid.Hom (noBoxes n) (mainBox n))

/-- The grid of two boxes has two cells. -/
theorem numCells_twoBoxes (hn : 0 < n) : DeltaN.numCells (twoBoxes n).shape = 2 := by
  change ∏ k : Fin n, (twoShape n k).len = 2
  rw [Finset.prod_eq_single ⟨0, hn⟩]
  · simp [twoShape]
  · intro b _ hb
    have : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [twoShape, this]
  · simp

/-- The grid with no boxes has no cells. -/
theorem numCells_noBoxes (hn : 0 < n) : DeltaN.numCells (noBoxes n).shape = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ ⟨0, hn⟩) rfl

/-- The one box has one cell. -/
theorem numCells_mainBox (n : ℕ) : DeltaN.numCells (mainBox n).shape = 1 :=
  Grid.numCells_single _ _ _ _ _

/-- The cell of the one box. -/
def mainCell (n : ℕ) : Fin (DeltaN.numCells (mainBox n).shape) :=
  Fin.cast (numCells_mainBox n).symm 0

/-- Both boxes lie in the one box. -/
theorem cells_map_twoBoxesHom (i : Fin (DeltaN.numCells (twoBoxes n).shape)) :
    Grid.cells.map (twoBoxesHom n) i = some (mainCell n) := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (twoBoxes n).shape).surjective i
  have h : Subsingleton (Fin (DeltaN.numCells (mainBox n).shape)) :=
    (finCongr (numCells_mainBox n)).injective.subsingleton
  rw [show mainCell n = DeltaN.cellEquiv (mainBox n).shape fun _ => (0 : Fin 1) from
    Subsingleton.elim _ _]
  refine (DeltaN.cut_map_eq_some_iff _ _ _).2 fun k => ?_
  change (twoMap k).toOrderHom (0 : Fin 1).castSucc ≤ _ ∧ _ ≤ (twoMap k).toOrderHom (0 : Fin 1).succ
  exact ⟨Fin.zero_le _, Fin.le_last _⟩

end CubeGrid

/-- A grid in the standard cube with one box, the cube `(-1/2, 1/2)^n`. -/
def oneBox (n : ℕ) : CubeGrid.{w} n :=
  Grid.single _ _ (-1 / 2) (1 / 2) fun _ => ⟨by norm_num, by norm_num, by norm_num⟩

/-- A grid in the standard cube with one box, the cube `(-3/4, 3/4)^n`. -/
def bigBox (n : ℕ) : CubeGrid.{w} n :=
  Grid.single _ _ (-3 / 4) (3 / 4) fun _ => ⟨by norm_num, by norm_num, by norm_num⟩

/-- The morphism of grids from the box `(-1/2, 1/2)^n` to the box `(-3/4, 3/4)^n`, which
contains it. -/
def oneBoxHom (n : ℕ) : oneBox.{w} n ⟶ bigBox n :=
  (⟨𝟙 _, fun _ _ _ _ => ⟨by
      change (-3 / 4 : ℝ) ≤ -1 / 2
      norm_num, by
      change (1 / 2 : ℝ) ≤ 3 / 4
      norm_num⟩⟩ : Grid.Hom (oneBox.{w} n) (bigBox n))

/-- The cell of the smaller box is covered by the cell of the larger box. -/
theorem cells_map_oneBoxHom (i : Fin (DeltaN.numCells (oneBox.{w} n).shape)) :
    Grid.cells.map (oneBoxHom.{w} n) i = some i := by
  change (DeltaN.cutCell (𝟙 _) ((DeltaN.cellEquiv _).symm i)).map (DeltaN.cellEquiv _) = some i
  rw [DeltaN.cutCell_id, Option.map_some, Equiv.apply_symm_apply]

end FactorizationHomology
