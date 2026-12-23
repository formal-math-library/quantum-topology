import Canon.Lemmas.DefectTQFT.Gray.Frame.Master
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins

/-!
# Blocks of cells

A cell is a function of a point that only matters through the nearest point of the unit cube, like
a sphere at that nearest point or a diagram times an interval. Blocks put the cells with numbers
`l ≤ n` at `[2 l, 2 l + 1]` along one axis; when the axis is the first one and every lane has a
middle coordinate of its own, they form a slice in the sense of frames. The pictures of the three
compositions and of the crossing are such blocks.

## Main definitions and results

* `DefectTQFT.sphereCell`, `DefectTQFT.diagramCell`, `DefectTQFT.blockMark`, `DefectTQFT.laneMark`.
* `DefectTQFT.isSlice_laneMark`.
* `DefectTQFT.vcompMark_eq_block`, `DefectTQFT.hcompMark_eq_block`, `DefectTQFT.boxMark_eq_lanes`,
  `DefectTQFT.crossingMark_eq_lanes`.
-/

noncomputable section

open Function

namespace DefectTQFT

universe u

/-- Cells `P l`, `l ≤ n`, at `[2 l, 2 l + 1]` along the axis `i`, parted at `2 l - 1 / 2`. -/
def blockMark {α : Type*} (i : Fin 3) :
    ℕ → (ℕ → (Fin 3 → ℝ) → α) → (Fin 3 → ℝ) → α
  | 0, P, r => P 0 r
  | n + 1, P, r =>
    if 2 * n + 3 / 2 ≤ r i then P (n + 1) (update r i (r i - (2 * n + 2))) else blockMark i n P r

/-- Blocks along the first axis, each lane read at its own middle coordinate. -/
def laneMark {α : Type*} (n : ℕ) (P : ℕ → (Fin 3 → ℝ) → α) (u : ℝ) (v : ℕ → ℝ) (w : ℝ) : α :=
  blockMark 0 n (fun l r => P l ![r 0, v l, r 2]) ![u, 0, w]

variable {α : Type*} {P : ℕ → (Fin 3 → ℝ) → α}

/-- A single lane. -/
theorem laneMark_zero (u : ℝ) (v : ℕ → ℝ) (w : ℝ) : laneMark 0 P u v w = P 0 ![u, v 0, w] := rfl

/-- The last lane is split off. -/
theorem laneMark_succ (n : ℕ) (u : ℝ) (v : ℕ → ℝ) (w : ℝ) :
    laneMark (n + 1) P u v w =
      if 2 * n + 3 / 2 ≤ u then P (n + 1) ![u - (2 * n + 2), v (n + 1), w]
      else laneMark n P u v w := by
  simp [laneMark, blockMark, update_of_ne]

/-- Lanes of cells that ignore the middle coordinate beyond their two ends form a slice. -/
theorem isSlice_laneMark {n : ℕ}
    (hP : ∀ l ≤ n, ∀ x v v' w, x ≤ 0 ∨ 1 ≤ x → P l ![x, v, w] = P l ![x, v', w]) :
    IsSlice n (laneMark n P) := by
  induction n with
  | zero =>
    intro u w v v' h
    rw [laneMark_zero, laneMark_zero]
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · rw [h 0 le_rfl (by simpa using hu)]
    · exact hP 0 le_rfl _ _ _ _ (by simp at hu; grind)
  | succ n ih =>
    intro u w v v' h
    rw [laneMark_succ, laneMark_succ]
    split_ifs with hu
    · by_cases hu' : u ∈ Set.Icc (2 * ((n + 1 : ℕ) : ℝ)) (2 * ((n + 1 : ℕ) : ℝ) + 1)
      · rw [h (n + 1) le_rfl hu']
      · exact hP (n + 1) le_rfl _ _ _ _ (by push_cast at hu'; simp at hu'; grind)
    · exact ih (fun l hl => hP l (Nat.le_succ_of_le hl)) u w v v'
        fun l hl => h l (Nat.le_succ_of_le hl)

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G)

section Cells

variable {f g : SurfaceWord A.data a b} (X X' : StepSequence G f g)

/-- The cell of a sphere: at every point its mark at the nearest point of the cube. -/
def sphereCell (r : Fin 3 → ℝ) : Mark D.Label := sphereMark glyph X X' (cubeClamp r)

/-- The cell of a product: the diagram at the first two coordinates. -/
def diagramCell (r : Fin 3 → ℝ) : Mark D.Label := X.drawing glyph (r 0) (r 1)

/-- A cell of a sphere only sees the nearest point of the cube. -/
theorem sphereCell_clamp (r : Fin 3 → ℝ) :
    sphereCell glyph X X' (cubeClamp r) = sphereCell glyph X X' r := by
  unfold sphereCell
  rw [cubeClamp_of_mem (cubeClamp_mem r)]

/-- A cell of a product only sees the nearest point of the square. -/
theorem diagramCell_clamp (r : Fin 3 → ℝ) :
    diagramCell glyph X (cubeClamp r) = diagramCell glyph X r :=
  X.drawing_clamp glyph _ _

/-- A cell of a sphere beyond its ends does not see the middle coordinate. -/
theorem sphereCell_ends (x v v' w : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) :
    sphereCell glyph X X' ![x, v, w] = sphereCell glyph X X' ![x, v', w] := by
  rcases hx with h | h
  · exact (sphereMark_behind glyph X X' (q := ![x, v, w]) h).trans
      (sphereMark_behind glyph X X' (q := ![x, v', w]) h).symm
  · exact (sphereMark_front glyph X X' (q := ![x, v, w]) h).trans
      (sphereMark_front glyph X X' (q := ![x, v', w]) h).symm

/-- A cell of a product beyond its ends does not see the middle coordinate. -/
theorem diagramCell_ends (x v v' w : ℝ) (hx : x ≤ 0 ∨ 1 ≤ x) :
    diagramCell glyph X ![x, v, w] = diagramCell glyph X ![x, v', w] := by
  rcases hx with h | h
  · exact ((X.drawingAt_outside glyph _ x).2 h).trans ((X.drawingAt_outside glyph _ x).2 h).symm
  · exact ((X.drawingAt_outside glyph _ x).1 h).trans ((X.drawingAt_outside glyph _ x).1 h).symm

end Cells

section Marks

variable {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}

/-- A translated cell is read at the translated inner coordinates. -/
theorem cellMark_shift {p p' : SurfaceWord A.data a b} (X X' : StepSequence G p p')
    (q o : Fin 3 → ℝ) :
    cellMark glyph X X' (q - o) = sphereCell glyph X X' fun i => innerCoord (q i) - 2 * o i := by
  rw [cellMark_eq]
  unfold sphereCell
  congr 2
  funext i
  simp only [innerCoord, Pi.sub_apply]
  ring

/-- The picture of vertical composition is two blocks along the last axis. -/
theorem vcompMark_eq_block (X Y W : StepSequence G f f') (q : Fin 3 → ℝ) :
    vcompMark glyph X Y W q = blockMark 2 1
      (fun l => if l = 0 then sphereCell glyph X Y else sphereCell glyph Y W)
      fun i => innerCoord (q i) := by
  have e : cellMark glyph Y W (q - Pi.single 2 1) = sphereCell glyph Y W
      (update (fun i => innerCoord (q i)) 2 (innerCoord (q 2) - 2)) := by
    rw [cellMark_shift]
    congr 1
    funext i
    by_cases hi : i = 2 <;> simp [hi]
  simp only [vcompMark, blockMark, Nat.cast_zero, mul_zero, zero_add, one_ne_zero, if_true,
    if_false]
  rcases lt_trichotomy (q 2) 1 with h | h | h
  · rw [if_pos h.le, if_neg (by simp only [innerCoord]; linarith)]
    rfl
  · rw [if_pos h.le, if_pos (by simp only [innerCoord]; linarith), cellMark_eq]
    unfold sphereCell
    rw [sphereMark_above glyph X Y (q := fun i => innerCoord (q i))
        (by simp only [innerCoord]; linarith),
      sphereMark_below glyph Y W (q := update (fun i => innerCoord (q i)) 2 _)
        (by simp only [innerCoord, update_self]; linarith)]
    simp
  · rw [if_neg (not_le.2 h), if_pos (by simp only [innerCoord]; linarith), e]

/-- The picture of horizontal composition is two blocks along the middle axis. -/
theorem hcompMark_eq_block {h : SurfaceWord A.data a b} (X X' : StepSequence G f f')
    (Y Y' : StepSequence G f' h) (q : Fin 3 → ℝ) :
    hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') q = blockMark 1 1
      (fun l => if l = 0 then sphereCell glyph Y Y' else sphereCell glyph X X')
      fun i => innerCoord (q i) := by
  have e : cellMark glyph X X' (q - Pi.single 1 1) = sphereCell glyph X X'
      (update (fun i => innerCoord (q i)) 1 (innerCoord (q 1) - 2)) := by
    rw [cellMark_shift]
    congr 1
    funext i
    by_cases hi : i = 1 <;> simp [hi]
  simp only [hcompMark_cellPicture, blockMark, Nat.cast_zero, mul_zero, zero_add, one_ne_zero,
    if_true, if_false, e]
  have hiff : 1 ≤ q 1 ↔ 3 / 2 ≤ innerCoord (q 1) := by simp only [innerCoord]; grind
  simp only [hiff]
  rfl

/-- The picture of the Gray product is two lanes, each at its own middle coordinate. -/
theorem boxMark_eq_lanes (X X' : StepSequence G f f') (Y Y' : StepSequence G g g')
    (q : Fin 3 → ℝ) :
    boxMark glyph X X' Y Y' q = laneMark 1
      (fun l => if l = 0 then sphereCell glyph Y Y' else sphereCell glyph X X')
      (innerCoord (q 0)) (fun l => if l = 0 then innerCoord (q 1) else innerCoord (q 1 - 1))
      (innerCoord (q 2)) := by
  simp only [boxMark, laneMark_succ, laneMark_zero, Nat.cast_zero, mul_zero, zero_add,
    one_ne_zero, if_true, if_false, cellMark_shift]
  have hiff : 1 ≤ q 0 ↔ 3 / 2 ≤ innerCoord (q 0) := by simp only [innerCoord]; grind
  simp only [hiff]
  split_ifs with h₀ h₁ h₁
  · congr 1
    funext i
    fin_cases i <;> simp [innerCoord]; ring
  · unfold sphereCell
    rw [sphereMark_low glyph X X' (q := ![_, innerCoord (q 1 - 1), _])
      (show innerCoord (q 1 - 1) ≤ 0 by simp only [innerCoord]; linarith [not_le.1 h₁])]
    congr 1
    simp [innerCoord]
    ring
  · unfold sphereCell
    rw [sphereMark_high glyph Y Y' (q := ![_, innerCoord (q 1), _])
      (show 1 ≤ innerCoord (q 1) by simp only [innerCoord]; linarith)]
    rfl
  · rw [cellMark_eq]
    unfold sphereCell
    congr 2
    funext i
    fin_cases i <;> rfl

/-- The crossing is two lanes whose middle coordinates move with the level. -/
theorem crossingMark_eq_lanes (X : StepSequence G f f') (Y : StepSequence G g g')
    (q : Fin 3 → ℝ) :
    crossingMark glyph X Y q = laneMark 1
      (fun l => if l = 0 then diagramCell glyph Y else diagramCell glyph X)
      (innerCoord (q 0))
      (fun l => if l = 0 then innerCoord (q 1 - q 2) else innerCoord (q 1 - (1 - q 2)))
      (innerCoord (q 2)) := by
  simp only [crossingMark, laneMark_succ, laneMark_zero, Nat.cast_zero, mul_zero, zero_add,
    one_ne_zero, if_true, if_false]
  have hiff : 1 ≤ q 0 ↔ 3 / 2 ≤ innerCoord (q 0) := by simp only [innerCoord]; grind
  simp only [hiff]
  split_ifs
  · simp only [diagramCell, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    simp only [innerCoord]
    ring
  · rfl

end Marks

end DefectTQFT

end
