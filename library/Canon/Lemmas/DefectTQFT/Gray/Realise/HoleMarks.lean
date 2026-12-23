/-
The pictures of balls around their holes.
-/
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Blocks
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Margins
import Canon.DefectTQFT.Gray.Presentation

/-!
# The pictures of balls around their holes

In the coordinates of a hole, the picture of a ball with holes shows on the unit cubes of the
hole the cell of the sphere that fills it, also on the planes where two such cubes meet.

## Main results

* `DefectTQFT.cellMark_holePlace`.
* `DefectTQFT.vcompMark_holePlace`, `DefectTQFT.hcompMark_holePlace`,
  `DefectTQFT.boxMark_holePlace`.
-/

noncomputable section

open Set

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g h : SurfaceWord A.data a b}

/-- A cell read in the coordinates of its hole is the cell of its sphere. -/
theorem cellMark_holePlace (X X' : StepSequence G f g) (o p : Fin 3 → ℝ) :
    cellMark glyph X X' (holePlace o p - o) = sphereCell glyph X X' p := by
  rw [cellMark_eq]
  unfold sphereCell
  congr 2
  funext i
  simp only [Pi.sub_apply, holePlace, innerCoord]
  ring

/-- The picture of vertical composition shows on the cubes of its holes their cells. -/
theorem vcompMark_holePlace (X Y W : StepSequence G f g) {p : Fin 3 → ℝ}
    (hp : p ∈ Icc (fun _ => -1 / 2) fun _ => 3 / 2) :
    vcompMark glyph X Y W (holePlace 0 p) = sphereCell glyph X Y p ∧
      vcompMark glyph X Y W (holePlace (Pi.single 2 1) p) = sphereCell glyph Y W p := by
  have h₀ := cellMark_holePlace glyph X Y 0 p
  rw [sub_zero] at h₀
  refine ⟨?_, ?_⟩
  · rw [vcompMark, if_pos (by simp [holePlace]; linarith [hp.2 2]), h₀]
  rcases (hp.1 2).eq_or_lt with h | h
  · rw [vcompMark, if_pos (by simp [holePlace, ← h]; norm_num), cellMark_eq]
    unfold sphereCell
    rw [sphereMark_above glyph X Y (by simp [holePlace, innerCoord, ← h]; norm_num),
      sphereMark_below glyph Y W (by rw [← h]; norm_num)]
    simp [holePlace, innerCoord]
    ring_nf
  · rw [vcompMark, if_neg (by simp [holePlace]; linarith), cellMark_holePlace]

/-- The picture of horizontal composition shows on the cubes of its holes their cells. -/
theorem hcompMark_holePlace (X X' : StepSequence G f g) (Y Y' : StepSequence G g h)
    {p : Fin 3 → ℝ} (hp : p ∈ Icc (fun _ => -1 / 2) fun _ => 3 / 2) :
    hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y')
        (holePlace (Pi.single 1 1) p) = sphereCell glyph X X' p ∧
      hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') (holePlace 0 p) =
        sphereCell glyph Y Y' p := by
  refine ⟨?_, ?_⟩
  · rw [hcompMark_cellPicture, if_pos (by simp [holePlace]; linarith [hp.1 1]), cellMark_holePlace]
  rcases (hp.2 1).eq_or_lt with h | h
  · rw [hcompMark_cellPicture, if_pos (by simp [holePlace, h]; norm_num), cellMark_eq]
    unfold sphereCell
    rw [sphereMark_low glyph X X' (by simp [holePlace, innerCoord, h]; norm_num),
      sphereMark_high glyph Y Y' (by rw [h]; norm_num)]
    simp [holePlace, innerCoord]
    ring_nf
  · have h₀ := cellMark_holePlace glyph Y Y' 0 p
    rw [sub_zero] at h₀
    rw [hcompMark_cellPicture, if_neg (by simp [holePlace]; linarith), h₀]

/-- The picture of a Gray product shows on the cubes of its holes their cells. -/
theorem boxMark_holePlace {f f' : SurfaceWord A.data a b} {g g' : SurfaceWord A.data b c}
    (X X' : StepSequence G f f') (Y Y' : StepSequence G g g') {p : Fin 3 → ℝ}
    (hp : p ∈ Icc (fun _ => -1 / 2) fun _ => 3 / 2) :
    boxMark glyph X X' Y Y' (holePlace (Pi.single 0 1 + Pi.single 1 1) p) =
        sphereCell glyph X X' p ∧
      boxMark glyph X X' Y Y' (holePlace 0 p) = sphereCell glyph Y Y' p := by
  refine ⟨?_, ?_⟩
  · rw [boxMark, if_pos (by simp [holePlace]; linarith [hp.1 0]),
      if_pos (by simp [holePlace]; linarith [hp.1 1]), cellMark_holePlace]
  rcases (hp.2 0).eq_or_lt with h₀ | h₀
  · rw [boxMark, if_pos (by simp [holePlace, h₀]; norm_num)]
    unfold sphereCell
    rw [sphereMark_front glyph Y Y' (by rw [h₀]; norm_num)]
    split_ifs
    · rw [cellMark_eq,
        sphereMark_behind glyph X X' (by simp [holePlace, innerCoord, h₀]; norm_num)]
    · exact (f'.drawing_outside _).2 (by simp [holePlace, innerCoord, h₀]; norm_num)
  rw [boxMark, if_neg (by simp [holePlace]; linarith)]
  rcases (hp.2 1).eq_or_lt with h | h
  · rw [if_pos (by simp [holePlace, h]; norm_num)]
    unfold sphereCell
    rw [sphereMark_high glyph Y Y' (by rw [h]; norm_num)]
    simp [holePlace, innerCoord]
    ring_nf
  · have h' := cellMark_holePlace glyph Y Y' 0 p
    rw [sub_zero] at h'
    rw [if_neg (by simp [holePlace]; linarith), h']

end DefectTQFT

end
