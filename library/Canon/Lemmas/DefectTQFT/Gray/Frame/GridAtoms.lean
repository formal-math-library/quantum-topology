/-
Identities on grids of cells.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Atoms
import Canon.Lemmas.DefectTQFT.Gray.Frame.HCompForm

/-!
# Identities on grids of cells

Along the grid of cell coordinates the identity on a sphere is in normal form in the cell of the
sphere, and the ball of an identity in the cell of its diagram.

## Main results

* `DefectTQFT.isFrameNormal_id_grid`, `DefectTQFT.isFrameNormal_idBall_grid`.
-/

noncomputable section

open Set CategoryTheory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {η : ℝ}

/-- A picture that only sees the nearest point of the cube is flat along the grid of cells. -/
theorem isFlat_cellGrid (hη : η ≤ 1 / 4) {Γ : (Fin 3 → ℝ) → Mark D.Label}
    (hΓ : ∀ r, Γ (boxClamp 0 1 r) = Γ r) :
    IsFlat (η / 6) fun q =>
      Γ (gridPoint (cellCoord η) (fun p => cellCoord η p.1) (cellCoord η) q) := by
  have e : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  have lo : cellCoord η (2 * (η / 6)) ≤ 0 := cellCoord_nonpos hη (by linarith)
  have hi : 1 ≤ cellCoord η (1 - 2 * (η / 6)) := one_le_cellCoord hη (by linarith)
  exact isFlat_gridPoint (n := 0) (by rwa [e]) (by linarith) (strictMono_cellCoord η) lo hi
    (strictMono_cellCoord η) lo hi (fun _ => strictMono_cellCoord η) (fun _ => lo)
    (fun _ => by simpa using hi) fun _ _ _ _ => rfl

variable {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  {glyph : Glyph A G} {f g : SurfaceWord A.data a b} {X X' : StepSequence G f g}

/-- The identity on a sphere is in normal form in its cell along the grid of cells. -/
theorem isFrameNormal_id_grid (hglyph : glyph.IsLineOrTurn) (hη₀ : 0 < η) (hη : η ≤ 1 / 4)
    (hX : X.HasMargin glyph η) (hX' : X'.HasMargin glyph η) {S : DefectObj D}
    (ψ : S.complex.PictureIso cubeBoundary (sphereMark glyph X X') fun q => [cubeOutward q])
    {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hF : ∀ q, F q = gridPoint (cellCoord η) (fun p => cellCoord η p.1) (cellCoord η) q) :
    IsFrameNormal (𝟙 S) (fun x => (ψ.toHomeomorph x).1) (sphereMark glyph X X') F 0
      ![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] (sphereCell glyph X X') offCube
      fun x => (ψ.toHomeomorph x).1 := by
  have e : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  have ha := isLineCoord_cellCoord hη₀ hη
  obtain ⟨F₀, hF₀, hF₀q⟩ := exists_gridFrame one_pos one_pos ha
    (isColumnTime_cellCoord hη₀ hη) ha
  obtain rfl : F₀ = F := Homeomorph.ext fun q => (hF₀q q).trans (hF q).symm
  obtain ⟨c₀, hc₀, hc₈, h⟩ := exists_isFrameNormal_id glyph hglyph X X'
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := c₀) (by linarith)
  rw [e] at hF₀ ⊢
  have hbd : EqOn (fun q => sphereCell glyph X X' (F₀ q)) (sphereMark glyph X X') cubeBoundary := by
    refine eqOn_sphereMark_of_faces glyph X X' (fun q h => ?_) (fun q h => ?_) (fun q h => ?_)
      (fun q h => ?_) (fun q h => ?_) (fun q h => ?_) <;>
      show sphereMark glyph X X' (cubeClamp (F₀ q)) = _
    · exact sphereMark_behind glyph X X' (by simp [hF₀q, gridPoint, h, ha.zero_lt.le])
    · exact sphereMark_front glyph X X' (by simp [hF₀q, gridPoint, h, ha.lt_one.le])
    · rw [sphereMark_low glyph X X' (by simp [hF₀q, gridPoint, h, ha.zero_lt.le])]
      simp [hF₀q, gridPoint, hX.last_cellCoord hη₀.le hη]
    · rw [sphereMark_high glyph X X' (by simp [hF₀q, gridPoint, h, ha.lt_one.le])]
      simp [hF₀q, gridPoint, hX.first_cellCoord hη₀.le hη]
    · rw [sphereMark_below glyph X X' (by simp [hF₀q, gridPoint, h, ha.zero_lt.le])]
      simp [hF₀q, gridPoint, hX.drawing_cellCoord hη₀.le hη,
        hX.drawing_cellCoord_right hη₀.le hη]
    · rw [sphereMark_above glyph X X' (by simp [hF₀q, gridPoint, h, ha.lt_one.le])]
      simp [hF₀q, gridPoint, hX'.drawing_cellCoord hη₀.le hη,
        hX'.drawing_cellCoord_right hη₀.le hη]
  refine IsFramedNormal.reframe ⟨σ, h c₀ hc₀ le_rfl σ hσA hσ ψ⟩ hF₀
    (heightSwitch_diagramCell_clamp glyph X X')
    (fun r hr => ⟨fun i => (notMem_offCube.1 hr i).1.le, fun i => (notMem_offCube.1 hr i).2.le⟩)
    (fun x => ⟨fun i => ((ψ.toHomeomorph x).2.1 i).1, fun i => ((ψ.toHomeomorph x).2.1 i).2⟩)
    (fun r hr => (heightSwitch_diagramCell_outside glyph X X' hr).symm)
    (by linarith : 0 < η / 6) (by linarith)
    (isSphereDiagram_of_eqOn glyph hglyph ?_ hbd) hbd
  simp only [hF₀q]
  exact isFlat_cellGrid hη fun r => sphereCell_clamp glyph X X' r

/-- The ball of an identity is in normal form in the cell of its diagram along the grid of
cells. -/
theorem isFrameNormal_idBall_grid (hglyph : glyph.IsLineOrTurn) (hη₀ : 0 < η) (hη : η ≤ 1 / 4)
    (hX : X.HasMargin glyph η) {M : DefectObj D} {V : DefectBordism (DefectObj.empty D) M}
    {ψ : M.complex.PictureIso cubeBoundary (sphereMark glyph X X) fun q => [cubeOutward q]}
    (hV : V.IsBall (productMark glyph X) ![1, 1, 1] ψ) {F : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
    (hF : ∀ q, F q = gridPoint (cellCoord η) (fun p => cellCoord η p.1) (cellCoord η) q)
    (π : (DefectObj.empty D).complex.Space → Fin 3 → ℝ) :
    IsFrameNormal V.toHom (fun x => (ψ.toHomeomorph x).1) (sphereMark glyph X X) F 0
      ![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] (diagramCell glyph X) univ π := by
  have e : (![1, 2 * ((0 : ℕ) : ℝ) + 1, 1] : Fin 3 → ℝ) = 1 := by
    funext i; fin_cases i <;> simp
  have ha := isLineCoord_cellCoord hη₀ hη
  obtain ⟨F₀, hF₀, hF₀q⟩ := exists_gridFrame one_pos one_pos ha
    (isColumnTime_cellCoord hη₀ hη) ha
  obtain rfl : F₀ = F := Homeomorph.ext fun q => (hF₀q q).trans (hF q).symm
  obtain ⟨c₀, hc₀, hc₈, h⟩ := exists_isFrameNormal_idBall glyph hglyph X
  obtain ⟨σ, hσA, hσ⟩ := exists_stretch (c := c₀) (by linarith)
  rw [e] at hF₀ ⊢
  have heq : ∀ q, diagramCell glyph X (F₀ q) = X.drawing glyph (q 0) (q 1) := fun q => by
    simp [diagramCell, hF₀q, gridPoint, hX.drawing_cellCoord hη₀.le hη,
      hX.drawing_cellCoord_right hη₀.le hη]
  have hbd : EqOn (fun q => diagramCell glyph X (F₀ q)) (sphereMark glyph X X) cubeBoundary := by
    refine eqOn_sphereMark_of_faces glyph X X (fun q h => ?_) (fun q h => ?_) (fun q h => ?_)
      (fun q h => ?_) (fun q _ => heq q) (fun q _ => heq q) <;> refine (heq q).trans ?_
    · exact (X.drawingAt_outside glyph _ _).2 h.le
    · exact (X.drawingAt_outside glyph _ _).1 h.ge
    · exact X.drawing_of_nonpos glyph h.le _
    · exact X.drawing_of_one_le glyph h.ge _
  refine IsFramedNormal.reframe ⟨σ, h c₀ hc₀ le_rfl σ hσA hσ hV π⟩ hF₀
    (fun r => diagramCell_clamp glyph X r) (fun r hr => absurd (mem_univ r) hr) (fun x => ?_)
    (fun r _ => rfl) (by linarith : 0 < η / 6) (by linarith)
    (isSphereDiagram_of_eqOn glyph hglyph ?_ hbd) hbd
  · have := x.2.2.2.1
    simp [DefectObj.empty, StratifiedComplex.empty, StratifiedComplex.faces] at this
  · simp only [hF₀q]
    exact isFlat_cellGrid hη fun r => diagramCell_clamp glyph X r

end DefectTQFT

end
