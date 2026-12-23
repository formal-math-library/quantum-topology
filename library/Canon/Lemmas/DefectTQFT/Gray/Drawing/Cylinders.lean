import Canon.Lemmas.DefectTQFT.Gray.Drawing.StepShare

/-!
# Cylinders over diagrams in the cube

A 2-morphism of the Gray category of a defect theory is a cylinder over a diagram. In the cells from
which the compositions of 3-morphisms are drawn it appears in half size. Two cylinders next to each
other along the middle coordinate become, after a rescaling of this coordinate, the cylinder over
the composite diagram.

## Main results

* `Supplements.GrayDiagrams.cellMark_self`: the cell from a diagram to itself is the cylinder.
* `Supplements.GrayDiagrams.exists_rescaled_drawing_comp`: the composite is drawn by its two parts
  side by side.
-/

noncomputable section

open DefectTQFT

namespace Supplements.GrayDiagrams

universe u

variable {D : DefectTQFT.DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g h : SurfaceWord A.data a b}

/-- Outside the small cube in its middle the cell from `X` to `X` shows the cylinder over `X` in
half size. -/
theorem cellMark_self (X : StepSequence G f g) {q : Fin 3 → ℝ}
    (hq : ∃ i, q i ≤ 1 / 4 ∨ 3 / 4 ≤ q i) :
    cellMark glyph X X q = X.drawing glyph (innerCoord (q 0)) (innerCoord (q 1)) := by
  have h₀ {x : ℝ} (hx : x ≤ 1 / 4) : innerCoord x ≤ 0 := by unfold innerCoord; linarith
  have h₁ {x : ℝ} (hx : 3 / 4 ≤ x) : 1 ≤ innerCoord x := by unfold innerCoord; linarith
  obtain ⟨i, hi⟩ := hq
  rw [cellMark_eq]
  fin_cases i <;> rcases hi with hi | hi
  · rw [sphereMark_behind glyph X X (h₀ hi)]
    exact ((X.drawingAt_outside glyph _ _).2 (h₀ hi)).symm
  · rw [sphereMark_front glyph X X (h₁ hi)]
    exact ((X.drawingAt_outside glyph _ _).1 (h₁ hi)).symm
  · rw [sphereMark_low glyph X X (h₀ hi)]
    exact (X.drawing_of_nonpos glyph (h₀ hi) _).symm
  · rw [sphereMark_high glyph X X (h₁ hi)]
    exact (X.drawing_of_one_le glyph (h₁ hi) _).symm
  · exact sphereMark_below glyph X X (h₀ hi)
  · exact sphereMark_above glyph X X (h₁ hi)

/-- The diagram of a composite is that of its two parts side by side, rescaled: an increasing
piecewise linear map `V` takes the unit interval onto `[0, 2]`, and at the height `y` the composite
shows what the part in whose half `V y` lies shows there in half size, the first part in the upper
half. -/
theorem exists_rescaled_drawing_comp (X : StepSequence G f g) (Y : StepSequence G g h) :
    ∃ V : ℝ → ℝ, IsPiecewiseAffine V ∧ StrictMono V ∧ V 0 = 0 ∧ V 1 = 2 ∧ ∀ x y,
      (X.comp Y).drawing glyph x y = if 1 ≤ V y then X.drawing glyph x (innerCoord (V y - 1))
        else Y.drawing glyph x (innerCoord (V y)) := by
  obtain ⟨V, h₁, h₂, h₃, h₄, hV, -⟩ := StepSequence.exists_drawing_shareColumns glyph X Y
  exact ⟨V, h₁, h₂, h₃ 0 le_rfl, (h₄ 1 le_rfl).trans (by norm_num), hV⟩

end Supplements.GrayDiagrams
