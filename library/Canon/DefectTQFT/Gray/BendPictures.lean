/-
Pictures of the balls of the duals: diagrams bent over.
-/
import Canon.DefectTQFT.Gray.Drawing
import Canon.DefectTQFT.Gray.DualDiagram

/-!
# Bent cube diagrams

The cube over a diagram `X`, stretched upwards and bent back, is a ball between an empty diagram
and the diagram of `X` next to its dual. It is drawn here by evaluating the diagram of `X`,
whose source is at middle coordinate `1` and whose target at `0`, at a tent-shaped function of the
middle and last coordinates in place of the middle coordinate. Every surface is still a graph over
the plane of these coordinates with the same orientation, and every line rises on one leg of the
bend and falls on the other.

## Main definitions

* `DefectTQFT.FoldedLabel.glyph`: how lines and bends are drawn.
* `DefectTQFT.evMark`, `DefectTQFT.coevMark`: the marks of the balls of the evaluation and the
  coevaluation of a 2-morphism.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u}

/-- The mark with the direction of a line reversed; other marks are kept. -/
def Mark.reverseLine : Mark L → Mark L
  | .line X σ => .line X (-σ)
  | m => m

@[simp]
theorem Mark.reverseLine_bulk (u : L 3) : (Mark.bulk u).reverseLine = .bulk u := rfl

@[simp]
theorem Mark.reverseLine_surface (x : L 2 × ℤˣ) : (Mark.surface x).reverseLine = .surface x := rfl

@[simp]
theorem Mark.reverseLine_crease (x : L 2) : (Mark.crease x).reverseLine = .crease x := rfl

@[simp]
theorem Mark.reverseLine_line (X : L 1) (σ : ℤˣ) :
    (Mark.line X σ).reverseLine = .line X (-σ) := rfl

/-- A diagram in the square bent over into an arch: at a point, what `draw` has at the same
first coordinate and with `|2y - 1| + h` as middle coordinate, where `h` rises from `0` to `1`
while `z` goes from `1 / 4` to `3 / 4`. The diagram is met upright for `y` from `1 / 2` on, so
that a line keeps its direction there and has the opposite one below. -/
def archMark (draw : ℝ → ℝ → Mark L) (q : Fin 3 → ℝ) : Mark L :=
  let m := draw (q 0) (|2 * q 1 - 1| + innerClamp q 2)
  if 1 / 2 ≤ q 1 then m else m.reverseLine

/-- A diagram in the square bent over into a valley: at a point, what `draw` has at the same
first coordinate and with `h - |2y - 1|` as middle coordinate, for the same `h`. The diagram is
met upright for `y` up to `1 / 2`. -/
def valleyMark (draw : ℝ → ℝ → Mark L) (q : Fin 3 → ℝ) : Mark L :=
  let m := draw (q 0) (innerClamp q 2 - |2 * q 1 - 1|)
  if q 1 ≤ 1 / 2 then m else m.reverseLine

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b}

/-- The mark of a step in a diagram with folds: a line, or the turning point of the bent surface,
which is no stratum of its own. -/
def FoldedLabel.glyph : Glyph A FoldedLabel :=
  fun _ _ _ _ => Sum.elim (Sum.elim (fun v => .line v.label (-1)) fun v => .line v.label 1)
    fun x => .crease x.letter.1

/-- The decorations of the ball of the evaluation, as a picture: the cube over `X` bent over into
an arch, with the diagram of `X` followed by that of its dagger at the bottom and the straight
surfaces of the source at the top. The defect ball with this picture is `DualPresentation.evBall`,
and the evaluation itself is the value of a theory on that ball.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41

Convention: this is the picture of the bent cube, a bordism whose value under `Z` is the evaluation `ev_X`; the bend is piecewise linear with a corner in the middle, and is straight near the bottom and the top. -/
def evMark (X : FoldedSequence f g) : (Fin 3 → ℝ) → Mark D.Label :=
  archMark (X.drawing FoldedLabel.glyph)

/-- The decorations of the ball of the coevaluation, as a picture: the cube over `X` bent into a
valley, with the straight surfaces of the target at the bottom and the diagram of the dagger of `X`
followed by that of `X` at the top. The defect ball with this picture is
`DualPresentation.coevBall`, and the coevaluation itself is the value of a theory on that ball.

See more: carqueville-meusburger-schaumann-3d-defect-tqft p.41

Convention: this is the picture of the bent cube, a bordism whose value under `Z` is the coevaluation `coev_X`; the bend is piecewise linear with a corner in the middle, and is straight near the bottom and the top. -/
def coevMark (X : FoldedSequence f g) : (Fin 3 → ℝ) → Mark D.Label :=
  valleyMark (X.drawing FoldedLabel.glyph)

end DefectTQFT

end
