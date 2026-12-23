/-
Tests of the two compositions of 2-morphisms.
-/
import Canon.DefectTQFT.Gray.TwoComposition
import Canon.DefectTQFT.Gray.Drawing
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Sequence
import Canon.Lemmas.FurtherTheory.ChartedSphere.TwoLines
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
Where the factors of the two compositions are drawn in the cube, their laws, and their values on the
lines on which a surface begins and ends.
-/

noncomputable section

namespace DefectTQFT.GrayTwoCompositionSanity

open FurtherTheory.ChartedSphere

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {f g h i : SurfaceWord A.data a b}

/-- With equally many lines, the diagram of `α ⊗ β` is that of `β` squeezed into the half of the
cube with the larger middle coordinate and that of `α` squeezed into the other half. -/
theorem horizontalTensor_halves (α : StepSequence LineLabel g h) (β : StepSequence LineLabel f g)
    (hn : α.gens.length = β.gens.length) (hβ : 0 < β.gens.length) (x y : ℝ) :
    (α.horizontalTensor β).drawing LineLabel.glyph x y =
      if 1 / 2 ≤ y then β.drawing LineLabel.glyph x (2 * y - 1)
      else α.drawing LineLabel.glyph x (2 * y) := by
  have hl : ((α.horizontalTensor β).gens.length : ℝ) = 2 * β.gens.length := by
    have h₀ := StepSequence.length_gens_comp β α
    show (((β.comp α).gens.length : ℕ) : ℝ) = _
    rw [h₀, hn]
    push_cast
    ring
  have hp : (0 : ℝ) < β.gens.length := by exact_mod_cast hβ
  show (β.comp α).drawingAt LineLabel.glyph ((1 - y) * ((α.horizontalTensor β).gens.length : ℝ)) x
    = _
  rw [StepSequence.drawingAt_comp, hl]
  by_cases hy : 1 / 2 ≤ y
  · rw [if_pos hy, if_pos (by nlinarith)]
    simp only [StepSequence.drawing]
    ring_nf
  · rw [if_neg hy, if_neg (by nlinarith)]
    simp only [StepSequence.drawing, hn]
    ring_nf

/-- Horizontal composition is associative, with the identities as units. -/
theorem horizontalTensor_laws (α : StepSequence LineLabel h i) (β : StepSequence LineLabel g h)
    (γ : StepSequence LineLabel f g) :
    α.horizontalTensor (β.horizontalTensor γ) = (α.horizontalTensor β).horizontalTensor γ ∧
      (StepSequence.nil (G := LineLabel) (f := g)).horizontalTensor γ = γ ∧
      γ.horizontalTensor .nil = γ :=
  ⟨StepSequence.comp_assoc γ β α, rfl, StepSequence.nil_comp γ⟩

/-- The step of a single line between two whole words. -/
def lineStep (l : LineLabel f g) : Step LineLabel f g where
  start := a
  finish := b
  left := SurfaceWord.id (D := A.data) a
  src := f
  tgt := g
  right := SurfaceWord.id (D := A.data) b
  gen := l
  src_eq := SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.id])
  tgt_eq := SurfaceWord.ext' (by simp [SurfaceWord.comp, SurfaceWord.id])

variable {v w : SurfaceWord A.data b c}

/-- In `Y □ X` the line of `X` comes first, at the larger middle coordinate, as far to the front as
the surfaces behind it allow, and that of `Y` second, behind all surfaces of `X`. -/
theorem grayProduct_points (l : LineLabel f g) (l' : LineLabel v w) :
    let P := ((StepSequence.single (lineStep l')).grayProduct
      (StepSequence.single (lineStep l))).drawing LineLabel.glyph
    P (1 - 1 / ((v.letters.length : ℝ) + 2)) (3 / 4) = .line l.label l.sign ∧
      P (1 / ((g.letters.length : ℝ) + 2)) (1 / 4) = .line l'.label l'.sign := by
  have hv : (0 : ℝ) ≤ v.letters.length := Nat.cast_nonneg _
  have hg : (0 : ℝ) ≤ g.letters.length := Nat.cast_nonneg _
  constructor
  · norm_num [StepSequence.grayProduct, StepSequence.box, StepSequence.single,
      StepSequence.whiskerRight, StepSequence.whiskerLeft, Step.whiskerRight, Step.whiskerLeft,
      StepSequence.comp, StepSequence.drawing, StepSequence.drawingAt, StepSequence.gens,
      Step.drawing, lineStep, SurfaceWord.comp, SurfaceWord.id, slot, LineLabel.glyph]
    intro h
    exact absurd (by field_simp; ring) h
  · norm_num [StepSequence.grayProduct, StepSequence.box, StepSequence.single,
      StepSequence.whiskerRight, StepSequence.whiskerLeft, Step.whiskerRight, Step.whiskerLeft,
      StepSequence.comp, StepSequence.drawing, StepSequence.drawingAt, StepSequence.gens,
      Step.drawing, lineStep, SurfaceWord.comp, SurfaceWord.id, slot, LineLabel.glyph]
    intro h
    exact absurd (by field_simp; ring) h

/-- A surface that begins on a line of one kind and ends on a line of another: in both composites of
the two lines the one on which it begins, in the factor applied first, is met first. -/
theorem exists_line_composites :
    ∃ (A : AdjacencyReading strips) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (l : LineLabel (SurfaceWord.id (D := A.data) a) g)
      (l' : LineLabel g (SurfaceWord.id (D := A.data) a)),
      ((StepSequence.single (lineStep l')).horizontalTensor
          (StepSequence.single (lineStep l))).gens.map (fun t => (t.2.2.2.label : Bool)) =
        [true, false] ∧
        ((StepSequence.single (lineStep l')).grayProduct
          (StepSequence.single (lineStep l))).gens.map (fun t => (t.2.2.2.label : Bool)) =
        [true, false] := by
  obtain ⟨A, a, g, l, l', hl, hl', -⟩ := exists_strip
  have h : ([l.label, l'.label] : List Bool) = [true, false] := by rw [hl, hl']
  exact ⟨A, a, g, l, l', h, h⟩

/-- One phase, one surface and two kinds of lines that can lie on it. -/
abbrev surfaceLines : DefectData.{0} 3 :=
  OnePhase.data fun _ : Bool => [((), 1), ((), -1)]

/-- Two lines on one surface can be composed in both orders: in `α ⊗ β` the line of `β` is met
first, then that of `α`. -/
theorem exists_lines_on_surface :
    ∃ (A : AdjacencyReading surfaceLines) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (l l' : LineLabel g g),
      (l.label : Bool) = true ∧ (l'.label : Bool) = false ∧
        ((StepSequence.single (lineStep l')).horizontalTensor
          (StepSequence.single (lineStep l))).gens.map (fun t => (t.2.2.2.label : Bool)) =
        [true, false] := by
  obtain ⟨A, hA⟩ := OnePhase.exists_reading (fun _ : Bool => [((), (1 : ℤˣ)), ((), -1)])
    fun _ => List.cons_ne_nil _ _
  exact ⟨A, (), ⟨[((), 1)], rfl, rfl⟩, ⟨true, -1, (hA true).trans (if_neg (by decide)).symm⟩,
    ⟨false, -1, (hA false).trans (if_neg (by decide)).symm⟩, rfl, rfl, rfl⟩

end DefectTQFT.GrayTwoCompositionSanity

end
