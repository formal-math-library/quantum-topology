/-
Tests of the bent diagrams: their faces, the two legs of a line, bends of surfaces.
-/
import Canon.DefectTQFT.Gray.BendPictures
import Canon.Lemmas.DefectTQFT.Gray.Realise.Presentations
import Canon.Lemmas.DefectTQFT.Gray.Bend.Zigzag
import Canon.Lemmas.DefectTQFT.Gray.Bend.ZigzagDagger
import Canon.Lemmas.DefectTQFT.Gray.SingleWall
import Canon.Lemmas.DefectTQFT.Gray.ThreeWallsLine
import Canon.Lemmas.FurtherNotions.BulkLines.Duals

/-!
# Tests of bent cube diagrams
-/

noncomputable section

namespace DefectTQFT.BendPicturesSanity

universe v u

open CategoryTheory

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}
  {f g : SurfaceWord A.data a b}

theorem innerClamp_bottom (x y : ℝ) : innerClamp ![x, y, 0] 2 = 0 := by
  simp [innerClamp, innerCoord]

theorem innerClamp_top (x y : ℝ) : innerClamp ![x, y, 1] 2 = 1 := by
  simp [innerClamp, innerCoord]
  norm_num

theorem innerClamp_nonneg (q : Fin 3 → ℝ) : 0 ≤ innerClamp q 2 :=
  le_max_left _ _

theorem converging_zero {α : Type u} (L m : ℕ) (l : List α) :
    converging 0 L m l = evenlySpaced l := by
  simp [converging, evenlySpaced]

theorem reverseLine_drawing (f : SurfaceWord A.data a b) (x : ℝ) :
    (f.drawing x).reverseLine = f.drawing x := by
  simp only [SurfaceWord.drawing, stackMark]
  split <;> rfl

/-- Before the first step a diagram is the straight source. -/
theorem drawingAt_of_nonpos : ∀ {g : SurfaceWord A.data a b} (X : FoldedSequence f g) {τ : ℝ}
    (_ : τ ≤ 0) (x : ℝ), X.drawingAt FoldedLabel.glyph τ x = f.drawing x
  | _, .nil, _, _, _ => rfl
  | _, .cons p s, τ, hτ, x => by
      rw [StepSequence.drawingAt, if_pos (hτ.trans (Nat.cast_nonneg _))]
      exact drawingAt_of_nonpos p hτ x

/-- After the last step a diagram is the straight target. -/
theorem drawingAt_of_length_le : ∀ {g : SurfaceWord A.data a b} (X : FoldedSequence f g)
    {τ : ℝ}
    (_ : (X.gens.length : ℝ) ≤ τ) (x : ℝ),
    X.drawingAt FoldedLabel.glyph τ x = g.drawing x
  | _, .nil, _, _, _ => rfl
  | g, .cons p s, τ, hτ, x => by
      simp only [StepSequence.gens, List.length_append, List.length_singleton, Nat.cast_add,
        Nat.cast_one] at hτ
      have h : ¬ τ ≤ (p.gens.length : ℝ) := by linarith
      have h₂ : ¬ (τ - p.gens.length) ≤ 1 / 2 := by linarith
      have h₃ : max 0 (1 - |4 * (τ - (p.gens.length : ℝ)) - 2|) = 0 :=
        max_eq_left (by
          have := le_abs_self (4 * (τ - (p.gens.length : ℝ)) - 2)
          linarith)
      rw [StepSequence.drawingAt, if_neg h]
      simp only [Step.drawing]
      rw [if_neg (fun e => h₂ e.1.le), if_neg h₂, h₃]
      exact congrArg (fun l => stackMark A.source A.target a l x) (converging_zero _ _ _)

/-- The two halves of the bottom of an evaluation are `X`, upright, and `X` turned round. -/
theorem ev_bottom (X : FoldedSequence f g) (x y : ℝ) :
    evMark X ![x, y, 0] = if 1 / 2 ≤ y then X.drawing FoldedLabel.glyph x (2 * y - 1)
      else (X.drawing FoldedLabel.glyph x (1 - 2 * y)).reverseLine := by
  by_cases h : 1 / 2 ≤ y
  · simp only [evMark, archMark, Matrix.cons_val_zero, Matrix.cons_val_one,
      innerClamp_bottom, if_pos h, add_zero]
    rw [abs_of_nonneg (by linarith)]
  · simp only [evMark, archMark, Matrix.cons_val_zero, Matrix.cons_val_one,
      innerClamp_bottom, if_neg h, add_zero]
    rw [abs_of_nonpos (by linarith [not_le.1 h]), neg_sub]

/-- On the top and at both ends of the middle coordinate an evaluation shows the straight source. -/
theorem ev_outside (X : FoldedSequence f g) (q : Fin 3 → ℝ)
    (h : 1 ≤ |2 * q 1 - 1| + innerClamp q 2) : evMark X q = f.drawing (q 0) := by
  have e : X.drawing FoldedLabel.glyph (q 0) (|2 * q 1 - 1| + innerClamp q 2) = f.drawing (q 0) :=
    drawingAt_of_nonpos X (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg _)) _
  simp only [evMark, archMark, e, reverseLine_drawing, ite_self]

theorem ev_top (X : FoldedSequence f g) (x y : ℝ) : evMark X ![x, y, 1] = f.drawing x :=
  ev_outside X ![x, y, 1] (by simp [innerClamp_top])

theorem ev_side (X : FoldedSequence f g) (x z : ℝ) :
    evMark X ![x, 0, z] = f.drawing x ∧ evMark X ![x, 1, z] = f.drawing x := by
  constructor <;> refine ev_outside X _ ?_ <;> norm_num <;> exact innerClamp_nonneg _

/-- The two halves of the top of a coevaluation are `X`, upright and low, and `X` turned round. -/
theorem coev_top (X : FoldedSequence f g) (x y : ℝ) :
    coevMark X ![x, y, 1] = if y ≤ 1 / 2 then X.drawing FoldedLabel.glyph x (2 * y)
      else (X.drawing FoldedLabel.glyph x (2 - 2 * y)).reverseLine := by
  by_cases h : y ≤ 1 / 2
  · simp only [coevMark, valleyMark, Matrix.cons_val_zero, Matrix.cons_val_one,
      innerClamp_top, if_pos h]
    rw [abs_of_nonpos (by linarith)]
    ring_nf
  · simp only [coevMark, valleyMark, Matrix.cons_val_zero, Matrix.cons_val_one,
      innerClamp_top, if_neg h]
    rw [abs_of_nonneg (by linarith [not_le.1 h])]
    ring_nf

/-- At the bottom and at both ends of the middle coordinate a coevaluation shows the straight
target. -/
theorem coev_outside (X : FoldedSequence f g) (q : Fin 3 → ℝ)
    (h : innerClamp q 2 ≤ |2 * q 1 - 1|) : coevMark X q = g.drawing (q 0) := by
  have e : X.drawing FoldedLabel.glyph (q 0) (innerClamp q 2 - |2 * q 1 - 1|) = g.drawing (q 0) :=
    drawingAt_of_length_le X
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)) _
  simp only [coevMark, valleyMark, e, reverseLine_drawing, ite_self]

theorem coev_bottom (X : FoldedSequence f g) (x y : ℝ) : coevMark X ![x, y, 0] = g.drawing x :=
  coev_outside X ![x, y, 0] (by simp [innerClamp_bottom])

/-- The height at which the point of a step is drawn. -/
def tipHeight (s : Step FoldedLabel f g) : ℝ :=
  slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length

theorem drawing_single_tip (s : Step FoldedLabel f g) :
    (StepSequence.single s).drawing FoldedLabel.glyph (tipHeight s) (1 / 2) =
      FoldedLabel.glyph s.gen := by
  have h : ¬ ((1 : ℝ) - 1 / 2) * 1 ≤ 0 := by norm_num
  simp only [StepSequence.drawing, StepSequence.single, StepSequence.gens, List.nil_append,
    List.length_singleton, Nat.cast_one, StepSequence.drawingAt, List.length_nil, Nat.cast_zero]
  rw [if_neg h]
  simp only [Step.drawing, tipHeight]
  rw [if_pos ⟨by norm_num, trivial⟩]

variable {X : D.Label 1} {σ : ℤˣ}

/-- A line is bent: it keeps its direction on the leg of the diagram and has the opposite one on the
other leg. -/
theorem ev_line (s : Step FoldedLabel f g) (hl : FoldedLabel.glyph s.gen = .line X σ) :
    evMark (StepSequence.single s) ![tipHeight s, 3 / 4, 0] = .line X σ ∧
      evMark (StepSequence.single s) ![tipHeight s, 1 / 4, 0] = .line X (-σ) := by
  constructor
  · rw [ev_bottom, if_pos (by norm_num), show (2 : ℝ) * (3 / 4) - 1 = 1 / 2 by norm_num,
      drawing_single_tip, hl]
  · rw [ev_bottom, if_neg (by norm_num), show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num,
      drawing_single_tip, hl]
    rfl

/-- So the two ends of a bent line are never marked alike. -/
theorem ev_line_ne (s : Step FoldedLabel f g) (hl : FoldedLabel.glyph s.gen = .line X σ) :
    evMark (StepSequence.single s) ![tipHeight s, 3 / 4, 0] ≠
      evMark (StepSequence.single s) ![tipHeight s, 1 / 4, 0] := fun e => by
  rw [(ev_line s hl).1, (ev_line s hl).2] at e
  have e' : σ = -σ := by injection e
  rcases Int.units_eq_one_or σ with h | h <;> simp [h] at e'

theorem coev_line (s : Step FoldedLabel f g) (hl : FoldedLabel.glyph s.gen = .line X σ) :
    coevMark (StepSequence.single s) ![tipHeight s, 1 / 4, 1] = .line X σ ∧
      coevMark (StepSequence.single s) ![tipHeight s, 3 / 4, 1] = .line X (-σ) := by
  constructor
  · rw [coev_top, if_pos (by norm_num), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num,
      drawing_single_tip, hl]
  · rw [coev_top, if_neg (by norm_num), show (2 : ℝ) - 2 * (3 / 4) = 1 / 2 by norm_num,
      drawing_single_tip, hl]
    rfl

/-- A line alone in a bulk is bent like any other: it is an arch in the ball of the evaluation and a
valley in that of the coevaluation, with the other orientation on one leg, and the rest is bulk. -/
theorem bent_bulk_line {a : A.data.D3} (v : LineVertex (SurfaceWord.id a) (SurfaceWord.id a))
    (q : Fin 3 → ℝ) :
    evMark (StepSequence.ofList [.inl (.inl v)]) q =
        (if q 0 = 1 / 2 ∧ |2 * q 1 - 1| + innerClamp q 2 = 1 / 2 then
          if 1 / 2 ≤ q 1 then .line v.label (-1) else .line v.label 1 else .bulk a) ∧
      coevMark (StepSequence.ofList [.inl (.inl v)]) q =
        if q 0 = 1 / 2 ∧ innerClamp q 2 - |2 * q 1 - 1| = 1 / 2 then
          if q 1 ≤ 1 / 2 then .line v.label (-1) else .line v.label 1 else .bulk a :=
  ⟨FurtherNotions.BulkLines.evMark_singleton _ q, FurtherNotions.BulkLines.coevMark_singleton _ q⟩

/-- The turning point of a bent surface is no line: it lies on the surface. -/
theorem fold_stratum (s : Step FoldedLabel f g) (x : FoldLabel s.src s.tgt)
    (hx : s.gen = .inr x) :
    (evMark (StepSequence.single s) ![tipHeight s, 3 / 4, 0]).stratum = ⟨2, x.letter.1⟩ ∧
      (evMark (StepSequence.single s) ![tipHeight s, 1 / 4, 0]).stratum = ⟨2, x.letter.1⟩ := by
  constructor
  · rw [ev_bottom, if_pos (by norm_num), show (2 : ℝ) * (3 / 4) - 1 = 1 / 2 by norm_num,
      drawing_single_tip, hx]
    rfl
  · rw [ev_bottom, if_neg (by norm_num), show (1 : ℝ) - 2 * (1 / 4) = 1 / 2 by norm_num,
      drawing_single_tip, hx]
    rfl

/-- Every step is drawn as its words demand: a line with the label and the direction for which the
surfaces of the two words are met around it, and a bend as a crease between the empty word and a
surface beside its reverse. -/
theorem isLineOrFold_glyph : (FoldedLabel.glyph (A := A)).IsLineOrFold :=
  FoldedLabel.isLineOrFold_glyph

/-- Bending keeps the orientations of surfaces and bulks. -/
theorem orientValue_reverseLine {L : Fin 4 → Type u} (m : Mark L) :
    (∀ v w, m.reverseLine.orientValue [v, w] = m.orientValue [v, w]) ∧
      (∀ u v w, m.reverseLine.orientValue [u, v, w] = m.orientValue [u, v, w]) ∧
      ∀ v, m.reverseLine.orientValue [v] = -m.orientValue [v] := by
  cases m <;> simp [Mark.reverseLine, Mark.orientValue]

/-- An upright line bent into an arch rises on the leg at high middle coordinate and falls on the
other; bent into a valley it is the other way round. -/
theorem bend_line {L : Fin 4 → Type u} (X : L 1) (σ : ℤˣ) :
    archMark (fun _ _ => Mark.line X σ) ![1 / 2, 3 / 4, 0] = .line X σ ∧
      archMark (fun _ _ => Mark.line X σ) ![1 / 2, 1 / 4, 0] = .line X (-σ) ∧
      valleyMark (fun _ _ => Mark.line X σ) ![1 / 2, 1 / 4, 1] = .line X σ ∧
      valleyMark (fun _ _ => Mark.line X σ) ![1 / 2, 3 / 4, 1] = .line X (-σ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [archMark, valleyMark, Mark.reverseLine] <;> norm_num

/-- Whatever is drawn, the middle of the bottom of an arch shows it at middle coordinate `0`, where
its target is, and the middle of the top of a valley at `1`, where its source is. -/
theorem bend_middle {L : Fin 4 → Type u} (draw : ℝ → ℝ → Mark L) (x : ℝ) :
    archMark draw ![x, 1 / 2, 0] = draw x 0 ∧ valleyMark draw ![x, 1 / 2, 1] = draw x 1 := by
  constructor <;> simp [archMark, valleyMark, innerClamp_bottom, innerClamp_top]

/-- If nothing is drawn from the source on, nothing reaches the top of the arch; if nothing is
drawn from the target on, nothing reaches the bottom of the valley. -/
theorem bend_outside {L : Fin 4 → Type u} (draw : ℝ → ℝ → Mark L) (u : L 3) :
    ((∀ x y, 1 ≤ y → draw x y = .bulk u) → ∀ x y, archMark draw ![x, y, 1] = .bulk u) ∧
      ((∀ x y, y ≤ 0 → draw x y = .bulk u) →
        ∀ x y, valleyMark draw ![x, y, 0] = .bulk u) := by
  constructor <;> intro h x y
  · simp [archMark, innerClamp_top, h _ (|2 * y - 1| + 1) (le_add_of_nonneg_left (abs_nonneg _)),
      Mark.reverseLine]
  · simp [valleyMark, innerClamp_bottom, h _ (-|2 * y - 1|) (neg_nonpos.2 (abs_nonneg _)),
      Mark.reverseLine]

/-- Labels with one element in each index. -/
abbrev oneLabel : Fin 4 → Type := fun _ => PUnit

/-- Just off the middle the upright leg of an arch is at high middle coordinate. -/
theorem arch_upright :
    archMark (L := oneLabel) (fun _ _ => .line PUnit.unit 1) ![1 / 2, 3 / 5, 0] =
      .line PUnit.unit 1 := by
  norm_num [archMark]

/-- Just off the middle the turned leg of an arch is at low middle coordinate. -/
theorem arch_turned :
    archMark (L := oneLabel) (fun _ _ => .line PUnit.unit 1) ![1 / 2, 2 / 5, 0] =
      .line PUnit.unit (-1) := by
  norm_num [archMark]

/-- Just off the middle the upright leg of a valley is at low middle coordinate. -/
theorem valley_upright :
    valleyMark (L := oneLabel) (fun _ _ => .line PUnit.unit 1) ![1 / 2, 2 / 5, 1] =
      .line PUnit.unit 1 := by
  norm_num [valleyMark]

/-- Just off the middle the turned leg of a valley is at high middle coordinate. -/
theorem valley_turned :
    valleyMark (L := oneLabel) (fun _ _ => .line PUnit.unit 1) ![1 / 2, 3 / 5, 1] =
      .line PUnit.unit (-1) := by
  norm_num [valleyMark]

/-- The height of an arch does not depend on the first coordinate. -/
theorem arch_height :
    archMark (L := oneLabel) (fun _ y => if y = 0 then .bulk PUnit.unit else .crease PUnit.unit)
      ![1, 1 / 2, 0] = .bulk PUnit.unit := by
  simp [archMark, innerClamp, innerCoord]

/-- The bottom of a valley lies beyond the target. -/
theorem valley_below :
    valleyMark (L := oneLabel)
      (fun _ y => if y ≤ 0 then .bulk PUnit.unit else .crease PUnit.unit)
      ![0, 1, 0] = .bulk PUnit.unit := by
  simp [valleyMark, innerClamp, innerCoord]

/-- In the ball of an evaluation the two ends of a bent line have opposite vertical directions, in
that of a coevaluation likewise and the other way round. -/
theorem picture_line (s : Step FoldedLabel f g) (hl : FoldedLabel.glyph s.gen = .line X σ) :
    (evMark (StepSequence.single s) ![tipHeight s, 3 / 4, 0]).orientValue [Pi.single 2 1] =
        ((σ : ℤ) : ℝ) ∧
      (evMark (StepSequence.single s) ![tipHeight s, 1 / 4, 0]).orientValue [Pi.single 2 1] =
        -((σ : ℤ) : ℝ) ∧
      (coevMark (StepSequence.single s) ![tipHeight s, 1 / 4, 1]).orientValue [Pi.single 2 1] =
        ((σ : ℤ) : ℝ) ∧
      (coevMark (StepSequence.single s) ![tipHeight s, 3 / 4, 1]).orientValue [Pi.single 2 1] =
        -((σ : ℤ) : ℝ) := by
  simp only [(ev_line s hl).1, (ev_line s hl).2, (coev_line s hl).1, (coev_line s hl).2]
  simp [Mark.orientValue]

theorem reverseLine_stackMark (l : List ((D.Label 2 × ℤˣ) × ℝ)) (x : ℝ) :
    (stackMark A.source A.target a l x).reverseLine = stackMark A.source A.target a l x := by
  simp only [stackMark]
  split <;> rfl

/-- A single step fills the whole square, also beyond its ends. -/
theorem single_drawing (s : Step FoldedLabel f g) (x y : ℝ) :
    (StepSequence.single s).drawing FoldedLabel.glyph x y =
      s.drawing FoldedLabel.glyph (1 - y) x := by
  simp only [StepSequence.drawing, StepSequence.single, StepSequence.gens, List.nil_append,
    List.length_singleton, Nat.cast_one, mul_one, StepSequence.drawingAt, List.length_nil,
    Nat.cast_zero, sub_zero]
  split
  next h =>
    have h₃ : max 0 (1 - |4 * (1 - y) - 2|) = 0 :=
      max_eq_left (by have := neg_le_abs (4 * (1 - y) - 2); linarith)
    simp only [Step.drawing]
    rw [if_neg (fun e => by linarith [e.1]), if_pos (by linarith), h₃]
    exact (congrArg (fun l => stackMark A.source A.target a l x) (converging_zero _ _ _)).symm
  next => rfl

/-- Off the middle, the diagram of the dagger of a step is that of the step read backwards with
its line reversed. -/
theorem dagger_single_drawing (s : Step FoldedLabel f g) (x y : ℝ) (hy : y ≠ 1 / 2) :
    (FoldedSequence.dagger (StepSequence.single s)).drawing FoldedLabel.glyph x y =
      ((StepSequence.single s).drawing FoldedLabel.glyph x (1 - y)).reverseLine := by
  rw [show (FoldedSequence.dagger (StepSequence.single s)) = StepSequence.single s.dagger from rfl,
    single_drawing, single_drawing, sub_sub_cancel]
  have hp : |4 * (1 - y) - 2| = |4 * y - 2| := by rw [← abs_neg]; ring_nf
  simp only [Step.drawing, hp]
  rcases lt_or_gt_of_ne hy with h | h <;>
    split_ifs <;> first
      | exact (reverseLine_stackMark _ _).symm
      | linarith

/-- At the middle the dagger shows the reversed line or the same bend. -/
theorem dagger_single_tip (s : Step FoldedLabel f g) :
    (FoldedSequence.dagger (StepSequence.single s)).drawing FoldedLabel.glyph (tipHeight s)
        (1 / 2) =
      ((StepSequence.single s).drawing FoldedLabel.glyph (tipHeight s) (1 / 2)).reverseLine := by
  rw [drawing_single_tip]
  rw [show (FoldedSequence.dagger (StepSequence.single s)) = StepSequence.single s.dagger from rfl]
  rw [show tipHeight s = tipHeight s.dagger from rfl, drawing_single_tip]
  rcases hs : s.gen with (v | v) | x <;>
    simp [Step.dagger, hs, FoldedLabel.dagger, FoldedLabel.glyph, FoldLabel.dagger,
      Mark.reverseLine]

/-- Off the tips, the turned leg on the bottom of an evaluation of a step is the diagram of its
dagger, and the other leg that of the step. -/
theorem ev_bottom_dagger (s : Step FoldedLabel f g) (x y : ℝ) :
    (1 / 2 ≤ y → evMark (StepSequence.single s) ![x, y, 0] =
        (StepSequence.single s).drawing FoldedLabel.glyph x (2 * y - 1)) ∧
      (y < 1 / 2 → y ≠ 1 / 4 → evMark (StepSequence.single s) ![x, y, 0] =
        (FoldedSequence.dagger (StepSequence.single s)).drawing FoldedLabel.glyph x (2 * y)) := by
  refine ⟨fun h => by rw [ev_bottom, if_pos h], fun h h' => ?_⟩
  rw [ev_bottom, if_neg (not_le.2 h),
    dagger_single_drawing s x (2 * y) (fun e => h' (by linarith))]

/-- Off the tips, the two legs on the top of a coevaluation of a step are the diagrams of the step
and of its dagger. -/
theorem coev_top_dagger (s : Step FoldedLabel f g) (x y : ℝ) :
    (y ≤ 1 / 2 → coevMark (StepSequence.single s) ![x, y, 1] =
        (StepSequence.single s).drawing FoldedLabel.glyph x (2 * y)) ∧
      (1 / 2 < y → y ≠ 3 / 4 → coevMark (StepSequence.single s) ![x, y, 1] =
        (FoldedSequence.dagger (StepSequence.single s)).drawing FoldedLabel.glyph x
          (2 * y - 1)) := by
  refine ⟨fun h => by rw [coev_top, if_pos h], fun h h' => ?_⟩
  rw [coev_top, if_neg (not_le.2 h),
    dagger_single_drawing s x (2 * y - 1) (fun e => h' (by linarith))]
  ring_nf

/-- The pictures of the bends are pictures of decorated balls: over every diagram there are a
defect ball with the picture of the arch, bounded by the sphere from the diagram beside its dagger
to the empty diagram, and one with the picture of the valley, bounded by the sphere from the empty
diagram to the dagger beside the diagram. -/
theorem exists_bent_balls (X : FoldedSequence f g) :
    (∃ (S : DefectObj D)
        (ψ : S.complex.PictureIso cubeBoundary
          (sphereMark FoldedLabel.glyph (X.comp (FoldedSequence.dagger X)) .nil)
          fun q => [cubeOutward q])
        (W : DefectBordism (DefectObj.empty D) S), W.IsBall (evMark X) ![1, 1, 1] ψ) ∧
      ∃ (S : DefectObj D)
        (ψ : S.complex.PictureIso cubeBoundary
          (sphereMark FoldedLabel.glyph .nil (StepSequence.comp (FoldedSequence.dagger X) X))
          fun q => [cubeOutward q])
        (W : DefectBordism (DefectObj.empty D) S), W.IsBall (coevMark X) ![1, 1, 1] ψ := by
  obtain ⟨P⟩ := nonempty_dualPresentation A
  exact ⟨⟨_, _, P.evBall X, P.evBall_isBall X⟩, ⟨_, _, P.coevBall X, P.coevBall_isBall X⟩⟩

/-- The Zorro moves: balls with the two pictures straighten to the ball of the identity when they
are stacked beside the strips of `X`, and of its dagger, so a theory sends both composites to the
vectors of the identities. -/
theorem zorro_moves {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Monoidal]
    (P : DualPresentation A) (X : FoldedSequence f g) :
    let B := P.dualGrayBordisms
    let X' := FoldedSequence.dagger X
    (∀ (e : (X.comp X').comp X = X.comp (StepSequence.comp X' X)) (e₀ : X.comp .nil = X)
        (e₁ : StepSequence.comp .nil X = X),
      TensorValue.vec Z (B.castBall e₀ e₁ (B.vcompBalls (B.hcompBalls (B.idBall X) (B.coevBall X))
        (B.castBall e rfl (B.hcompBalls (B.evBall X) (B.idBall X))))) =
          TensorValue.vec Z (B.idBall X)) ∧
      ∀ (e : StepSequence.comp X' (X.comp X') = StepSequence.comp (StepSequence.comp X' X) X')
        (e₀ : StepSequence.comp .nil X' = X') (e₁ : StepSequence.comp X' .nil = X'),
      TensorValue.vec Z (B.castBall e₀ e₁ (B.vcompBalls (B.hcompBalls (B.coevBall X) (B.idBall X'))
        (B.castBall e rfl (B.hcompBalls (B.idBall X') (B.evBall X))))) =
          TensorValue.vec Z (B.idBall X') :=
  ⟨fun e e₀ e₁ => congrArg _ (P.zigzag_eq X e e₀ e₁),
    fun e e₀ e₁ => congrArg _ (P.zigzag_dagger_eq X e e₀ e₁)⟩

/-- The balls with the two pictures are those of a duality: both Zorro moves straighten them, for
every theory. -/
theorem zorro_moves_marks {k : Type v} [Field k] (Z : DefectObj D ⥤ ModuleCat.{v} k) [Z.Monoidal]
    (P : DualPresentation A) (X : FoldedSequence f g) :
    let B := P.dualGrayBordisms
    let X' := FoldedSequence.dagger X
    (∃ W, DefectBordism.IsBall W (evMark X) ![1, 1, 1] (P.sphereChart (X.comp X') .nil) ∧
        W.toHom = B.evBall X) ∧
      (∃ W, DefectBordism.IsBall W (coevMark X) ![1, 1, 1]
        (P.sphereChart .nil (StepSequence.comp X' X)) ∧ W.toHom = B.coevBall X) ∧
      (∀ (e : (X.comp X').comp X = X.comp (StepSequence.comp X' X)) (e₀ : X.comp .nil = X)
        (e₁ : StepSequence.comp .nil X = X),
        TensorValue.vec Z (B.castBall e₀ e₁ (B.vcompBalls
          (B.hcompBalls (B.idBall X) (B.coevBall X))
          (B.castBall e rfl (B.hcompBalls (B.evBall X) (B.idBall X))))) =
            TensorValue.vec Z (B.idBall X)) ∧
      ∀ (e : StepSequence.comp X' (X.comp X') = StepSequence.comp (StepSequence.comp X' X) X')
        (e₀ : StepSequence.comp .nil X' = X') (e₁ : StepSequence.comp X' .nil = X'),
        TensorValue.vec Z (B.castBall e₀ e₁ (B.vcompBalls
          (B.hcompBalls (B.coevBall X) (B.idBall X'))
          (B.castBall e rfl (B.hcompBalls (B.idBall X') (B.evBall X))))) =
            TensorValue.vec Z (B.idBall X') :=
  ⟨⟨_, P.evBall_isBall X, rfl⟩, ⟨_, P.coevBall_isBall X, rfl⟩, zorro_moves Z P X⟩

/-- A real example: over the diagram of the line on which three walls end there is a ball of the
evaluation, and its picture has this line on both legs at the bottom, downwards on the one of the
diagram and upwards on the other, and the phase of the empty word on the top. -/
theorem three_walls_arch :
    ∃ (A : AdjacencyReading ThreeWalls.data) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (s : Step (FoldedLabel (D := A.data)) (SurfaceWord.id (D := A.data) a) g) (X : A.data.D1)
      (S : DefectObj ThreeWalls.data)
      (ψ : S.complex.PictureIso cubeBoundary
        (sphereMark FoldedLabel.glyph
          ((StepSequence.single s).comp (FoldedSequence.dagger (StepSequence.single s))) .nil)
        fun q => [cubeOutward q])
      (W : DefectBordism (DefectObj.empty ThreeWalls.data) S),
      W.IsBall (evMark (StepSequence.single s)) ![1, 1, 1] ψ ∧
        evMark (StepSequence.single s) ![tipHeight s, 3 / 4, 0] = .line X (-1) ∧
        evMark (StepSequence.single s) ![tipHeight s, 1 / 4, 0] = .line X 1 ∧
        ∀ x y, evMark (StepSequence.single s) ![x, y, 1] = .bulk a := by
  obtain ⟨A, a, g, l, hl⟩ := ThreeWalls.exists_lineLabel
  let w := SurfaceWord.id (D := A.data) a
  let v : LineVertex w g := ⟨l.label, l.fold_eq.trans (if_neg (by rw [hl]; decide))⟩
  let s : Step (FoldedLabel (D := A.data)) w g :=
    ⟨a, a, w, w, g, w, .inl (.inl v), rfl, (SurfaceWord.comp_id g).symm⟩
  obtain ⟨⟨S, ψ, W, hW⟩, -⟩ := exists_bent_balls (StepSequence.single s)
  obtain ⟨h₁, h₂⟩ := ev_line (D := ThreeWalls.data) (A := A) s (X := l.label) (σ := -1) rfl
  refine ⟨A, a, g, s, l.label, S, ψ, W, hW, h₁, h₂.trans (by rw [neg_neg]), fun x y => ?_⟩
  exact (ev_top (D := ThreeWalls.data) (A := A) (StepSequence.single s) x y).trans rfl

/-- The same line in a valley: it falls at low middle coordinate on the top and rises at high. -/
theorem three_walls_valley :
    ∃ (A : AdjacencyReading ThreeWalls.data) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (s : Step (FoldedLabel (D := A.data)) (SurfaceWord.id (D := A.data) a) g) (X : A.data.D1),
      evMark (StepSequence.single s) ![tipHeight s, 3 / 4, 0] = .line X (-1) ∧
        coevMark (StepSequence.single s) ![tipHeight s, 1 / 4, 1] = .line X (-1) ∧
        coevMark (StepSequence.single s) ![tipHeight s, 3 / 4, 1] = .line X 1 ∧
        ∀ x y, coevMark (StepSequence.single s) ![x, y, 0] =
          g.drawing (D := ThreeWalls.data) (A := A) x := by
  obtain ⟨A, a, g, l, hl⟩ := ThreeWalls.exists_lineLabel
  let w := SurfaceWord.id (D := A.data) a
  let v : LineVertex w g := ⟨l.label, l.fold_eq.trans (if_neg (by rw [hl]; decide))⟩
  let s : Step (FoldedLabel (D := A.data)) w g :=
    ⟨a, a, w, w, g, w, .inl (.inl v), rfl, (SurfaceWord.comp_id g).symm⟩
  obtain ⟨h₁, h₂⟩ := coev_line (D := ThreeWalls.data) (A := A) s (X := l.label) (σ := -1) rfl
  obtain ⟨h₀, -⟩ := ev_line (D := ThreeWalls.data) (A := A) s (X := l.label) (σ := -1) rfl
  exact ⟨A, a, g, s, l.label, h₀, h₁, h₂.trans (by rw [neg_neg]),
    coev_bottom (D := ThreeWalls.data) (A := A) (StepSequence.single s)⟩

/-- An arch and a valley over a step meet its tip at the points with these coordinates. -/
theorem bend_tip (s : Step FoldedLabel f g) {y z : ℝ} :
    (|2 * y - 1| + max 0 (min 1 (2 * z - 1 / 2)) = 1 / 2 →
      evMark (StepSequence.single s) ![tipHeight s, y, z] =
        if 1 / 2 ≤ y then FoldedLabel.glyph s.gen else (FoldedLabel.glyph s.gen).reverseLine) ∧
    (max 0 (min 1 (2 * z - 1 / 2)) - |2 * y - 1| = 1 / 2 →
      coevMark (StepSequence.single s) ![tipHeight s, y, z] =
        if y ≤ 1 / 2 then FoldedLabel.glyph s.gen else (FoldedLabel.glyph s.gen).reverseLine) := by
  constructor <;> intro h
  · have e : |2 * y - 1| + innerClamp ![tipHeight s, y, z] 2 = 1 / 2 := h
    simp only [evMark, archMark, Matrix.cons_val_zero, Matrix.cons_val_one, e, drawing_single_tip]
  · have e : innerClamp ![tipHeight s, y, z] 2 - |2 * y - 1| = 1 / 2 := h
    simp only [coevMark, valleyMark, Matrix.cons_val_zero, Matrix.cons_val_one, e,
      drawing_single_tip]

/-- The arch over the line on which three walls begin, at four of its points: on the leg of the
diagram the line falls, as it does in the diagram, and on the other leg it rises; the top of the
ball is bulk. -/
theorem three_walls_ev :
    ∃ (A : AdjacencyReading ThreeWalls.data) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (s : Step (FoldedLabel (D := A.data)) (SurfaceWord.id (D := A.data) a) g)
      (v : LineVertex s.src s.tgt), s.gen = .inl (.inl v) ∧
        evMark (StepSequence.single s) ![tipHeight s, 3 / 4, 0] = .line v.label (-1) ∧
        evMark (StepSequence.single s) ![tipHeight s, 5 / 8, 3 / 8] = .line v.label (-1) ∧
        evMark (StepSequence.single s) ![tipHeight s, 3 / 8, 3 / 8] = .line v.label 1 ∧
        evMark (StepSequence.single s) ![tipHeight s, 1 / 4, 0] = .line v.label 1 ∧
        ∀ x y, evMark (StepSequence.single s) ![x, y, 1] = .bulk a := by
  obtain ⟨A, a, g, l, hl⟩ := ThreeWalls.exists_lineLabel
  let w := SurfaceWord.id (D := A.data) a
  let v : LineVertex w g := ⟨l.label, l.fold_eq.trans (if_neg (by rw [hl]; decide))⟩
  let s : Step (FoldedLabel (D := A.data)) w g :=
    ⟨a, a, w, w, g, w, .inl (.inl v), rfl, (SurfaceWord.comp_id g).symm⟩
  have h := fun y z => (bend_tip (D := ThreeWalls.data) (A := A) s (y := y) (z := z)).1
  refine ⟨A, a, g, s, v, rfl, ?_, ?_, ?_, ?_, fun x y =>
    (ev_top (D := ThreeWalls.data) (A := A) (StepSequence.single s) x y).trans rfl⟩
  · rw [h _ _ (by norm_num), if_pos (by norm_num)]; rfl
  · rw [h _ _ (by norm_num), if_pos (by norm_num)]; rfl
  · rw [h _ _ (by norm_num [abs_of_neg]), if_neg (by norm_num)]; rfl
  · rw [h _ _ (by norm_num [abs_of_neg]), if_neg (by norm_num)]; rfl

/-- The valley under the same line: it falls on the leg of the diagram, at low middle coordinate,
and rises on the other; at the bottom there are the three walls. -/
theorem three_walls_coev :
    ∃ (A : AdjacencyReading ThreeWalls.data) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (s : Step (FoldedLabel (D := A.data)) (SurfaceWord.id (D := A.data) a) g)
      (v : LineVertex s.src s.tgt), s.gen = .inl (.inl v) ∧
        coevMark (StepSequence.single s) ![tipHeight s, 1 / 4, 1] = .line v.label (-1) ∧
        coevMark (StepSequence.single s) ![tipHeight s, 3 / 8, 5 / 8] = .line v.label (-1) ∧
        coevMark (StepSequence.single s) ![tipHeight s, 5 / 8, 5 / 8] = .line v.label 1 ∧
        coevMark (StepSequence.single s) ![tipHeight s, 3 / 4, 1] = .line v.label 1 ∧
        ∀ x y, coevMark (StepSequence.single s) ![x, y, 0] =
          g.drawing (D := ThreeWalls.data) (A := A) x := by
  obtain ⟨A, a, g, l, hl⟩ := ThreeWalls.exists_lineLabel
  let w := SurfaceWord.id (D := A.data) a
  let v : LineVertex w g := ⟨l.label, l.fold_eq.trans (if_neg (by rw [hl]; decide))⟩
  let s : Step (FoldedLabel (D := A.data)) w g :=
    ⟨a, a, w, w, g, w, .inl (.inl v), rfl, (SurfaceWord.comp_id g).symm⟩
  have h := fun y z => (bend_tip (D := ThreeWalls.data) (A := A) s (y := y) (z := z)).2
  refine ⟨A, a, g, s, v, rfl, ?_, ?_, ?_, ?_,
    coev_bottom (D := ThreeWalls.data) (A := A) (StepSequence.single s)⟩
  · rw [h _ _ (by norm_num [abs_of_neg]), if_pos (by norm_num)]; rfl
  · rw [h _ _ (by norm_num [abs_of_neg]), if_pos (by norm_num)]; rfl
  · rw [h _ _ (by norm_num), if_neg (by norm_num)]; rfl
  · rw [h _ _ (by norm_num), if_neg (by norm_num)]; rfl

/-- Where a wall turns back in a diagram, an arch and a valley over it show a crease. -/
theorem single_wall_crease :
    ∃ (A : AdjacencyReading SingleWall.wall) (a : A.data.D3) (g : SurfaceWord A.data a a)
      (s : Step (FoldedLabel (D := A.data)) (SurfaceWord.id (D := A.data) a) g)
      (x : FoldLabel s.src s.tgt), s.gen = .inr x ∧
        evMark (StepSequence.single s) ![tipHeight s, 3 / 4, 0] = .crease x.letter.1 ∧
        coevMark (StepSequence.single s) ![tipHeight s, 1 / 4, 1] = .crease x.letter.1 := by
  obtain ⟨A, -, -⟩ := SingleWall.exists_reading
  let x : A.data.D2 × ℤˣ := ((), 1)
  let w := SurfaceWord.id (D := A.data) (DefectData₃.signedEnd A.data.target A.data.source x)
  let g := (SurfaceWord.single x).reverse.comp (SurfaceWord.single x)
  let s : Step (FoldedLabel (D := A.data)) w g :=
    ⟨_, _, w, w, g, w, .inr ⟨x, .inl ⟨rfl, rfl⟩⟩, rfl, (SurfaceWord.comp_id g).symm⟩
  have h := fun y z => bend_tip (D := SingleWall.wall) (A := A) s (y := y) (z := z)
  refine ⟨A, _, g, s, _, rfl, ?_, ?_⟩
  · rw [(h _ _).1 (by norm_num), if_pos (by norm_num)]; rfl
  · rw [(h _ _).2 (by norm_num [abs_of_neg]), if_pos (by norm_num)]; rfl

end DefectTQFT.BendPicturesSanity

end
