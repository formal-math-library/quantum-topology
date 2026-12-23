import Canon.Lemmas.DefectTQFT.Gray.CubeExtension
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Sequence

/-!
# Margins of drawings

Above and below the unit interval a drawing shows the outer bulks, so a drawing is carried by the
clamp to the unit square and a cell shows beyond each face of its sphere the diagram or word
of that face.

## Main results

* `DefectTQFT.StepSequence.drawing_clamp`.
* `DefectTQFT.sphereMark_below`, `DefectTQFT.sphereMark_above`, `DefectTQFT.sphereMark_high`,
  `DefectTQFT.sphereMark_low`, `DefectTQFT.sphereMark_front`, `DefectTQFT.sphereMark_behind`.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}

section Stack

variable {L : Fin 4 → Type u} {s t : L 2 → L 3}

/-- Above all surfaces lies the first bulk. -/
theorem stackMark_of_above (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ)) {x : ℝ}
    (h : ∀ p ∈ l, p.2 < x) : stackMark s t a l x = .bulk a := by
  have h₁ := stackMark_append_left (s := s) (t := t) a [] l h
  simpa [stackMark, bulkAfter] using h₁

/-- Below all surfaces lies the last bulk. -/
theorem stackMark_of_below (a : L 3) (l : List ((L 2 × ℤˣ) × ℝ)) {x : ℝ}
    (h : ∀ p ∈ l, x < p.2) :
    stackMark s t a l x = .bulk (bulkAfter s t a (l.map Prod.fst) l.length) := by
  have h₁ := stackMark_append_right (s := s) (t := t) a l [] h
  simpa [stackMark, bulkAfter] using h₁

end Stack

/-- Positions inside the unit interval are seen as bulk from above and from below. -/
theorem stackMark_placed_outside {f : SurfaceWord A.data a b} {h : ℕ → ℝ}
    (hh : ∀ i < f.letters.length, h i ∈ Set.Ioo (0 : ℝ) 1) (x : ℝ) :
    (1 ≤ x → stackMark A.source A.target a (placed f.letters h) x = .bulk a) ∧
      (x ≤ 0 → stackMark A.source A.target a (placed f.letters h) x = .bulk b) := by
  refine ⟨fun hx => stackMark_of_above a _ fun p hp => ?_, fun hx => ?_⟩
  · obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
    exact e ▸ (hh i hi).2.trans_le hx
  · erw [stackMark_of_below a _ fun p hp => ?_, map_fst_placed, length_placed,
      IsChainFrom.bulkAfter_length f.isChain]
    obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
    exact e ▸ hx.trans_lt (hh i hi).1

/-- A word shows the outer bulks outside the unit interval. -/
theorem SurfaceWord.drawing_outside (f : SurfaceWord A.data a b) (x : ℝ) :
    (1 ≤ x → f.drawing x = .bulk a) ∧ (x ≤ 0 → f.drawing x = .bulk b) :=
  stackMark_placed_outside (fun _ hi => spot_natCast_mem hi) x

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

/-- A step shows the outer bulks outside the unit interval. -/
theorem Step.drawing_outside (s : Step G f g) (t x : ℝ) :
    (1 ≤ x → s.drawing glyph t x = .bulk a) ∧ (x ≤ 0 → s.drawing glyph t x = .bulk b) := by
  obtain ⟨hf, hg⟩ := s.length_letters
  have hm := meetShare_mem t
  have hp : spot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length ∈
      Set.Ioo (0 : ℝ) 1 := spot_natCast_mem (by lia)
  have h₁ := stackMark_placed_outside (f := f)
    (h := convergeSpot (meetShare t) s.left.letters.length s.src.letters.length f.letters.length)
    (fun i hi => convergeSpot_mem hm (hf ▸ by lia) hi) x
  have h₂ := stackMark_placed_outside (f := g)
    (h := convergeSpot (meetShare t) s.left.letters.length s.tgt.letters.length g.letters.length)
    (fun i hi => convergeSpot_mem hm (hg ▸ by lia) hi) x
  erw [← converging_eq] at h₁ h₂
  refine ⟨fun hx => ?_, fun hx => ?_⟩ <;> simp only [Step.drawing, slot_eq_spot]
  · by_cases h : t = 1 / 2 ∧
      x = spot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length
    · exact absurd h.2 (hp.2.trans_le hx).ne'
    · simp only [h, if_false]
      by_cases h' : t ≤ 1 / 2 <;> simp only [h', if_true, if_false]
      exacts [h₁.1 hx, h₂.1 hx]
  · by_cases h : t = 1 / 2 ∧
      x = spot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length
    · exact absurd h.2 (hx.trans_lt hp.1).ne
    · simp only [h, if_false]
      by_cases h' : t ≤ 1 / 2 <;> simp only [h', if_true, if_false]
      exacts [h₁.2 hx, h₂.2 hx]

namespace StepSequence

/-- A sequence shows the outer bulks outside the unit interval. -/
theorem drawingAt_outside : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g) (τ x : ℝ),
    (1 ≤ x → X.drawingAt glyph τ x = .bulk a) ∧ (x ≤ 0 → X.drawingAt glyph τ x = .bulk b)
  | _, .nil, _, x => f.drawing_outside x
  | _, .cons p s, τ, x => by
    simp only [drawingAt]
    split_ifs
    exacts [drawingAt_outside p τ x, s.drawing_outside glyph _ x]

variable (X : StepSequence G f g)

/-- The side `1` of the middle coordinate carries the first word. -/
theorem drawing_of_one_le {y : ℝ} (hy : 1 ≤ y) (x : ℝ) : X.drawing glyph x y = f.drawing x :=
  X.drawingAt_of_le_quarter glyph
    (by nlinarith [X.gens.length.cast_nonneg (α := ℝ)]) x

/-- The side `0` of the middle coordinate carries the last word. -/
theorem drawing_of_nonpos {y : ℝ} (hy : y ≤ 0) (x : ℝ) : X.drawing glyph x y = g.drawing x :=
  X.drawingAt_of_quarter_le glyph (by nlinarith [X.gens.length.cast_nonneg (α := ℝ)]) x

end StepSequence

/-- Nearest points of the unit interval. -/
theorem clamp_cases (x : ℝ) :
    max 0 (min 1 x) = x ∨ (1 ≤ x ∧ max 0 (min 1 x) = 1) ∨ (x ≤ 0 ∧ max 0 (min 1 x) = 0) := by
  grind

/-- A word is carried by the clamp to the unit interval. -/
theorem SurfaceWord.drawing_clamp (f : SurfaceWord A.data a b) (x : ℝ) :
    f.drawing (max 0 (min 1 x)) = f.drawing x := by
  rcases clamp_cases x with h | ⟨hx, h⟩ | ⟨hx, h⟩ <;> rw [h]
  · rw [(f.drawing_outside 1).1 le_rfl, (f.drawing_outside x).1 hx]
  · rw [(f.drawing_outside 0).2 le_rfl, (f.drawing_outside x).2 hx]

/-- A drawing is carried by the clamp to the unit square. -/
theorem StepSequence.drawing_clamp (X : StepSequence G f g) (x y : ℝ) :
    X.drawing glyph (max 0 (min 1 x)) (max 0 (min 1 y)) = X.drawing glyph x y := by
  have hx : ∀ τ, X.drawingAt glyph τ (max 0 (min 1 x)) = X.drawingAt glyph τ x := fun τ => by
    rcases clamp_cases x with h | ⟨hx, h⟩ | ⟨hx, h⟩ <;> rw [h]
    · rw [(X.drawingAt_outside glyph τ 1).1 le_rfl, (X.drawingAt_outside glyph τ x).1 hx]
    · rw [(X.drawingAt_outside glyph τ 0).2 le_rfl, (X.drawingAt_outside glyph τ x).2 hx]
  show X.drawingAt glyph _ _ = _
  rw [hx]
  rcases clamp_cases y with h | ⟨hy, h⟩ | ⟨hy, h⟩ <;> rw [h]
  · rfl
  · exact (X.drawing_of_one_le glyph le_rfl x).trans (X.drawing_of_one_le glyph hy x).symm
  · exact (X.drawing_of_nonpos glyph le_rfl x).trans (X.drawing_of_nonpos glyph hy x).symm

section Cell

variable (X X' : StepSequence G f g) {q : Fin 3 → ℝ}

/-- A cell shows the sphere at the nearest point of the inner cube. -/
theorem cellMark_eq (q : Fin 3 → ℝ) :
    cellMark glyph X X' q = sphereMark glyph X X' (cubeClamp fun i => innerCoord (q i)) :=
  rfl

/-- Of two diagrams with one vertex, the first is the cell at the high end of the middle
coordinate. -/
theorem hcompMark_cellPicture {h : SurfaceWord A.data a b} (Y Y' : StepSequence G g h)
    (q : Fin 3 → ℝ) : hcompMark (cellPicture glyph X X') (cellPicture glyph Y Y') q =
      if 1 ≤ q 1 then cellMark glyph X X' (q - Pi.single 1 1) else cellMark glyph Y Y' q :=
  rfl

/-- Below the cube lies the lower diagram. -/
theorem sphereMark_below (hq : q 2 ≤ 0) :
    sphereMark glyph X X' (cubeClamp q) = X.drawing glyph (q 0) (q 1) := by
  simp only [sphereMark, cubeClamp_apply_of_le_zero hq, zero_ne_one, if_false, if_true]
  exact X.drawing_clamp glyph _ _

/-- Above the cube lies the upper diagram. -/
theorem sphereMark_above (hq : 1 ≤ q 2) :
    sphereMark glyph X X' (cubeClamp q) = X'.drawing glyph (q 0) (q 1) := by
  simp only [sphereMark, cubeClamp_apply_of_one_le hq, if_true]
  exact X'.drawing_clamp glyph _ _

/-- Beyond the high end of the middle coordinate lies the first word. -/
theorem sphereMark_high (hq : 1 ≤ q 1) :
    sphereMark glyph X X' (cubeClamp q) = f.drawing (q 0) := by
  simp only [sphereMark, cubeClamp_apply_of_one_le hq, one_ne_zero, if_false,
    X.drawing_of_one_le glyph le_rfl, X'.drawing_of_one_le glyph le_rfl, ite_self]
  exact f.drawing_clamp _

/-- Beyond the low end of the middle coordinate lies the last word. -/
theorem sphereMark_low (hq : q 1 ≤ 0) :
    sphereMark glyph X X' (cubeClamp q) = g.drawing (q 0) := by
  simp only [sphereMark, cubeClamp_apply_of_le_zero hq, if_true,
    X.drawing_of_nonpos glyph le_rfl, X'.drawing_of_nonpos glyph le_rfl, ite_self]
  exact g.drawing_clamp _

/-- In front of the cube lies the first bulk. -/
theorem sphereMark_front (hq : 1 ≤ q 0) :
    sphereMark glyph X X' (cubeClamp q) = .bulk a := by
  simp only [sphereMark, cubeClamp_apply_of_one_le hq, StepSequence.drawing,
    f.drawing_outside 1, g.drawing_outside 1, X.drawingAt_outside glyph _ 1,
    X'.drawingAt_outside glyph _ 1, le_refl, ite_self]

/-- Behind the cube lies the last bulk. -/
theorem sphereMark_behind (hq : q 0 ≤ 0) :
    sphereMark glyph X X' (cubeClamp q) = .bulk b := by
  simp only [sphereMark, cubeClamp_apply_of_le_zero hq, StepSequence.drawing,
    f.drawing_outside 0, g.drawing_outside 0, X.drawingAt_outside glyph _ 0,
    X'.drawingAt_outside glyph _ 0, le_refl, ite_self]

end Cell

end DefectTQFT

end
