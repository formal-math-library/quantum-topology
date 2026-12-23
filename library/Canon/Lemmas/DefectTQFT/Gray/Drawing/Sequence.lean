import Canon.Lemmas.DefectTQFT.Gray.Drawing.Stack

/-!
# Drawings of composite sequences

A drawing is straight in the first and in the last quarter of its time, and the drawing of a
composite is that of the first sequence followed by that of the second.

## Main results

* `DefectTQFT.StepSequence.drawingAt_of_le_quarter`,
  `DefectTQFT.StepSequence.drawingAt_of_quarter_le`.
* `DefectTQFT.StepSequence.drawingAt_comp`.
-/

noncomputable section

namespace DefectTQFT

universe u

/-- Converging positions are inside the unit interval. -/
theorem convergeSpot_mem {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {K m N i : ℕ} (hN : K + m ≤ N)
    (hi : i < N) : convergeSpot p K m N i ∈ Set.Ioo (0 : ℝ) 1 := by
  have h₁ := spot_natCast_mem hi
  have h₂ : spot (N - m + 1) (convergeIndex K m i) ∈ Set.Ioo (0 : ℝ) 1 :=
    spot_natCast_mem (by simp only [convergeIndex]; split_ifs <;> lia)
  have h : convergeSpot p K m N i =
      (1 - p) • spot N i + p • spot (N - m + 1) (convergeIndex K m i) := by
    simp only [convergeSpot, converge, smul_eq_mul]
    ring
  rw [h]
  exact convex_Ioo 0 1 h₁ h₂ (by linarith [hp.2]) hp.1 (by ring)

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b c : D.Label 3}
  {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G)

/-- The bulk after all letters of a chain is its end. -/
theorem IsChainFrom.bulkAfter_length : ∀ {a b : D.Label 3} {l : List (D.Label 2 × ℤˣ)},
    IsChainFrom A.data a l b → bulkAfter A.source A.target a l l.length = b
  | _, _, [], h => h
  | a, b, x :: l, h => by
    have ih := IsChainFrom.bulkAfter_length h.2
    show bulkAfter A.source A.target a ([x] ++ l) (l.length + 1) = b
    rw [show l.length + 1 = ([x] : List (D.Label 2 × ℤˣ)).length + l.length from Nat.add_comm _ _,
      bulkAfter_append_right a [x] l le_rfl]
    exact ih

/-- A step is straight in its first quarter. -/
theorem Step.drawing_of_le_quarter {f g : SurfaceWord A.data a b} (s : Step G f g) {t : ℝ}
    (ht : t ≤ 1 / 4) (x : ℝ) :
    s.drawing glyph t x = f.drawing x := by
  have h : max 0 (1 - |4 * t - 2|) = 0 := meetShare_eq_zero (.inl ht)
  simp only [Step.drawing, h, show ¬(t = 1 / 2) by linarith, false_and, if_false,
    show t ≤ 1 / 2 by linarith, if_true]
  erw [converging_zero]
  rfl

/-- A step is straight in its last quarter. -/
theorem Step.drawing_of_quarter_le {f g : SurfaceWord A.data a b} (s : Step G f g) {t : ℝ}
    (ht : 3 / 4 ≤ t) (x : ℝ) :
    s.drawing glyph t x = g.drawing x := by
  have h : max 0 (1 - |4 * t - 2|) = 0 := meetShare_eq_zero (.inr ht)
  simp only [Step.drawing, h, show ¬(t = 1 / 2) by linarith, false_and, if_false,
    show ¬(t ≤ 1 / 2) by linarith]
  erw [converging_zero]
  rfl

omit glyph in
/-- The letters of the two words of a step. -/
theorem Step.length_letters {f g : SurfaceWord A.data a b} (s : Step G f g) :
    f.letters.length =
        s.left.letters.length + s.src.letters.length + s.right.letters.length ∧
      g.letters.length =
        s.left.letters.length + s.tgt.letters.length + s.right.letters.length := by
  have h₁ := congrArg (fun w : SurfaceWord A.data a b => w.letters.length) s.src_eq
  have h₂ := congrArg (fun w : SurfaceWord A.data a b => w.letters.length) s.tgt_eq
  simp only [SurfaceWord.comp, List.length_append] at h₁ h₂
  exact ⟨by lia, by lia⟩

namespace StepSequence

variable {f g h : SurfaceWord A.data a b}

omit glyph in
/-- The steps of a composite are those of the two sequences. -/
theorem length_gens_comp (X : StepSequence G f g) : ∀ {h : SurfaceWord A.data a b}
    (Y : StepSequence G g h), (X.comp Y).gens.length = X.gens.length + Y.gens.length
  | _, .nil => rfl
  | _, .cons p s => by
    have := length_gens_comp X p
    simp only [StepSequence.comp, gens, List.length_append, List.length_singleton, this]
    lia

/-- In its first quarter unit of time a sequence is straight. -/
theorem drawingAt_of_le_quarter : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g) {τ : ℝ},
    τ ≤ 1 / 4 → ∀ x, X.drawingAt glyph τ x = f.drawing x
  | _, .nil, _, _, _ => rfl
  | _, .cons p s, τ, hτ, x => by
    by_cases h : τ ≤ (p.gens.length : ℝ)
    · rw [drawingAt, if_pos h]
      exact drawingAt_of_le_quarter p hτ x
    · have h0 : p.gens.length = 0 := by
        by_contra h0
        have : (1 : ℝ) ≤ p.gens.length := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
        exact h (by linarith)
      rw [drawingAt, if_neg h, s.drawing_of_le_quarter glyph (by simp [h0]; linarith)]
      cases p with
      | nil => rfl
      | cons q r => simp [gens] at h0

/-- In its last quarter unit of time a sequence is straight. -/
theorem drawingAt_of_quarter_le : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g) {τ : ℝ},
    (X.gens.length : ℝ) - 1 / 4 ≤ τ → ∀ x, X.drawingAt glyph τ x = g.drawing x
  | _, .nil, _, _, _ => rfl
  | _, .cons p s, τ, hτ, x => by
    simp only [gens, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one] at hτ
    rw [drawingAt, if_neg (by linarith)]
    exact s.drawing_of_quarter_le glyph (by linarith) x

/-- A composite is drawn as the first sequence and then the second. -/
theorem drawingAt_comp (X : StepSequence G f g) : ∀ {h : SurfaceWord A.data a b}
    (Y : StepSequence G g h) (τ x : ℝ), (X.comp Y).drawingAt glyph τ x =
      if τ ≤ X.gens.length then X.drawingAt glyph τ x
      else Y.drawingAt glyph (τ - X.gens.length) x
  | _, .nil, τ, x => by
    split_ifs with hτ
    · rfl
    · exact drawingAt_of_quarter_le glyph X (by linarith [le_of_not_ge hτ]) x
  | _, .cons p s, τ, x => by
    have hn := p.gens.length.cast_nonneg (α := ℝ)
    simp only [StepSequence.comp, drawingAt, length_gens_comp, Nat.cast_add]
    rw [drawingAt_comp X p τ x]
    by_cases h₁ : τ ≤ (X.gens.length : ℝ)
    · simp [h₁, show τ ≤ (X.gens.length : ℝ) + p.gens.length by linarith]
    · by_cases h₂ : τ ≤ (X.gens.length : ℝ) + p.gens.length
      · simp [h₁, h₂, show τ - (X.gens.length : ℝ) ≤ p.gens.length by linarith]
      · simp [h₁, h₂, show ¬τ - (X.gens.length : ℝ) ≤ p.gens.length by linarith, sub_sub]

end StepSequence

end DefectTQFT

end
