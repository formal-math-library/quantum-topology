import Canon.DefectTQFT.Gray.BendPictures
import Canon.Lemmas.DefectTQFT.Gray.Drawing.StackReading

/-!
# Drawings of sequences turned upside down

Renaming the words of a sequence by equalities leaves its drawing alone. The dagger of a sequence
of lines and bends is drawn as the sequence with the time running backwards and the lines
reversed.

## Main results

* `DefectTQFT.StepSequence.drawingAt_copy`, `DefectTQFT.StepSequence.drawingAt_of_heq`.
* `DefectTQFT.FoldedSequence.drawingAt_dagger`.
-/

noncomputable section

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : D.Label 3}

namespace StepSequence

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
  (glyph : Glyph A G) {f g f' g' : SurfaceWord A.data a b}

/-- Renamed endpoints do not change the drawing. -/
theorem drawingAt_copy (X : StepSequence G f g) (hf : f = f') (hg : g = g') (τ x : ℝ) :
    (X.copy hf hg).drawingAt glyph τ x = X.drawingAt glyph τ x := by
  subst hf hg; rfl

/-- Equal sequences between equal words have the same drawing. -/
theorem drawingAt_of_heq {X : StepSequence G f g} {X' : StepSequence G f' g'} (hf : f = f')
    (hg : g = g') (h : HEq X X') (τ x : ℝ) :
    X.drawingAt glyph τ x = X'.drawingAt glyph τ x := by
  subst hf hg; cases h; rfl

end StepSequence

/-- Reversing lines does nothing to a stack of surfaces. -/
theorem reverseLine_stackMark {L : Fin 4 → Type u} (s t : L 2 → L 3) (a : L 3)
    (l : List ((L 2 × ℤˣ) × ℝ)) (x : ℝ) :
    (stackMark s t a l x).reverseLine = stackMark s t a l x := by
  simp only [stackMark]
  cases l.find? fun p => decide (p.2 = x) <;> rfl

/-- When all of a block has met at one point, away from this point only the surfaces beside it
are seen. -/
theorem stackMark_converging_meet {f g : SurfaceWord A.data a b}
    {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}
    (s : Step G f g) {x : ℝ}
    (hx : x ≠ spot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length) :
    stackMark A.source A.target a
        (converging 1 s.left.letters.length s.src.letters.length f.letters) x =
      stackMark A.source A.target a
        (converging 1 s.left.letters.length s.tgt.letters.length g.letters) x := by
  set L := s.left.letters.length with hL
  set R := s.right.letters.length
  set pt := spot (L + 1 + R) (L : ℝ) with hpt
  have hf : f.letters = s.left.letters ++ (s.src.letters ++ s.right.letters) :=
    congrArg SurfaceWord.letters s.src_eq
  have hg : g.letters = s.left.letters ++ (s.tgt.letters ++ s.right.letters) :=
    congrArg SurfaceWord.letters s.tgt_eq
  -- the heights after meeting
  have key : ∀ {w : SurfaceWord A.data a b} (B : List (A.data.D2 × ℤˣ)),
      w.letters = s.left.letters ++ (B ++ s.right.letters) →
      converging 1 L B.length w.letters =
        placed s.left.letters (fun i => spot (L + 1 + R) (i : ℝ)) ++
          (placed B (fun _ => pt) ++
            placed s.right.letters fun i => spot (L + 1 + R) ((L + 1 + i : ℕ) : ℝ)) := by
    intro w B hw
    have hN : (s.left.letters ++ (B ++ s.right.letters)).length - B.length + 1 = L + 1 + R := by
      simp only [List.length_append, ← hL]
      omega
    erw [converging_eq, hw, placed_append, placed_append]
    refine congrArg₂ _ (placed_congr fun i hi => ?_)
      (congrArg₂ _ (placed_congr fun i hi => ?_) (placed_congr fun i hi => ?_))
    · simp only [convergeSpot, converge, one_mul, add_sub_cancel, hN, convergeIndex]
      rw [if_pos hi]
    · simp only [convergeSpot, converge, one_mul, add_sub_cancel, hN, convergeIndex, hpt]
      rw [if_neg (by omega), if_pos (by omega)]
    · simp only [convergeSpot, converge, one_mul, add_sub_cancel, hN, convergeIndex]
      rw [if_neg (by omega), if_neg (by omega)]
      congr 2
      omega
  have hleft : ∀ i < L, pt < spot (L + 1 + R) (i : ℝ) := fun i hi =>
    spot_lt_spot _ (by exact_mod_cast hi)
  have hright : ∀ i : ℕ, spot (L + 1 + R) ((L + 1 + i : ℕ) : ℝ) < pt := fun i =>
    spot_lt_spot _ (by push_cast; linarith [(i.cast_nonneg : (0 : ℝ) ≤ i)])
  erw [key s.src.letters hf, key s.tgt.letters hg]
  rcases lt_or_gt_of_ne hx with h | h
  · have split : ∀ B : List (A.data.D2 × ℤˣ), IsChainFrom A.data s.start B s.finish →
        stackMark A.source A.target a (placed s.left.letters (fun i => spot (L + 1 + R) (i : ℝ)) ++
          (placed B (fun _ => pt) ++
            placed s.right.letters fun i => spot (L + 1 + R) ((L + 1 + i : ℕ) : ℝ))) x =
          stackMark A.source A.target s.finish
            (placed s.right.letters fun i => spot (L + 1 + R) ((L + 1 + i : ℕ) : ℝ)) x := by
      intro B hB
      erw [← List.append_assoc, stackMark_append_right a _ _ fun p hp => ?_]
      · congr 1
        erw [List.map_append, map_fst_placed, map_fst_placed, List.length_append, length_placed,
          length_placed, ← List.length_append]
        exact IsChainFrom.bulkAfter_eq (A := A) (b := b)
          ((IsChainFrom.append (D := A.data) s.left.isChain hB).append s.right.isChain)
          s.right.isChain
      · rcases List.mem_append.1 hp with hp | hp <;>
          obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp <;> rw [e]
        · exact h.trans (hleft i hi)
        · exact h
    rw [split _ s.src.isChain, split _ s.tgt.isChain]
  · have split : ∀ B : List (A.data.D2 × ℤˣ),
        stackMark A.source A.target a (placed s.left.letters (fun i => spot (L + 1 + R) (i : ℝ)) ++
          (placed B (fun _ => pt) ++
            placed s.right.letters fun i => spot (L + 1 + R) ((L + 1 + i : ℕ) : ℝ))) x =
          stackMark A.source A.target a
            (placed s.left.letters fun i => spot (L + 1 + R) (i : ℝ)) x := fun B =>
      stackMark_append_left a _ _ fun p hp => by
        rcases List.mem_append.1 hp with hp | hp <;>
          obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp <;> rw [e]
        · exact h
        · exact (hright i).trans h
    rw [split, split]

namespace FoldedSequence

variable {glyph : Glyph A (FoldedLabel (D := A.data))}
  (hglyph : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (x : FoldedLabel src tgt),
    glyph x.dagger = (glyph x).reverseLine)
include hglyph

/-- A step turned upside down is drawn with the time running backwards and its line reversed. -/
theorem drawing_dagger {f g : SurfaceWord A.data a b} (s : Step FoldedLabel f g)
    (t x : ℝ) :
    s.dagger.drawing glyph t x = (s.drawing glyph (1 - t) x).reverseLine := by
  have hp : max (0 : ℝ) (1 - |4 * (1 - t) - 2|) = max 0 (1 - |4 * t - 2|) := by
    rw [show 4 * (1 - t) - 2 = -(4 * t - 2) by ring, abs_neg]
  simp only [Step.drawing, Step.dagger, hp]
  rcases lt_trichotomy t (1 / 2) with h | h | h
  · simp only [h.ne, h.le, show ¬1 - t = 1 / 2 by intro e; linarith,
      show ¬1 - t ≤ 1 / 2 by intro e; linarith, false_and, if_false, if_true,
      reverseLine_stackMark]
  · subst h
    norm_num only
    split_ifs with h₁
    · exact hglyph s.gen
    · rw [show max (0 : ℝ) 1 = 1 from max_eq_right zero_le_one]
      rw [reverseLine_stackMark]
      exact (stackMark_converging_meet s fun e => h₁ ⟨trivial, e⟩).symm
  · simp only [h.ne', not_le.2 h, show ¬1 - t = 1 / 2 by intro e; linarith,
      show 1 - t ≤ 1 / 2 by linarith, false_and, if_false, if_true, reverseLine_stackMark]

/-- The dagger of a sequence is drawn with the time running backwards and the lines reversed. -/
theorem drawingAt_dagger {f : SurfaceWord A.data a b} :
    ∀ {g : SurfaceWord A.data a b} (X : FoldedSequence f g) (τ x : ℝ),
      StepSequence.drawingAt glyph (dagger X) τ x =
        (StepSequence.drawingAt glyph X (X.gens.length - τ) x).reverseLine
  | _, .nil, τ, x => (reverseLine_stackMark _ _ _ _ _).symm
  | _, .cons p s, τ, x => by
    have ih := drawingAt_dagger p (τ - 1) x
    have hlen : (StepSequence.single s.dagger).gens.length = 1 := rfl
    simp only [dagger, StepSequence.drawingAt_comp, hlen, Nat.cast_one]
    conv_rhs => rw [StepSequence.drawingAt]
    simp only [StepSequence.gens, List.length_append, List.length_singleton, Nat.cast_add,
      Nat.cast_one]
    by_cases h₁ : τ ≤ 1
    · rw [if_pos h₁]
      have hstep : StepSequence.drawingAt glyph (StepSequence.single s.dagger) τ x =
          (s.drawing glyph (1 - τ) x).reverseLine := by
        by_cases h₀ : τ ≤ 0
        · rw [StepSequence.drawingAt_of_le_quarter glyph _ (by linarith),
            Step.drawing_of_quarter_le glyph s (by linarith)]
          exact (reverseLine_stackMark _ _ _ _ _).symm
        · simp only [StepSequence.single, StepSequence.drawingAt, StepSequence.gens,
            List.length_nil, Nat.cast_zero, sub_zero, if_neg h₀]
          exact drawing_dagger hglyph s τ x
      rw [hstep]
      rcases lt_or_eq_of_le h₁ with h | h
      · rw [if_neg (by linarith), show (p.gens.length : ℝ) + 1 - τ - p.gens.length = 1 - τ by ring]
      · rw [h, if_pos (by linarith), sub_self, Step.drawing_of_le_quarter glyph s (by norm_num),
          StepSequence.drawingAt_of_quarter_le glyph p (by linarith)]
    · rw [if_neg h₁, if_pos (by linarith), ih,
        show (p.gens.length : ℝ) - (τ - 1) = p.gens.length + 1 - τ by ring]

end FoldedSequence

namespace FoldedSequence

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}

/-- The dagger has as many steps. -/
theorem length_gens_dagger {f : SurfaceWord A.data a b} :
    ∀ {g : SurfaceWord A.data a b} (X : FoldedSequence f g),
      (dagger X).gens.length = X.gens.length
  | _, .nil => rfl
  | _, .cons p s => by
    refine (StepSequence.length_gens_comp _ _).trans ?_
    rw [length_gens_dagger p]
    simp only [StepSequence.gens, StepSequence.single, List.length_append, List.length_singleton,
      List.nil_append]
    omega

end FoldedSequence

/-- A folded label drawn backwards is drawn with its line reversed. -/
theorem FoldedLabel.glyph_dagger {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b : A.data.D3}
    {src tgt : SurfaceWord A.data a b} (x : FoldedLabel src tgt) :
    (FoldedLabel.glyph x.dagger : Mark D.Label) = (FoldedLabel.glyph x).reverseLine := by
  rcases x with (v | v) | y <;> rfl

end DefectTQFT

end
