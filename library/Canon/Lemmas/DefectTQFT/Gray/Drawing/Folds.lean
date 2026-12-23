import Canon.Lemmas.DefectTQFT.Gray.Drawing.Dagger
import Canon.Lemmas.DefectTQFT.Gray.SequenceLaws

/-!
# The drawing of a fold between further surfaces

The fold of a word, with further surfaces before and after it, is drawn as one birth after the
other: in the unit of time `j` the pair of the letter `j + 1` places before the end is born in
between the pairs born before it.

## Main definitions and results

* `DefectTQFT.foldWord P l Q j`: the letters after `j` births.
* `DefectTQFT.FoldedSequence.drawingAt_coevList`.
-/

noncomputable section

namespace DefectTQFT

universe u

/-- The letters after the last `j` letters of `l` have been born between `P` and `Q`. -/
def foldWord {α : Type u} (P l Q : List (α × ℤˣ)) (j : ℕ) : List (α × ℤˣ) :=
  P ++ (((l.drop (l.length - j)).map fun x => (x.1, -x.2)).reverse ++
    (l.drop (l.length - j) ++ Q))

/-- A letter before all those born changes nothing. -/
theorem foldWord_cons {α : Type u} (P l Q : List (α × ℤˣ)) (x : α × ℤˣ) {j : ℕ}
    (hj : j ≤ l.length) : foldWord P (x :: l) Q j = foldWord P l Q j := by
  simp only [foldWord, List.length_cons, Nat.succ_sub hj, List.drop_succ_cons]

/-- All but the first letter have been born. -/
theorem foldWord_length {α : Type u} (P l Q : List (α × ℤˣ)) (x : α × ℤˣ) :
    foldWord P (x :: l) Q l.length =
      (P ++ ((l.map fun y => (y.1, -y.2)).reverse ++ l)) ++ Q := by
  rw [foldWord_cons _ _ _ _ le_rfl, foldWord, Nat.sub_self, List.drop_zero]
  simp only [List.append_assoc]

/-- All letters have been born. -/
theorem foldWord_all {α : Type u} (P l Q : List (α × ℤˣ)) :
    foldWord P l Q l.length = (P ++ ((l.map fun y => (y.1, -y.2)).reverse ++ l)) ++ Q := by
  rw [foldWord, Nat.sub_self, List.drop_zero]
  simp only [List.append_assoc]

namespace StepSequence

variable {D : DefectData₃.{u}} {a b c d : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}

/-- Renamed endpoints do not change the steps. -/
theorem gens_copy {f g f' g' : SurfaceWord D a b} (X : StepSequence G f g) (hf : f = f')
    (hg : g = g') : (X.copy hf hg).gens = X.gens := by
  subst hf hg; rfl

/-- Whiskering does not change the number of steps. -/
theorem length_gens_whisker {f : SurfaceWord D b c} (e : SurfaceWord D a b)
    (e' : SurfaceWord D c d) : ∀ {g : SurfaceWord D b c} (X : StepSequence G f g),
      (whiskerRight (whiskerLeft e X) e').gens.length = X.gens.length
  | _, .nil => rfl
  | _, .cons p s => by
    simp [whiskerLeft, whiskerRight, gens, length_gens_whisker e e' p]

end StepSequence

variable {D : DefectData.{u} 3} {A : AdjacencyReading D}

/-- The fold of a word has as many steps as letters. -/
theorem FoldedSequence.length_gens_coevList : ∀ {a b : D.Label 3} (l : List (D.Label 2 × ℤˣ))
    (h : IsChainFrom A.data a l b),
    (FoldedSequence.coevList (D := A.data) l h).gens.length = l.length
  | _, _, [], h => by cases h; rfl
  | _, _, x :: l, h => by
    erw [coevList, StepSequence.length_gens_comp, length_gens_coevList l h.2,
      StepSequence.gens_copy]
    rfl

variable {glyph : Glyph A (FoldedLabel (D := A.data))}
  (hfold : ∀ {c d : A.data.D3} {src tgt : SurfaceWord A.data c d} (x : FoldLabel src tgt),
    glyph (Sum.inr x) = .crease x.letter.1)
include hfold

/-- In the unit of time `j` a fold between further surfaces is drawn as the birth of one pair. -/
theorem FoldedSequence.drawingAt_coevList : ∀ {a c : D.Label 3}
    (l : List (D.Label 2 × ℤˣ)) (h : IsChainFrom A.data a l c) {e g : D.Label 3}
    (P : SurfaceWord A.data e c) (Q : SurfaceWord A.data c g) {j : ℕ} (hj : j < l.length) {t : ℝ},
    t ∈ Set.Icc (0 : ℝ) 1 → ∀ y : ℝ,
    StepSequence.drawingAt glyph (StepSequence.whiskerRight
      (StepSequence.whiskerLeft P (FoldedSequence.coevList (D := A.data) l h)) Q)
        (j + t) y =
      if t = 1 / 2 ∧ y = spot (P.letters.length + j + 1 + (j + Q.letters.length))
          ((P.letters.length + j : ℕ) : ℝ) then
        .crease (l[l.length - 1 - j]'(by omega)).1
      else if t ≤ 1 / 2 then
        stackMark A.source A.target e (converging (max 0 (1 - |4 * t - 2|))
          (P.letters.length + j) 0 (foldWord P.letters l Q.letters j)) y
      else stackMark A.source A.target e (converging (max 0 (1 - |4 * t - 2|))
          (P.letters.length + j) 2 (foldWord P.letters l Q.letters (j + 1))) y
  | _, _, [], h, _, _, _, _, j, hj, _, _, _ => absurd hj (Nat.not_lt_zero j)
  | _, c, x :: l, h, e, g, P, Q, j, hj, t, ht, y => by
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    have hsingle : ∀ {f f' g' : SurfaceWord A.data c c} (s : Step FoldedLabel f f') (hg : f' = g')
        (τ : ℝ), StepSequence.drawingAt glyph (StepSequence.whiskerRight
          (StepSequence.whiskerLeft P ((StepSequence.single s).copy rfl hg)) Q) τ y =
        StepSequence.drawingAt glyph
          (StepSequence.single ((s.whiskerLeft P).whiskerRight Q)) τ y := by
      intro f f' g' s hg τ
      subst hg; rfl
    have hlen : (StepSequence.whiskerRight (StepSequence.whiskerLeft P
        (coevList (D := A.data) l h₂)) Q).gens.length = l.length := by
      exact (StepSequence.length_gens_whisker (D := A.data) P Q _).trans
        (length_gens_coevList (A := A) l h₂)
    erw [coevList, StepSequence.whiskerLeft_comp, StepSequence.whiskerRight_comp,
      StepSequence.drawingAt_comp, hlen]
    rcases Nat.lt_or_ge j l.length with hjl | hjl
    · have : (j : ℝ) + 1 ≤ l.length := by exact_mod_cast hjl
      rw [if_pos (by linarith [ht.2]),
        FoldedSequence.drawingAt_coevList l h₂ P Q hjl ht y]
      erw [foldWord_cons _ _ _ x hjl.le, foldWord_cons _ _ _ x (Nat.succ_le_of_lt hjl)]
      simp only [List.length_cons, show l.length + 1 - 1 - j = (l.length - 1 - j) + 1 by omega,
        List.getElem_cons_succ]
    obtain rfl : j = l.length := le_antisymm (Nat.lt_succ_iff.1 hj) hjl
    have hR :
        (((birth (D := A.data) x ⟨l, h₂⟩).whiskerLeft P).whiskerRight Q).right.letters.length =
        l.length + Q.letters.length := List.length_append
    have hL : (((birth (D := A.data) x ⟨l, h₂⟩).whiskerLeft P).whiskerRight Q).left.letters.length =
        P.letters.length + l.length := by
      simp [Step.whiskerRight, Step.whiskerLeft, birth, SurfaceWord.comp, SurfaceWord.reverse]
      exact List.length_map _
    have hsrc : ((P.comp ((SurfaceWord.reverse (D := A.data) ⟨l, h₂⟩).comp ⟨l, h₂⟩)).comp
        Q).letters = foldWord P.letters (x :: l) Q.letters l.length :=
      (foldWord_length _ _ _ _).symm
    by_cases ht₀ : t ≤ 0
    · obtain rfl : t = 0 := le_antisymm ht₀ ht.1
      rw [if_pos (by simp), if_neg (by norm_num), if_pos (by norm_num),
        StepSequence.drawingAt_of_quarter_le glyph _ (by rw [hlen]; norm_num),
        show max (0 : ℝ) (1 - |4 * 0 - 2|) = 0 by norm_num, converging_zero]
      erw [← hsrc]
      rfl
    · rw [if_neg (by linarith [not_le.1 ht₀]), add_sub_cancel_left]
      erw [hsingle]
      simp only [StepSequence.single, StepSequence.drawingAt, StepSequence.gens, List.length_nil,
        Nat.cast_zero, sub_zero, if_neg ht₀, Step.drawing, slot_eq_spot, hL, hR]
      have htgt : ((P.comp (((SurfaceWord.single (D := A.data) x).comp ⟨l, h₂⟩).reverse.comp
          ((SurfaceWord.single (D := A.data) x).comp ⟨l, h₂⟩))).comp Q).letters =
            foldWord P.letters (x :: l) Q.letters (l.length + 1) :=
        (foldWord_all _ (x :: l) _).symm
      split_ifs with h₁ h₂'
      · simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_self, List.getElem_cons_zero]
        exact hfold _
      · erw [← hsrc]
        rfl
      · erw [← htgt]
        rfl

end DefectTQFT

end
