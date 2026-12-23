import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.ExchangeSheets

/-!
# The strands of the saddle passing a cusp

For a sign the member with the cut falls into strands: over the lines far to the left three
sheets in the order of the height, over those of the cut three, over those to the right one, on the
side of the sign three strands up to the cut, the saddle with a further sheet on the left of the cut
and a fold with a further sheet on its right.  All of them are admissible, also while their lines
or levels move, and over smaller boxes the sheets of one are those of another.

## Main definitions

* `CobordismLow.Sites.Exchange.turnBand`: the sheets in the order of the height and in the turned
  order.

## Main results

* `CobordismLow.Sites.Exchange.isAdmissible_leftLines`, `isAdmissible_middleLines`,
  `isAdmissible_rightLines`, `isAdmissible_strand`, `isAdmissible_lastStrand`,
  `isAdmissible_cutLeft`, `isAdmissible_cutRight`, `isAdmissible_total`.
* `CobordismLow.Sites.Exchange.mem_band_strand_of_left`, `mem_band_strand_of_middle`,
  `mem_band_cutLeft_of_left`, `mem_band_cutLeft_of_turn`, `mem_band_cutRight_of_middle`,
  `mem_band_cutRight_of_right`, `mem_band_total`: the sheets correspond.
-/

open Set Canon.Bordism

noncomputable section

namespace CobordismLow.Sites.Exchange

variable {P : Type} [TopologicalSpace P] {r s : C(P, ℝ)} {M : C(P, Fin 2 → Fin 2 → ℝ)}
  {τ υ : C(P, unitInterval)} {k : Fin 2 → ℕ} {l l' : Fin (k 0 + 1) →o Fin 3}
  {e : Fin (k 1 + 1) →o Fin 2} {m : ℕ} {f : Fin 3 → Option (Fin m)}
  (hr : ∀ p, r p = 1)
include hr

/-- The data of a point in the box of a strand grid. -/
theorem mem_box {a b : Fin 3} (hl : ∀ j, a ≤ l j ∧ l j ≤ b) (hl' : ∀ j, a ≤ l' j ∧ l' j ≤ b)
    (hs : ∀ p, |s p| ≤ 1) {q : (Fin 2 → ℝ) × P}
    (hq : times r s q ∈ (strandGrid s τ υ l l' e).span q.2) :
    lineLo a < q.1 0 ∧ q.1 0 < lineHi b ∧ |q.1 0| ≤ 2 ∧
      |time 1 (s q.2) (q.1 0) (q.1 1)| < 1 / 400 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := mem_span_strandGrid hl hl' (hs _) hq
  exact ⟨h₁, h₂, h₃, hr q.2 ▸ h₄⟩

/-- Two heights in a box of a strand grid make a strip when they do not occur. -/
theorem isStrip_strandGrid {a b : Fin 3} (hl : ∀ j, a ≤ l j ∧ l j ≤ b)
    (hl' : ∀ j, a ≤ l' j ∧ l' j ≤ b) (hs : ∀ p, |s p| ≤ 1) {c : C(P, ℝ)} {lo hi : ℝ}
    (hle : lo ≤ hi)
    (hne : ∀ q, times r s q ∈ (strandGrid s τ υ l l' e).span q.2 → lineLo a < q.1 0 →
      q.1 0 < lineHi b → |time 1 (s q.2) (q.1 0) (q.1 1)| < 1 / 400 →
      c q.2 * q.1 1 ≠ lo ∧ c q.2 * q.1 1 ≠ hi) :
    IsStrip r s (strandGrid s τ υ l l' e) c lo hi where
  le := hle
  box q hq := by
    rw [hr]
    exact (mem_box hr hl hl' hs hq).2.2
  ne q hq := by
    obtain ⟨h₁, h₂, -, h₄⟩ := mem_box hr hl hl' hs hq
    exact hne q hq h₁ h₂ h₄

section Left

variable (hl : ∀ j, l j = 0 ∧ l' j = 0) (hs : ∀ p, |s p| ≤ 1)
include hl hs

/-- Far to the left the heights of minus one half and one half do not occur. -/
theorem isStrip_leftLines :
    IsStrip r s (strandGrid s τ υ l l' e) (ContinuousMap.const P 1) (-1 / 2) (1 / 2) := by
  refine isStrip_strandGrid hr (a := 0) (b := 0) (fun j ↦ by simp [(hl j).1])
    (fun j ↦ by simp [(hl j).2]) hs (by norm_num) fun q _ _ h₂ ht ↦ ?_
  have key : q.1 1 ≠ -1 / 2 ∧ q.1 1 ≠ 1 / 2 :=
    ⟨fun h ↦ not_le.2 ht (abs_time_half (hs _) (le_of_lt h₂) (Or.inr h)),
      fun h ↦ not_le.2 ht (abs_time_half (hs _) (le_of_lt h₂) (Or.inl h))⟩
  simpa using key

/-- The three sheets far to the left are admissible. -/
theorem isAdmissible_leftLines (hM : ∀ p, LinearIndependent ℝ (M p)) :
    IsAdmissible r s M (strandGrid s τ υ l l' e)
      (kept (ContinuousMap.const P 1) (-1 / 2) (1 / 2) f) := by
  have hb : ∀ j, (0 : Fin 3) ≤ l j ∧ l j ≤ 0 := fun j ↦ by simp [(hl j).1]
  have hb' : ∀ j, (0 : Fin 3) ≤ l' j ∧ l' j ≤ 0 := fun j ↦ by simp [(hl j).2]
  refine isAdmissible_kept hM hr hs (isStrip_leftLines hr hl hs) (fun q i hq _ _ j hj ↦ ?_)
    fun p i hq _ ↦ absurd (mem_box hr hb hb' hs (q := (0, p)) hq).2.1
      (by norm_num [lineHi] : ¬((0 : Fin 2 → ℝ) 0 < lineHi 0))
  exact slopeY_ne_zero_of_le_neg_one (hs _) (hj.2.trans (line_mem hb hb' j).2)
    (mem_box hr hb hb' hs hq).2.2.2

end Left

section Right

variable (hl : ∀ j, l j = 2 ∧ l' j = 2) (hs : ∀ p, |s p| ≤ 1)
include hl hs

/-- Far to the right the heights of minus four and four do not occur. -/
theorem isStrip_rightLines :
    IsStrip r s (strandGrid s τ υ l l' e) (ContinuousMap.const P 1) (-4) 4 := by
  refine isStrip_strandGrid hr (a := 2) (b := 2) (fun j ↦ by simp [(hl j).1])
    (fun j ↦ by simp [(hl j).2]) hs (by norm_num) fun q hq _ _ ht ↦ ?_
  have hb : ∀ j, (2 : Fin 3) ≤ l j ∧ l j ≤ 2 := fun j ↦ by simp [(hl j).1]
  have hb' : ∀ j, (2 : Fin 3) ≤ l' j ∧ l' j ≤ 2 := fun j ↦ by simp [(hl j).2]
  have h := turn_mem_Ioo (hs _) (mem_box hr hb hb' hs hq).2.2.1 ht (b := 1) (abs_one (α := ℝ)).le
  exact ⟨h.1.ne', h.2.ne⟩

/-- The sheet far to the right is admissible. -/
theorem isAdmissible_rightLines (hM : ∀ p, LinearIndependent ℝ (M p)) :
    IsAdmissible r s M (strandGrid s τ υ l l' e)
      (kept (ContinuousMap.const P 1) (-4) 4 f) := by
  have hb : ∀ j, (2 : Fin 3) ≤ l j ∧ l j ≤ 2 := fun j ↦ by simp [(hl j).1]
  have hb' : ∀ j, (2 : Fin 3) ≤ l' j ∧ l' j ≤ 2 := fun j ↦ by simp [(hl j).2]
  refine isAdmissible_kept hM hr hs (isStrip_rightLines hr hl hs) (fun q i _ _ _ j hj ↦ ?_)
    fun p i hq _ ↦ absurd (mem_box hr hb hb' hs (q := (0, p)) hq).1
      (by norm_num [lineLo, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail] :
        ¬(lineLo 2 < (0 : Fin 2 → ℝ) 0))
  exact slopeY_ne_zero_of_one_le (hs _) ((line_mem hb hb' j).1.trans hj.1)

end Right

variable (hsign : ∀ p, s p = 1 ∨ s p = -1)
include hsign

omit hr in
/-- Signs are at most one. -/
theorem abs_sign_le (p : P) : |s p| ≤ 1 := by
  rcases hsign p with h | h <;> simp [h]

section Middle

variable (hl : ∀ j, l j = 1 ∧ l' j = 1)
include hl

/-- At the cut the turned heights of minus one half and minus one twentieth do not occur. -/
theorem isStrip_middleLines :
    IsStrip r s (strandGrid s τ υ l l' e) s (-1 / 2) (-1 / 20) :=
  isStrip_strandGrid hr (a := 1) (b := 1) (fun j ↦ by simp [(hl j).1])
    (fun j ↦ by simp [(hl j).2]) (abs_sign_le hsign) (by norm_num) fun q _ h₁ h₂ ht ↦
      ⟨turn_ne_half (hsign _) h₂.le ht, turn_ne_twentieth (hsign _) h₁.le ht⟩

/-- The three sheets at the cut are admissible. -/
theorem isAdmissible_middleLines (hM : ∀ p, LinearIndependent ℝ (M p)) :
    IsAdmissible r s M (strandGrid s τ υ l l' e) (kept s (-1 / 2) (-1 / 20) f) := by
  have hb : ∀ j, (1 : Fin 3) ≤ l j ∧ l j ≤ 1 := fun j ↦ by simp [(hl j).1]
  have hb' : ∀ j, (1 : Fin 3) ≤ l' j ∧ l' j ≤ 1 := fun j ↦ by simp [(hl j).2]
  have hs := abs_sign_le hsign
  refine isAdmissible_kept hM hr hs (isStrip_middleLines hr hsign hl) (fun q i hq _ _ j hj ↦ ?_)
    fun p i hq _ ↦ absurd (mem_box hr hb hb' hs (q := (0, p)) hq).1
      (by norm_num [lineLo] : ¬(lineLo 1 < (0 : Fin 2 → ℝ) 0))
  exact slopeY_ne_zero_of_line 1 (hs _) (fun _ ↦ hsign _)
    ⟨(line_mem hb hb' j).1.trans hj.1, hj.2.trans (line_mem hb hb' j).2⟩
    (mem_box hr hb hb' hs hq).2.2.2

end Middle

section Strand

variable (hl : ∀ j, l j ≤ 1 ∧ l' j ≤ 1) (hυ : ∀ p, (υ p : ℝ) = 1)
include hl hυ

/-- On the side of the sign the turned last time is positive. -/
theorem turned_time_pos {q : (Fin 2 → ℝ) × P}
    (hq : times r s q ∈ (strandGrid s τ υ l l' e).span q.2) :
    0 < time 1 1 (q.1 0) (s q.2 * q.1 1) ∧
      time 1 1 (q.1 0) (s q.2 * q.1 1) < 1 / 400 := by
  have h : times r s q 1 = time (r q.2) (s q.2) (q.1 0) (q.1 1) := rfl
  have hpos := pos_of_mem_span (hsign _) (hυ _) hq
  rw [h, hr, ← time_turn (hsign _)] at hpos
  refine ⟨by linarith, ?_⟩
  have ht := (mem_box hr (a := 0) (b := 1) (fun j ↦ ⟨Fin.zero_le _, (hl j).1⟩)
    (fun j ↦ ⟨Fin.zero_le _, (hl j).2⟩) (abs_sign_le hsign) hq).2.2.2
  exact (le_abs_self _).trans_lt (abs_time_turn (hsign _) ▸ ht)

/-- On the side of the sign up to the cut minus one half and zero do not occur. -/
theorem isStrip_strand : IsStrip r s (strandGrid s τ υ l l' e) s (-1 / 2) 0 :=
  isStrip_strandGrid hr (a := 0) (b := 1) (fun j ↦ ⟨Fin.zero_le _, (hl j).1⟩)
    (fun j ↦ ⟨Fin.zero_le _, (hl j).2⟩) (abs_sign_le hsign) (by norm_num) fun q hq _ h₂ ht ↦
      ⟨turn_ne_half (hsign _) h₂.le ht, fun h ↦ by
        simpa [h, time] using (turned_time_pos hr hsign hl hυ hq).1⟩

/-- The three strands on the side of the sign are admissible. -/
theorem isAdmissible_strand (hM : ∀ p, LinearIndependent ℝ (M p)) :
    IsAdmissible r s M (strandGrid s τ υ l l' e) (kept s (-1 / 2) 0 f) := by
  refine isAdmissible_kept hM hr (abs_sign_le hsign) (isStrip_strand hr hsign hl hυ)
    (fun q i hq _ _ j hj ↦ ?_) fun p i hq _ ↦ ?_
  · have h := turned_time_pos hr hsign hl hυ hq
    have hx := hj.2.trans (line_mem (a := 0) (b := 1) (fun j ↦ ⟨Fin.zero_le _, (hl j).1⟩)
      (fun j ↦ ⟨Fin.zero_le _, (hl j).2⟩) j).2
    rw [slopeY_eq (hsign _)]
    exact slopeY_ne_zero_of_pos hx h.1 h.2
  · have h := (turned_time_pos hr hsign hl hυ (q := (0, p)) hq).1
    simp [time] at h

end Strand

section Last

variable (hl : ∀ j, 1 ≤ l j ∧ 1 ≤ l' j)
include hl

/-- From the cut on minus four and minus one twentieth do not occur. -/
theorem isStrip_cutRight : IsStrip r s (strandGrid s τ υ l l' e) s (-4) (-1 / 20) := by
  have hb : ∀ j, (1 : Fin 3) ≤ l j ∧ l j ≤ 2 := fun j ↦ ⟨(hl j).1, Fin.le_last _⟩
  have hb' : ∀ j, (1 : Fin 3) ≤ l' j ∧ l' j ≤ 2 := fun j ↦ ⟨(hl j).2, Fin.le_last _⟩
  exact isStrip_strandGrid hr hb hb' (abs_sign_le hsign) (by norm_num) fun q hq h₁ _ ht ↦
    ⟨(turn_mem_Ioo (abs_sign_le hsign _) (mem_box hr hb hb' (abs_sign_le hsign) hq).2.2.1 ht
      (abs_sign_le hsign _)).1.ne', turn_ne_twentieth (hsign _) h₁.le ht⟩

/-- The last sheet from the cut on is admissible while its lines move. -/
theorem isAdmissible_lastStrand (hM : ∀ p, LinearIndependent ℝ (M p))
    (hf : f 0 = none ∧ f 1 = none) :
    IsAdmissible r s M (strandGrid s τ υ l l' e) (kept s (-4) (-1 / 20) f) := by
  have hb : ∀ j, (1 : Fin 3) ≤ l j ∧ l j ≤ 2 := fun j ↦ ⟨(hl j).1, Fin.le_last _⟩
  have hb' : ∀ j, (1 : Fin 3) ≤ l' j ∧ l' j ≤ 2 := fun j ↦ ⟨(hl j).2, Fin.le_last _⟩
  refine isAdmissible_kept hM hr (abs_sign_le hsign) (isStrip_cutRight hr hsign hl)
    (fun q i _ hi hfi j hj ↦ ?_) fun p i hq _ ↦ absurd
      (mem_box hr hb hb' (abs_sign_le hsign) (q := (0, p)) hq).1
      (by norm_num [lineLo] : ¬(lineLo 1 < (0 : Fin 2 → ℝ) 0))
  have hi2 : i = 2 := by
    fin_cases i
    exacts [(hfi hf.1).elim, (hfi hf.2).elim, rfl]
  subst hi2
  rw [slopeY_eq (hsign _)]
  exact slopeY_ne_zero_of_twentieth_lt ((line_mem hb hb' j).1.trans hj.1) hi

/-- The fold and the further sheet on the right of the cut are admissible. -/
theorem isAdmissible_cutRight (hM : ∀ p, LinearIndependent ℝ (M p)) (h : l = l') :
    IsAdmissible r s M (strandGrid s τ υ l l' e) (kept s (-4) (-1 / 20) f) := by
  have hb : ∀ j, (1 : Fin 3) ≤ l j ∧ l j ≤ 2 := fun j ↦ ⟨(hl j).1, Fin.le_last _⟩
  have hb' : ∀ j, (1 : Fin 3) ≤ l' j ∧ l' j ≤ 2 := fun j ↦ ⟨(hl j).2, Fin.le_last _⟩
  refine isAdmissible_kept hM hr (abs_sign_le hsign) (isStrip_cutRight hr hsign hl)
    (fun q i hq _ _ j hj ↦ ?_) fun p i hq _ ↦ absurd
      (mem_box hr hb hb' (abs_sign_le hsign) (q := (0, p)) hq).1
      (by norm_num [lineLo] : ¬(lineLo 1 < (0 : Fin 2 → ℝ) 0))
  subst h
  rw [(line_eq j).1, (line_eq j).2] at hj
  exact slopeY_ne_zero_of_line (l j) (abs_sign_le hsign _) (fun _ ↦ hsign _) hj
    (mem_box hr hb hb' (abs_sign_le hsign) hq).2.2.2

end Last

section CutLeft

variable (hl : ∀ j, l j ≤ 1 ∧ l' j ≤ 1)
include hl

/-- Up to the cut minus one half and four do not occur. -/
theorem isStrip_cutLeft : IsStrip r s (strandGrid s τ υ l l' e) s (-1 / 2) 4 := by
  have hb : ∀ j, (0 : Fin 3) ≤ l j ∧ l j ≤ 1 := fun j ↦ ⟨Fin.zero_le _, (hl j).1⟩
  have hb' : ∀ j, (0 : Fin 3) ≤ l' j ∧ l' j ≤ 1 := fun j ↦ ⟨Fin.zero_le _, (hl j).2⟩
  exact isStrip_strandGrid hr hb hb' (abs_sign_le hsign) (by norm_num) fun q hq _ h₂ ht ↦
    ⟨turn_ne_half (hsign _) h₂.le ht, (turn_mem_Ioo (abs_sign_le hsign _)
      (mem_box hr hb hb' (abs_sign_le hsign) hq).2.2.1 ht (abs_sign_le hsign _)).2.ne⟩

/-- The saddle and the further sheet left of the cut are admissible, and the further sheet alone
also while its levels move. -/
theorem isAdmissible_cutLeft (hM : ∀ p, LinearIndependent ℝ (M p)) (h : l = l')
    (hf : (∀ p, (υ p : ℝ) = 0) ∨ f 1 = none) :
    IsAdmissible r s M (strandGrid s τ υ l l' e) (kept s (-1 / 2) 4 f) := by
  have hb : ∀ j, (0 : Fin 3) ≤ l j ∧ l j ≤ 1 := fun j ↦ ⟨Fin.zero_le _, (hl j).1⟩
  have hb' : ∀ j, (0 : Fin 3) ≤ l' j ∧ l' j ≤ 1 := fun j ↦ ⟨Fin.zero_le _, (hl j).2⟩
  refine isAdmissible_kept hM hr (abs_sign_le hsign) (isStrip_cutLeft hr hsign hl)
    (fun q i hq _ _ j hj ↦ ?_) fun p i _ hi j ↦ ?_
  · subst h
    rw [(line_eq j).1, (line_eq j).2] at hj
    exact slopeY_ne_zero_of_line (l j) (abs_sign_le hsign _) (fun _ ↦ hsign _) hj
      (mem_box hr hb hb' (abs_sign_le hsign) hq).2.2.2
  · rcases hf with h0 | hf
    · exact zero_notMem_strandGrid (h0 p) j
    · obtain rfl : i = 1 := eq_of_mem_cutLine (by norm_num) hi.1
        (show s p * (0 : Fin 2 → ℝ) 1 ∈ cutLine (-1 / 2) 4 1 by norm_num [cutLine])
      exact (hi.2 hf).elim

end CutLeft

omit hsign

section Total

variable (hs : ∀ p, |s p| ≤ 1)
include hs

/-- Over any of the lines minus four and four do not occur. -/
theorem isStrip_total :
    IsStrip r s (strandGrid s τ υ l l' e) (ContinuousMap.const P 1) (-4) 4 := by
  have hb : ∀ j, (0 : Fin 3) ≤ l j ∧ l j ≤ 2 := fun j ↦ ⟨Fin.zero_le _, Fin.le_last _⟩
  have hb' : ∀ j, (0 : Fin 3) ≤ l' j ∧ l' j ≤ 2 := fun j ↦ ⟨Fin.zero_le _, Fin.le_last _⟩
  refine isStrip_strandGrid hr hb hb' hs (by norm_num) fun q hq _ _ ht ↦ ?_
  have h := turn_mem_Ioo (hs _) (mem_box hr hb hb' hs hq).2.2.1 ht (b := 1) (abs_one (α := ℝ)).le
  exact ⟨h.1.ne', h.2.ne⟩

/-- The whole member over lines of which that of the cut occurs only for signs is admissible. -/
theorem isAdmissible_total (hM : ∀ p, LinearIndependent ℝ (M p)) (h : l = l')
    (hcut : ∀ p j, l j = 1 → s p = 1 ∨ s p = -1) (hυ : ∀ p, (υ p : ℝ) = 0) :
    IsAdmissible r s M (strandGrid s τ υ l l' e) (kept (ContinuousMap.const P 1) (-4) 4 f) := by
  have hb : ∀ j, (0 : Fin 3) ≤ l j ∧ l j ≤ 2 := fun j ↦ ⟨Fin.zero_le _, Fin.le_last _⟩
  have hb' : ∀ j, (0 : Fin 3) ≤ l' j ∧ l' j ≤ 2 := fun j ↦ ⟨Fin.zero_le _, Fin.le_last _⟩
  refine isAdmissible_kept hM hr hs (isStrip_total hr hs) (fun q i hq _ _ j hj ↦ ?_)
    fun p i _ _ j ↦ zero_notMem_strandGrid (hυ p) j
  subst h
  rw [(line_eq j).1, (line_eq j).2] at hj
  exact slopeY_ne_zero_of_line (l j) (hs _) (hcut _ j) hj (mem_box hr hb hb' hs hq).2.2.2

end Total

section Correspondence

omit hr

/-- The sheets in the order of the height and in the turned order. -/
def turnBand : Fin 2 → Fin 3 → Fin 3 := ![id, Fin.rev]

/-- The sheets far to the left read in the turned heights. -/
theorem mem_cutLine_turn {j : Fin 2} {y : ℝ} {i : Fin 3}
    (h : y ∈ cutLine (-1 / 2) (1 / 2) i) :
    endSign j * y ∈ cutLine (-1 / 2) (1 / 2) (turnBand j i) := by
  fin_cases j
  · simpa [endSign, turnBand] using h
  · fin_cases i <;>
      simp [endSign, turnBand, cutLine, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
        at h ⊢ <;>
      first | linarith | exact ⟨by linarith, by linarith⟩

variable {j : Fin 2} {q : (Fin 2 → ℝ) × P} {i : Fin 3}

/-- Far to the left on the side of the sign the strands are the sheets. -/
theorem mem_band_strand_of_left (hs : s q.2 = endSign j) (hx : q.1 0 ≤ -1)
    (h₀ : 0 < time 1 1 (q.1 0) (s q.2 * q.1 1))
    (hq : q ∈ band (ContinuousMap.const P 1) (-1 / 2) (1 / 2) i) :
    q ∈ band s (-1 / 2) 0 (turnBand j i) := by
  have h := mem_cutLine_turn (j := j) (show q.1 1 ∈ cutLine (-1 / 2) (1 / 2) i by
    simpa [band] using hq)
  rw [← hs] at h
  show s q.2 * q.1 1 ∈ cutLine (-1 / 2) 0 (turnBand j i)
  generalize turnBand j i = i' at h ⊢
  fin_cases i'
  · exact h
  · refine ⟨h.1, lt_of_not_ge fun hy ↦ ?_⟩
    rcases hy.lt_or_eq with hy | hy
    · exact absurd h.2 (lt_asymm (half_lt_of_pos hx h₀ hy))
    · simp [← hy, time] at h₀
  · exact lt_trans (by norm_num : (0 : ℝ) < 1 / 2) h

/-- At the cut on the side of the sign the strands are the sheets. -/
theorem mem_band_strand_of_middle (hx : 1 / 8 ≤ q.1 0)
    (h₀ : 0 < time 1 1 (q.1 0) (s q.2 * q.1 1)) (hq : q ∈ band s (-1 / 2) (-1 / 20) i) :
    q ∈ band s (-1 / 2) 0 i := by
  change s q.2 * q.1 1 ∈ cutLine _ _ i at hq
  show s q.2 * q.1 1 ∈ cutLine _ _ i
  fin_cases i
  · exact hq
  · exact ⟨hq.1, lt_trans hq.2 (by norm_num)⟩
  · exact pos_of_twentieth_lt hx h₀ hq

/-- The sheets between minus one half and four are joined left of the cut. -/
theorem mem_band_cutLeft_of_turn {hi : ℝ} (hh : -1 / 2 ≤ hi) (h4 : s q.2 * q.1 1 < 4)
    (hq : q ∈ band s (-1 / 2) hi i) : q ∈ band s (-1 / 2) 4 (min i 1) := by
  change s q.2 * q.1 1 ∈ cutLine _ _ i at hq
  show s q.2 * q.1 1 ∈ cutLine _ _ (min i 1)
  fin_cases i
  · exact hq
  · exact ⟨hq.1, h4⟩
  · exact ⟨hh.trans_lt hq, h4⟩

/-- Left of the cut the sheets far to the left are the further sheet and the two of the saddle. -/
theorem mem_band_cutLeft_of_left (hs : s q.2 = endSign j) (h4 : s q.2 * q.1 1 < 4)
    (hq : q ∈ band (ContinuousMap.const P 1) (-1 / 2) (1 / 2) i) :
    q ∈ band s (-1 / 2) 4 (min (turnBand j i) 1) := by
  refine mem_band_cutLeft_of_turn (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) h4 ?_
  show s q.2 * q.1 1 ∈ cutLine (-1 / 2) (1 / 2) (turnBand j i)
  rw [hs]
  exact mem_cutLine_turn (by simpa [band] using hq)

/-- The sheets below minus one twentieth are joined right of the cut. -/
theorem mem_band_cutRight_of_middle (h4 : -4 < s q.2 * q.1 1)
    (hq : q ∈ band s (-1 / 2) (-1 / 20) i) : q ∈ band s (-4) (-1 / 20) (max i 1) := by
  change s q.2 * q.1 1 ∈ cutLine _ _ i at hq
  show s q.2 * q.1 1 ∈ cutLine _ _ (max i 1)
  fin_cases i
  · exact ⟨h4, lt_trans hq (by norm_num)⟩
  · exact ⟨h4, hq.2⟩
  · exact hq

/-- Far to the right the sheet is the last of the turned order. -/
theorem mem_band_cutRight_of_right (hs : s q.2 = 1 ∨ s q.2 = -1) (hx : 1 ≤ q.1 0)
    (ht : |time 1 (s q.2) (q.1 0) (q.1 1)| < 1 / 400) : q ∈ band s (-4) (-1 / 20) 2 :=
  twentieth_lt_of_one_le hx (abs_time_turn hs ▸ ht)

/-- Every point of the strip over the lines lies in the middle sheet between minus four and
four. -/
theorem mem_band_total (hs : |s q.2| ≤ 1) (hx : |q.1 0| ≤ 2)
    (ht : |time 1 (s q.2) (q.1 0) (q.1 1)| < 1 / 400) :
    q ∈ band (ContinuousMap.const P 1) (-4) 4 1 := by
  show (ContinuousMap.const P (1 : ℝ)) q.2 * q.1 1 ∈ Ioo (-4 : ℝ) 4
  exact turn_mem_Ioo hs hx ht (abs_one (α := ℝ)).le

end Correspondence

end CobordismLow.Sites.Exchange
