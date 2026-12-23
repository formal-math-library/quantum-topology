import Canon.Lemmas.CobordismLow.Sites.ExchangeStrip

/-!
# The lines and levels of the strands of a saddle passing a cusp

For a sign the last time and the slope are those of sign one, turned round with the height.  The
lemmas of the strip are restated for a sign, along the three lines of the strands.

## Main definitions

* `CobordismLow.Sites.Exchange.lineLo`, `lineHi`: the ends of the three lines.
* `CobordismLow.Sites.Exchange.cutLine`: the three parts of the line cut at two heights.

## Main results

* `CobordismLow.Sites.Exchange.slopeY_ne_zero_of_line`: no fold lies over the lines.
-/

open Set

noncomputable section

namespace CobordismLow.Sites.Exchange

/-- The left ends of the lines: far to the left, at the cut, far to the right. -/
def lineLo : Fin 3 → ℝ := ![-2, 1 / 8, 1]

/-- The right ends of the lines. -/
def lineHi : Fin 3 → ℝ := ![-1, 1 / 6, 2]

/-- The lines are ordered and lie between minus two and two. -/
theorem monotone_lines : Monotone lineLo ∧ Monotone lineHi ∧
    ∀ a, lineLo a < lineHi a ∧ -2 ≤ lineLo a ∧ lineHi a ≤ 2 := by
  refine ⟨Fin.monotone_iff_le_succ.2 fun i ↦ ?_, Fin.monotone_iff_le_succ.2 fun i ↦ ?_, fun a ↦ ?_⟩
  · fin_cases i <;> norm_num [lineLo, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · fin_cases i <;> norm_num [lineHi, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · fin_cases a <;> norm_num [lineLo, lineHi]

/-- The line cut at two heights. -/
def cutLine (lo hi : ℝ) : Fin 3 → Set ℝ := ![Iio lo, Ioo lo hi, Ioi hi]

/-- The parts of the cut line are open. -/
theorem isOpen_cutLine (lo hi : ℝ) (i : Fin 3) : IsOpen (cutLine lo hi i) := by
  fin_cases i
  exacts [isOpen_Iio, isOpen_Ioo, isOpen_Ioi]

/-- The parts of the cut line are disjoint. -/
theorem eq_of_mem_cutLine {lo hi u : ℝ} (h : lo ≤ hi) {i i' : Fin 3} (hi₁ : u ∈ cutLine lo hi i)
    (hi₂ : u ∈ cutLine lo hi i') : i = i' := by
  fin_cases i <;> fin_cases i' <;> simp [cutLine] at hi₁ hi₂ ⊢ <;> linarith

/-- A height other than the two lies in one of the parts. -/
theorem exists_mem_cutLine {lo hi u : ℝ} (h₁ : u ≠ lo) (h₂ : u ≠ hi) :
    ∃ i, u ∈ cutLine lo hi i := by
  rcases h₁.lt_or_gt with h | h
  · exact ⟨0, h⟩
  rcases h₂.lt_or_gt with h' | h'
  exacts [⟨1, h, h'⟩, ⟨2, h'⟩]

/-- A height in the closure of a part and other than the two heights is in the part. -/
theorem mem_cutLine_of_closure {lo hi u : ℝ} (h₁ : u ≠ lo) (h₂ : u ≠ hi) {i : Fin 3}
    (hu : u ∈ closure (cutLine lo hi i)) : u ∈ cutLine lo hi i := by
  fin_cases i
  · exact lt_of_le_of_ne (closure_minimal Iio_subset_Iic_self isClosed_Iic hu) h₁
  · obtain ⟨h, h'⟩ := closure_minimal Ioo_subset_Icc_self isClosed_Icc hu
    exact ⟨lt_of_le_of_ne h h₁.symm, lt_of_le_of_ne h' h₂⟩
  · exact lt_of_le_of_ne (closure_minimal Ioi_subset_Ici_self isClosed_Ici hu) h₂.symm

variable {e x y : ℝ}

/-- For a sign the last time at the turned height is the last time, turned. -/
theorem time_turn (he : e = 1 ∨ e = -1) : time 1 1 x (e * y) = e * time 1 e x y := by
  rw [time_eq_mul (s := e) he]
  rcases he with rfl | rfl <;> ring

/-- The turned height has the absolute value of the last time. -/
theorem abs_time_turn (he : e = 1 ∨ e = -1) : |time 1 1 x (e * y)| = |time 1 e x y| := by
  rw [time_turn he, abs_mul]
  rcases he with rfl | rfl <;> simp

/-- No fold point in the strip lies over one of the lines. -/
theorem slopeY_ne_zero_of_line (a : Fin 3) (he : |e| ≤ 1) (ha : a = 1 → e = 1 ∨ e = -1)
    (hx : x ∈ Icc (lineLo a) (lineHi a)) (ht : |time 1 e x y| < 1 / 400) :
    slopeY 1 e x y ≠ 0 := by
  fin_cases a
  · exact slopeY_ne_zero_of_le_neg_one he hx.2 ht
  · rw [slopeY_eq (ha rfl)]
    exact slopeY_ne_zero_of_mem_cut hx.1 hx.2 (abs_time_turn (ha rfl) ▸ ht)
  · exact slopeY_ne_zero_of_one_le he hx.1

/-- The turned heights avoid minus one half up to the cut. -/
theorem turn_ne_half (he : e = 1 ∨ e = -1) (hx : x ≤ 1 / 6) (ht : |time 1 e x y| < 1 / 400) :
    e * y ≠ -1 / 2 := fun h ↦ by
  rw [← abs_time_turn he, h] at ht
  exact absurd ((le_abs_self _).trans_lt ht) (not_lt.2 (separator le_rfl hx))

/-- The turned heights avoid minus one twentieth from the cut on. -/
theorem turn_ne_twentieth (he : e = 1 ∨ e = -1) (hx : 1 / 8 ≤ x)
    (ht : |time 1 e x y| < 1 / 400) : e * y ≠ -1 / 20 := fun h ↦ by
  rw [← abs_time_turn he, h] at ht
  linarith [(abs_lt.1 ht).1, time_le_of_twentieth hx]

/-- In the strip over the lines the turned heights stay between minus four and four. -/
theorem turn_mem_Ioo (he : |e| ≤ 1) (hx : |x| ≤ 2) (ht : |time 1 e x y| < 1 / 400) {b : ℝ}
    (hb : |b| ≤ 1) : b * y ∈ Ioo (-4 : ℝ) 4 := by
  have h := abs_le_three he hx ht
  have hby : |b * y| ≤ 3 := by
    rw [abs_mul]
    calc |b| * |y| ≤ 1 * 3 := mul_le_mul hb h (abs_nonneg y) zero_le_one
      _ = 3 := one_mul _
  obtain ⟨h₁, h₂⟩ := abs_le.1 hby
  exact ⟨by linarith, by linarith⟩

end CobordismLow.Sites.Exchange
