import Canon.CobordismGeneral.Generation.Proofs.Exports.ExchangeModels
import Canon.Lemmas.CobordismGeneral.Sites.ExchangeMiddle

/-!
# The rows of the exchange cut at zero

The three lower strips of the rows of the exchange with one more strip at zero between the middle
two refine the handles.  Over each of the strips which are not at zero the critical values along
the first variable are far from zero at the parameters `±1`; over the one at zero they stay on one
side of each window.

## Main definitions

* `CobordismGeneral.Exchange.cutRows`: the four strips.

## Main results

* `CobordismGeneral.Exchange.cutRows_bounds`: their bounds.
* `CobordismGeneral.Exchange.time_cutRow`: the critical values at the parameter one.
-/

open Set CobordismGeneral.Generation CobordismGeneral.Sites.ExchangePlane

noncomputable section

namespace CobordismGeneral.Exchange

/-- The strips below the middle row, of its lower side, at zero and of its upper side. -/
def cutRows : Strips :=
  .four ![-2, -(1 / 16), -(1 / 512), 1 / 32] ![-1, -(1 / 32), 1 / 512, 1 / 16]
    (fun y ↦ by fin_cases y <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)
    (Fin.monotone_iff_le_succ.2 fun y ↦ by fin_cases y <;> simp <;> norm_num)

/-- Their bounds. -/
theorem cutRows_bounds (y : ℕ) :
    -2 ≤ cutRows.lo y ∧ cutRows.hi y ≤ 1 / 16 ∧ (y = 0 → cutRows.hi y ≤ -1) ∧
      (y ≤ 2 → cutRows.hi y ≤ 1 / 512) ∧ (1 ≤ y → -(1 / 16) ≤ cutRows.lo y) ∧
      (2 ≤ y → -(1 / 512) ≤ cutRows.lo y) := by
  match y with
  | 0 => simp [cutRows, Strips.four]; norm_num
  | 1 => simp [cutRows, Strips.four]; norm_num
  | 2 => simp [cutRows, Strips.four]; norm_num
  | y + 3 =>
    simp only [cutRows, Strips.four, min_eq_right (show 3 ≤ y + 3 by omega)]
    simp; norm_num

/-- A point of a strip: below `-1`, or on a side of the middle row, or next to zero. -/
theorem mem_cutRows {y : ℕ} {b : ℝ} (hb : b ∈ Icc (cutRows.lo y) (cutRows.hi y)) :
    b ≤ -1 ∨ (1 / 32 ≤ |b| ∧ |b| ≤ 1 / 16) ∨ |b| ≤ 1 / 512 := by
  simp only [cutRows, Strips.four, mem_Icc] at hb
  match y with
  | 0 => norm_num at hb; exact Or.inl hb.2
  | 1 =>
    norm_num at hb
    refine Or.inr (Or.inl ?_)
    rw [abs_of_nonpos (by linarith [hb.2])]
    constructor <;> linarith [hb.1, hb.2]
  | 2 =>
    norm_num at hb
    exact Or.inr (Or.inr (abs_le.2 ⟨by linarith [hb.1], by linarith [hb.2]⟩))
  | y + 3 =>
    simp only [min_eq_right (show 3 ≤ y + 3 by omega)] at hb
    norm_num at hb
    refine Or.inr (Or.inl ?_)
    rw [abs_of_nonneg (by linarith [hb.1])]
    constructor <;> linarith [hb.1, hb.2]

/-- **Over every strip the critical values at the parameter one avoid the negative window.** -/
theorem time_cutRow {y : ℕ} {a b : ℝ} (hb : b ∈ Icc (cutRows.lo y) (cutRows.hi y))
    (h : slope 1 a b = 0) : -(1 / 20000) < time 1 a b ∨ time 1 a b < -(1 / 10000) := by
  rcases mem_cutRows hb with h' | ⟨h₁, h₂⟩ | h'
  · exact absurd h (slope_neg_of_le (by simp) h').ne
  · have := lt_abs_time_inner (Or.inl rfl) h₁ h₂ h
    rcases lt_abs.1 this with e | e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · exact Or.inl (lt_time_middle_critical zero_le_one (abs_le.1 h').2
      (Or.inr (abs_le.1 h').1) h)

end CobordismGeneral.Exchange

end
