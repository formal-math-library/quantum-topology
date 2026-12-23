/-
The modified dimension at `r = 2` in closed form.
-/
import Canon.CGP.ModifiedDim
import Canon.Lemmas.CGP.QPow
import Canon.Lemmas.CGP.QPowTwo
import Canon.Lemmas.CGP.Scalars

/-!
# The modified dimension at `r = 2`

At `r = 2` the modified dimension of the unrolled quantum group of `sl(2)` is
`d(β) = -{1} / {β + 1} = 2i / {β - 1}`, where `{x} = i^x - i^{-x}`.  The lemmas here give it
around the points `β ± 1`, and say where `{β}` vanishes.
-/

namespace CGP

open Complex

/-- At `r = 2`, `d(β + 1) = 2i / (i^β - i^{-β})`. -/
theorem modifiedDim_two_add_one (β : ℂ) :
    modifiedDim 2 (β + 1) = 2 * I / (qPow 2 β - qPow 2 (-β)) := by
  have h1 : qBrace 2 ((1 : ℕ) : ℂ) = 2 * I := by
    unfold qBrace
    rw [Nat.cast_one, qPow_two_one_eq_I, qPow_two_neg_one_eq_neg_I]
    ring
  have h2 : qBrace 2 (β + 1 + ((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) = -(qPow 2 β - qPow 2 (-β)) := by
    have e : β + 1 + ((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ) = β + ((2 : ℕ) : ℂ) := by push_cast; ring
    rw [e, qBrace_add_cast_self β two_ne_zero]
    rfl
  unfold modifiedDim
  have e1 : (2 - 1 : ℕ) = 1 := rfl
  rw [e1, Finset.Icc_self, Finset.prod_singleton, pow_one, h1, h2, div_neg]
  ring

/-- At `r = 2`, `d(β - 1) = -2i / (i^β - i^{-β})`. -/
theorem modifiedDim_two_sub_one (β : ℂ) :
    modifiedDim 2 (β - 1) = -(2 * I / (qPow 2 β - qPow 2 (-β))) := by
  have h := modifiedDim_two_add_one (β - 2)
  rw [show β - 2 + 1 = β - 1 by ring] at h
  have e1 : qPow 2 (β - 2) = -qPow 2 β := by
    have := qPow_add_cast_self (r := 2) (β - 2) two_ne_zero
    rw [show β - 2 + ((2 : ℕ) : ℂ) = β by push_cast; ring] at this
    rw [this, neg_neg]
  have e2 : qPow 2 (-(β - 2)) = -qPow 2 (-β) := by
    have := qPow_add_cast_self (r := 2) (-β) two_ne_zero
    rw [show -β + ((2 : ℕ) : ℂ) = -(β - 2) by push_cast; ring] at this
    exact this
  rw [h, e1, e2, ← neg_sub', div_neg]

/-- At `r = 2` the symbol `{α} = i^α - i^{-α}` vanishes exactly at the even integers. -/
theorem qPow_two_sub_qPow_two_neg_eq_zero_iff (α : ℂ) :
    qPow 2 α - qPow 2 (-α) = 0 ↔ ∃ k : ℤ, α = 2 * k := by
  have h := QBrace.eq_zero_iff (r := 2) two_ne_zero α
  unfold qBrace at h
  rw [h]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; push_cast; ring⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; push_cast; ring⟩

end CGP
