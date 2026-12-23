import Canon.Lemmas.Checks.BrieskornSign

/-!
# The periodic sign of a minimal model by cases

Hikami and Kirillov give the function `χ_{2st}^{(a, b)}` by a table: it is `1` at the two classes
`± (a t - b s)` modulo `2st`, `-1` at the two classes `± (a t + b s)` and `0` elsewhere. For coprime
`s` and `t` and a label in the range the four classes are different, so the sum of signs
`QuantumModular.minimalModelSign` is this function.
-/

namespace Checks.MinimalModelSign

open QuantumModular

variable {s t a b : ℕ}

/-- The four classes are different. -/
theorem eq_of_modEq (hst : s.Coprime t) (ha : 0 < a ∧ a < s) (hb : 0 < b ∧ b < t)
    {e e' : ℤˣ × ℤˣ} (h : e.1 * (a * t : ℕ) + e.2 * (b * s : ℕ) ≡
      e'.1 * (a * t : ℕ) + e'.2 * (b * s : ℕ) [ZMOD 2 * s * t]) : e = e' := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  obtain ⟨x, hx⟩ := BrieskornSign.exists_sub_eq e.1 e'.1
  obtain ⟨y, hy⟩ := BrieskornSign.exists_sub_eq e.2 e'.2
  refine Prod.ext (BrieskornSign.eq_of_mul_eq hst ha (t * k - y * b) ?_)
    (BrieskornSign.eq_of_mul_eq hst.symm hb (s * k - x * a) ?_)
  · push_cast at hk
    linear_combination hk - b * s * hy
  · push_cast at hk
    linear_combination hk - a * t * hx

/-- **The table of Hikami and Kirillov.** -/
theorem minimalModelSign_eq (hst : s.Coprime t) (ha : 0 < a ∧ a < s) (hb : 0 < b ∧ b < t)
    (n : ℤ) : minimalModelSign s t a b n =
      if n ≡ a * t - b * s [ZMOD 2 * s * t] ∨ n ≡ -(a * t - b * s) [ZMOD 2 * s * t] then 1
      else if n ≡ a * t + b * s [ZMOD 2 * s * t] ∨ n ≡ -(a * t + b * s) [ZMOD 2 * s * t] then -1
      else 0 := by
  have key (e : ℤˣ × ℤˣ) (h : n ≡ e.1 * (a * t : ℕ) + e.2 * (b * s : ℕ) [ZMOD 2 * s * t]) :
      minimalModelSign s t a b n = -((e.1 * e.2 : ℤˣ) : ℤ) :=
    (Finset.sum_eq_single_of_mem e (Finset.mem_univ _) fun e' _ he =>
      if_neg fun h' => he (eq_of_modEq hst ha hb (h'.symm.trans h))).trans (if_pos h)
  split_ifs with h h'
  · rcases h with h | h
    · exact key (1, -1) (by simpa [sub_eq_add_neg] using h)
    · exact key (-1, 1) (by simpa [sub_eq_add_neg, add_comm] using h)
  · rcases h' with h | h
    · exact key (1, 1) (by simpa using h)
    · exact key (-1, -1) (by simpa [add_comm] using h)
  · refine Finset.sum_eq_zero fun e _ => if_neg fun he => ?_
    rcases Int.units_eq_one_or e.1 with h₁ | h₁ <;> rcases Int.units_eq_one_or e.2 with h₂ | h₂ <;>
      rw [h₁, h₂] at he
    · exact h' (.inl (by simpa using he))
    · exact h (.inl (by simpa [sub_eq_add_neg] using he))
    · exact h (.inr (by simpa [sub_eq_add_neg, add_comm] using he))
    · exact h' (.inr (by simpa [add_comm] using he))

end Checks.MinimalModelSign
