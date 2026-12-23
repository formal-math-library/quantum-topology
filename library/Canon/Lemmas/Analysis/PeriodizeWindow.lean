/-
A jointly smooth family of functions of the line that vanish outside a window shorter than the
period, made periodic.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Round

/-!
# Making a family supported in a window periodic

Let `B₀ τ s` be a jointly smooth family of functions of `s` that vanish at distance at least
`r < π` from a point `s₀`.  Then `B τ s = B₀ τ (s - 2πk)`, where `k` is the integer nearest to
`(s - s₀) / 2π`, is a jointly smooth family of `2π`-periodic functions, and it coincides with
`B₀` over the period `[s₀ - π, s₀ + π]` around the window.  The new family is smooth because
near every point it is a single translate of the old one: the translate by `2πm` of the point
lies at distance less than `2π - r` from `s₀` for the integer `m` nearest to it, and on this
open set the translates by `2πk` and by `2πm` give the same value, either because `k = m` or
because both translates lie outside the window.

## Main results

* `Analysis.exists_periodic_eq_window`: the statement.
-/

open scoped ContDiff

namespace Analysis

/-- The translate of `s` by the multiple of `2π` given by the integer nearest to
`(s - s₀) / 2π` lies at distance at most `π` from `s₀`. -/
theorem abs_sub_two_pi_mul_round_sub_le (s s₀ : ℝ) :
    |s - 2 * Real.pi * round ((s - s₀) / (2 * Real.pi)) - s₀| ≤ Real.pi := by
  have hpi := Real.pi_pos
  have h := abs_sub_round ((s - s₀) / (2 * Real.pi))
  have e : s - 2 * Real.pi * round ((s - s₀) / (2 * Real.pi)) - s₀ =
      2 * Real.pi * ((s - s₀) / (2 * Real.pi) - round ((s - s₀) / (2 * Real.pi))) := by
    field_simp
    exact sub_right_comm _ _ _
  rw [e, abs_mul, abs_of_pos (by positivity)]
  nlinarith [abs_nonneg ((s - s₀) / (2 * Real.pi) - round ((s - s₀) / (2 * Real.pi)))]

/-- A function that vanishes at distance at least `r < π` from `s₀` takes the same value at the
translate of `s` by `2π` times the integer nearest to `(s - s₀) / 2π` and at its translate by
`2πm`, if the latter lies at distance less than `2π - r` from `s₀`. -/
theorem apply_sub_two_pi_mul_round_eq {E : Type*} [Zero E] {f : ℝ → E} {s₀ r : ℝ}
    (hr : r < Real.pi) (h0 : ∀ s, r ≤ |s - s₀| → f s = 0) {s : ℝ} {m : ℤ}
    (hs : |s - 2 * Real.pi * m - s₀| < 2 * Real.pi - r) :
    f (s - 2 * Real.pi * round ((s - s₀) / (2 * Real.pi))) = f (s - 2 * Real.pi * m) := by
  have hk := abs_sub_two_pi_mul_round_sub_le s s₀
  generalize round ((s - s₀) / (2 * Real.pi)) = k at hk ⊢
  rcases eq_or_ne k m with h | h
  · rw [h]
  · have hpi := Real.pi_pos
    have h1 : (1 : ℝ) ≤ |(k : ℝ) - m| := by
      have : (1 : ℤ) ≤ |k - m| := Int.one_le_abs (sub_ne_zero.2 h)
      exact_mod_cast this
    have e : (s - 2 * Real.pi * m - s₀) - (s - 2 * Real.pi * k - s₀) =
        2 * Real.pi * ((k : ℝ) - m) := by ring
    have h2 : 2 * Real.pi ≤ |(s - 2 * Real.pi * m - s₀) - (s - 2 * Real.pi * k - s₀)| := by
      rw [e, abs_mul, abs_of_pos (by positivity)]
      exact le_mul_of_one_le_right (mul_nonneg zero_le_two hpi.le) h1
    have h3 := abs_sub (s - 2 * Real.pi * m - s₀) (s - 2 * Real.pi * k - s₀)
    rw [h0 _ (by linarith), h0 _ (by linarith)]

/-- A jointly smooth family of functions of the line that vanish outside a window shorter than
the period can be made periodic: there is a jointly smooth family of `2π`-periodic functions
that coincides with it over the period around the window. -/
theorem exists_periodic_eq_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B₀ : ℝ → ℝ → E} (hB : ContDiff ℝ ∞ fun p : ℝ × ℝ => B₀ p.1 p.2) {s₀ r : ℝ}
    (hr : r < Real.pi) (h0 : ∀ τ s, r ≤ |s - s₀| → B₀ τ s = 0) :
    ∃ B : ℝ → ℝ → E, (ContDiff ℝ ∞ fun p : ℝ × ℝ => B p.1 p.2) ∧
      (∀ τ, Function.Periodic (B τ) (2 * Real.pi)) ∧
      ∀ τ s, |s - s₀| ≤ Real.pi → B τ s = B₀ τ s := by
  have hpi := Real.pi_pos
  refine ⟨fun τ s => B₀ τ (s - 2 * Real.pi * round ((s - s₀) / (2 * Real.pi))), ?_,
    fun τ s => ?_, fun τ s hs => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    rintro ⟨τ₁, s₁⟩
    have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
        B₀ p.1 (p.2 - 2 * Real.pi * round ((s₁ - s₀) / (2 * Real.pi))) :=
      hB.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : ℝ × ℝ |
        |p.2 - 2 * Real.pi * round ((s₁ - s₀) / (2 * Real.pi)) - s₀| < 2 * Real.pi - r} :=
      isOpen_lt (by fun_prop) continuous_const
    have hmem : ((τ₁, s₁) : ℝ × ℝ) ∈ {p : ℝ × ℝ |
        |p.2 - 2 * Real.pi * round ((s₁ - s₀) / (2 * Real.pi)) - s₀| < 2 * Real.pi - r} :=
      (abs_sub_two_pi_mul_round_sub_le s₁ s₀).trans_lt (by linarith)
    filter_upwards [hopen.mem_nhds hmem] with p hp
    exact apply_sub_two_pi_mul_round_eq hr (h0 p.1) hp
  · have e : (s + 2 * Real.pi - s₀) / (2 * Real.pi) = (s - s₀) / (2 * Real.pi) + 1 := by
      field_simp
      exact add_sub_right_comm _ _ _
    show B₀ τ (s + 2 * Real.pi - 2 * Real.pi * round ((s + 2 * Real.pi - s₀) / (2 * Real.pi))) =
      B₀ τ (s - 2 * Real.pi * round ((s - s₀) / (2 * Real.pi)))
    rw [e, round_add_one]
    congr 1
    push_cast
    ring
  · have h := apply_sub_two_pi_mul_round_eq (m := 0) hr (h0 τ) (s := s)
      (by simpa using hs.trans_lt (by linarith))
    simpa using h

end Analysis
