/-
The steps of a word of steps and lunes.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneWord
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Real.Basic

/-!
# The steps of a lune word

A word of steps and lunes is read off as the sequence of the places where its steps on the outer
side begin, with a lune on the other side from the end of each step to the beginning of the next.

## Main results

* `BorderedFloer.CurveFloer.IsLuneWord.odd`: a word has an odd number of steps.
* `BorderedFloer.CurveFloer.IsLuneWord.exists_steps`: the steps of a word.
-/

namespace BorderedFloer.CurveFloer

variable {w : ℕ → ℝ}

/-- A word begins before it ends and has an odd number of steps. -/
theorem IsLuneWord.odd {up b : Bool} {i j : ℕ} (h : IsLuneWord w up b i j) :
    i < j ∧ Odd (j - i) := by
  simp only [Nat.odd_iff]
  induction h with
  | peak h => omega
  | side h => omega
  | consPeak h _ _ _ ih₁ ih₂ => omega
  | consSide h _ _ _ ih₁ ih₂ => omega

/-- The steps of a word from `i` to `j`: the step `r` begins at `a r`, a lune on the other side
runs from its end to the beginning of the next, and exactly one step is forward if the word has a
peak, none otherwise. -/
theorem IsLuneWord.exists_steps {up b : Bool} {i j : ℕ} (h : IsLuneWord w up b i j) :
    ∃ (n : ℕ) (a : ℕ → ℕ), a 0 = i ∧ a n + 1 = j ∧
      (∀ r < n, IsLuneWord w (!up) true (a r + 1) (a (r + 1)) ∧
        Forward w (!up) (a r + 1) (a (r + 1))) ∧
      if b then ∃ p ≤ n, Forward w up (a p) (a p + 1) ∧
        ∀ r ≤ n, r ≠ p → Forward w up (a r + 1) (a r)
      else ∀ r ≤ n, Forward w up (a r + 1) (a r) := by
  induction h with
  | @peak up i h =>
    exact ⟨0, fun _ => i, rfl, rfl, fun r hr => absurd hr r.not_lt_zero,
      ⟨0, le_rfl, h, fun r hr hne => absurd (Nat.le_zero.1 hr) hne⟩⟩
  | @side up i h =>
    exact ⟨0, fun _ => i, rfl, rfl, fun r hr => absurd hr r.not_lt_zero, fun _ _ => h⟩
  | @consPeak up i k j h child hchild _ _ ih =>
    obtain ⟨n, a, ha, hn, hc, hs⟩ := ih
    refine ⟨n + 1, fun r => if r = 0 then i else a (r - 1), rfl, by simpa using hn, fun r hr => ?_,
      ⟨0, Nat.zero_le _, h, fun r hr hne => ?_⟩⟩
    · rcases r with - | r
      · simpa [ha] using ⟨child, hchild⟩
      · simpa using hc r (Nat.lt_of_succ_lt_succ hr)
    · rcases r with - | r
      · exact absurd rfl hne
      · simpa using hs r (Nat.le_of_succ_le_succ hr)
  | @consSide up b i k j h child hchild _ _ ih =>
    obtain ⟨n, a, ha, hn, hc, hs⟩ := ih
    refine ⟨n + 1, fun r => if r = 0 then i else a (r - 1), rfl, by simpa using hn, fun r hr => ?_,
      ?_⟩
    · rcases r with - | r
      · simpa [ha] using ⟨child, hchild⟩
      · simpa using hc r (Nat.lt_of_succ_lt_succ hr)
    · cases b
      · rintro (- | r) hr
        · simpa using h
        · simpa using hs r (Nat.le_of_succ_le_succ hr)
      · obtain ⟨p, hp, hpk, hrest⟩ := hs
        refine ⟨p + 1, Nat.succ_le_succ hp, by simpa using hpk, ?_⟩
        rintro (- | r) hr hne
        · simpa using h
        · simpa using hrest r (Nat.le_of_succ_le_succ hr) (fun e => hne (by rw [e]))

end BorderedFloer.CurveFloer
