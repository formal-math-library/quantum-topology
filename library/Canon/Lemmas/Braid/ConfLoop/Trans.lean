/-
Concatenation of homotopies of loops of configurations.
-/
import Canon.Lemmas.Braid.ConfLoop

/-!
# Homotopies of loops of configurations can be concatenated

Two homotopies of loops of configurations, the first ending where the second starts, are joined
to one homotopy: the first is run during the first third of the time, the second during the last
third, and in between the family rests, so that the joined family is smooth.

## Main results

* `Braid.ConfHomotopic.trans`: homotopy of loops of configurations is transitive.
-/

open scoped ContDiff

namespace Braid

variable {A : Type*}

/-- Two smooth families that agree at the end of the first and the start of the second are
glued to a smooth family: the first is run for the parameters up to `1 / 3`, the second from
`2 / 3` on. -/
theorem contDiff_glue_families {F F' : ℝ → A → ℝ → ℝ}
    (hF : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 a p.2)
    (hF' : ∀ a, ContDiff ℝ ∞ fun p : ℝ × ℝ => F' p.1 a p.2) (h : F 1 = F' 0) (a : A) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      (if p.1 ≤ 1 / 2 then F (Real.smoothTransition (3 * p.1))
        else F' (Real.smoothTransition (3 * p.1 - 2))) a p.2 := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  rcases lt_or_ge p₀.1 (2 / 3) with h0 | h0
  · have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => F (Real.smoothTransition (3 * p.1)) a p.2 :=
      (hF a).comp ((Real.smoothTransition.contDiff.comp
        (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : ℝ × ℝ | p.1 < 2 / 3} := isOpen_lt continuous_fst continuous_const
    filter_upwards [hopen.mem_nhds h0] with p hp
    have hp' : p.1 < 2 / 3 := hp
    by_cases hle : p.1 ≤ 1 / 2
    · simp only [if_pos hle]
    · rw [not_le] at hle
      simp only [if_neg (not_le.2 hle)]
      rw [Real.smoothTransition.zero_of_nonpos (show 3 * p.1 - 2 ≤ 0 by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * p.1 by linarith), h]
  · have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => F' (Real.smoothTransition (3 * p.1 - 2)) a p.2 :=
      (hF' a).comp ((Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_fst).sub contDiff_const)).prodMk contDiff_snd)
    refine hsm.contDiffAt.congr_of_eventuallyEq ?_
    have hopen : IsOpen {p : ℝ × ℝ | 1 / 3 < p.1} := isOpen_lt continuous_const continuous_fst
    have h1 : (1 / 3 : ℝ) < p₀.1 := lt_of_lt_of_le (by norm_num) h0
    filter_upwards [hopen.mem_nhds h1] with p hp
    have hp' : 1 / 3 < p.1 := hp
    by_cases hle : p.1 ≤ 1 / 2
    · simp only [if_pos hle]
      rw [Real.smoothTransition.zero_of_nonpos (show 3 * p.1 - 2 ≤ 0 by linarith),
        Real.smoothTransition.one_of_one_le (show 1 ≤ 3 * p.1 by linarith), h]
    · simp only [if_neg hle]

/-- **Homotopy of loops of configurations is transitive.** -/
theorem ConfHomotopic.trans {π : Equiv.Perm A} {r z r' z' r'' z'' : A → ℝ → ℝ}
    (h : ConfHomotopic π r z r' z') (h' : ConfHomotopic π r' z' r'' z'') :
    ConfHomotopic π r z r'' z'' := by
  obtain ⟨R, Z, hR, hZ, h1, rfl, rfl, hR1, hZ1⟩ := h
  obtain ⟨R', Z', hR', hZ', h1', hR0', hZ0', rfl, rfl⟩ := h'
  refine ⟨fun u => if u ≤ 1 / 2 then R (Real.smoothTransition (3 * u))
      else R' (Real.smoothTransition (3 * u - 2)),
    fun u => if u ≤ 1 / 2 then Z (Real.smoothTransition (3 * u))
      else Z' (Real.smoothTransition (3 * u - 2)),
    contDiff_glue_families hR hR' (hR1.trans hR0'.symm),
    contDiff_glue_families hZ hZ' (hZ1.trans hZ0'.symm), ?_, ?_, ?_, ?_, ?_⟩
  · intro u _
    by_cases hle : u ≤ 1 / 2
    · simp only [if_pos hle]
      exact h1 _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    · simp only [if_neg hle]
      exact h1' _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · beta_reduce
    rw [if_pos (by norm_num), Real.smoothTransition.zero_of_nonpos (by norm_num)]
  · beta_reduce
    rw [if_pos (by norm_num), Real.smoothTransition.zero_of_nonpos (by norm_num)]
  · beta_reduce
    rw [if_neg (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]
  · beta_reduce
    rw [if_neg (by norm_num), Real.smoothTransition.one_of_one_le (by norm_num)]

end Braid
