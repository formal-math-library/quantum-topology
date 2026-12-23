/-
Properties of numbers that hold along all slow sequences.
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Slow sequences

## Main result

* `Filter.eventually_eventually_of_slow`: a property that holds eventually along every slow sequence
  holds eventually at all large values.
-/

namespace Filter

/-- **Slow sequences.** A property that holds eventually along every slow sequence holds eventually
at all large values. -/
theorem eventually_eventually_of_slow {P : ℕ → ℝ → Prop} {B : ℕ → ℝ} (hB : Tendsto B atTop atTop)
    (h : ∀ b : ℕ → ℝ, Tendsto b atTop atTop → (∀ n, b n ≤ B n) → ∀ᶠ n in atTop, P n (b n)) :
    ∀ᶠ s in atTop, ∀ᶠ n in atTop, P n s := by
  by_contra h1
  have h2 (k : ℕ) : ∃ᶠ n in atTop, ∃ s : ℝ, k ≤ s ∧ s ≤ B n ∧ ¬P n s := by
    obtain ⟨s, hs, h3⟩ :=
      ((not_eventually.1 h1).and_eventually (eventually_ge_atTop (k : ℝ))).exists
    exact ((not_eventually.1 hs).and_eventually (hB.eventually_ge_atTop s)).mono
      fun n hn => ⟨s, h3, hn.2, hn.1⟩
  obtain ⟨φ, hφ, h3⟩ := extraction_forall_of_frequently h2
  choose s hs1 hs2 hs3 using h3
  have h4 : Tendsto (Function.extend φ s B) atTop atTop := by
    refine tendsto_atTop.2 fun A => ?_
    obtain ⟨N, hN⟩ := exists_nat_ge A
    filter_upwards [hB.eventually_ge_atTop A, eventually_ge_atTop (φ N)] with n h4 h5
    by_cases h6 : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := h6
      rw [hφ.injective.extend_apply]
      exact hN.trans ((Nat.cast_le.2 (hφ.le_iff_le.1 h5)).trans (hs1 k))
    · rwa [Function.extend_apply' _ _ _ h6]
  have h5 := h _ h4 fun n => by
    by_cases h6 : ∃ k, φ k = n
    · obtain ⟨k, rfl⟩ := h6
      rw [hφ.injective.extend_apply]
      exact hs2 k
    · rw [Function.extend_apply' _ _ _ h6]
  obtain ⟨k, hk⟩ := (hφ.tendsto_atTop.eventually h5).exists
  rw [hφ.injective.extend_apply] at hk
  exact hs3 k hk

end Filter
