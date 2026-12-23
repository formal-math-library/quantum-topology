/-
How fast long rectangles tell better.
-/
import Canon.Lemmas.FerromagneticPoint.Rectangles

/-!
# How fast long rectangles tell better

If one rectangle twice as long as high tells its left side from its right side well enough, then the
errors of long rectangles decrease faster than the squares of their heights grow.

## Main results

* `AdditionalLemmas.RandomBond.exists_rectTells_sq`: the errors of long rectangles.
-/

namespace AdditionalLemmas.RandomBond

open ComparisonTheorems.RandomBond

/-- **The errors of long rectangles** decrease faster than the squares of their heights grow. -/
theorem exists_rectTells_sq {q : ℝ} {b : ℕ} (hq : 0 < q ∧ q < 1) (hb : 1 ≤ b)
    (h : ∀ (L : ℕ) [NeZero L], 2 * b + 2 ≤ L → RectTells L q (2 * b) b (1 / 4000)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ N, ∀ n ≥ N, ∀ (L : ℕ) [NeZero L] (a : ℕ), a ≤ 16 * n → a + 2 ≤ L →
      2 * n + 2 ≤ L → RectTells L q a n (δ / n ^ 2) := by
  obtain ⟨ε, hε, hε₁, hε₂⟩ : ∃ ε > 0, ε ≤ 1 ∧ 2064 * ε ≤ δ :=
    ⟨min 1 (δ / 2064), by positivity, min_le_left _ _, by linarith [min_le_right 1 (δ / 2064)]⟩
  obtain ⟨N, hN⟩ := exists_rectTells hq hb h hε
  refine ⟨4 * N + 16, fun n hn L _ a ha hL hL' => ?_⟩
  obtain ⟨m, hm, hm'⟩ : ∃ m, 3 * m + 2 ≤ n ∧ n ≤ 4 * m := ⟨(n - 2) / 3, by omega, by omega⟩
  have h₁ := ((hN m (by omega) L (2 * n) (by omega) hL' (by omega)).triple hq hL'
    (by omega)).higher hm
  refine (h₁.lengthen hq (by omega) hL' (by positivity) 14 ha hL).mono ?_
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hm₀ : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have h₂ : (n : ℝ) ≤ 4 * m := by exact_mod_cast hm'
  have h₃ : (n : ℝ) ^ 2 ≤ 16 * m ^ 2 := by nlinarith
  have h₄ : ε ^ 2 ≤ ε := by nlinarith
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc (3 * (14 : ℕ) + 1) * (3 * (ε ^ 2 / m ^ 2)) * (n : ℝ) ^ 2
      ≤ (3 * (14 : ℕ) + 1) * (3 * (ε ^ 2 / m ^ 2)) * (16 * m ^ 2) :=
        mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ = 2064 * ε ^ 2 := by
        push_cast
        field_simp
        ring
    _ ≤ δ := by linarith

end AdditionalLemmas.RandomBond
