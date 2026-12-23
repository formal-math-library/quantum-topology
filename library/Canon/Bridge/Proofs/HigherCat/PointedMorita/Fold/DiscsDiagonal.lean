import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsThirds

/-!
# Diagonal configurations obey the rule of thirds

Cells carry, besides their column, a second number which grows with the row up to the middle
third and decreases from there on. The points whose first coordinate is the difference of the two
numbers and whose second is their sum, shifted below the axis in the lower third, mirrored in the
upper and zero in the middle one, obey the rule of thirds.

## Main results

* `Canon.LittleDiscs.ThirdsGrid.rules_of_diagonal`
-/

open CategoryTheory

namespace Canon.LittleDiscs.ThirdsGrid

variable {A B : ThirdsGrid}

/-- Diagonal configurations obey the rule of thirds. -/
theorem rules_of_diagonal (f : A ⟶ B) (j : Fin A.card → ℕ) {δ r : ℝ} {N : ℕ} (hr : 0 ≤ r)
    (hrδ : 2 * r ≤ δ) (hN : ∀ q, A.x q + j q + 1 ≤ N)
    (hL : ∀ q q', A.third q ≤ 1 → A.third q' ≤ 1 → A.y q' ≤ A.y q → j q' ≤ j q)
    (hU : ∀ q q', 1 ≤ A.third q → 1 ≤ A.third q' → A.y q ≤ A.y q' → j q' ≤ j q)
    (hL' : ∀ q q', A.third q = 0 → A.third q' = 0 → A.y q < A.y q' → j q < j q')
    (hU' : ∀ q q', A.third q = 2 → A.third q' = 2 → A.y q < A.y q' → j q' < j q)
    (c : Fin A.card → EuclideanSpace ℝ (Fin 2))
    (h₀ : ∀ q, c q 0 = δ * ((A.x q : ℝ) - j q))
    (hlow : ∀ q, A.third q = 0 → c q 1 = δ * ((A.x q : ℝ) + j q - N))
    (hmid : ∀ q, A.third q = 1 → c q 1 = 0)
    (hup : ∀ q, A.third q = 2 → c q 1 = δ * ((N : ℝ) - A.x q - j q)) : Rules f c r := by
  have hδ : 0 ≤ δ := le_trans (by linarith) hrδ
  have le' : ∀ {a b : ℝ}, a ≤ b → δ * a ≤ δ * b := fun h ↦ mul_le_mul_of_nonneg_left h hδ
  have lt' : ∀ {a b : ℝ}, a + 1 ≤ b → δ * a + 2 * r ≤ δ * b := fun h ↦ by nlinarith
  have hN' : ∀ q, (A.x q : ℝ) + j q + 1 ≤ N := fun q ↦ by exact_mod_cast hN q
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q q' _ _ _ _ _ hr'
    rw [h₀, h₀]
    have hx : (A.x q : ℝ) ≤ A.x q' := by exact_mod_cast hr'.1
    have hj : (j q' : ℝ) ≤ j q := by
      rcases hr'.2 with ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact_mod_cast hL q q' a b c
      · exact_mod_cast hU q q' a b c
    refine ⟨le' (by linarith), fun hlt ↦ lt' ?_⟩
    have : (A.x q : ℝ) + 1 ≤ A.x q' := by exact_mod_cast hlt
    linarith
  · intro q q' _ _ _ _ _ hlt
    have := A.third_le_two q'
    have a := hN' q
    have b := hN' q'
    have h₁ : A.third q = 0 ∨ A.third q = 1 := by omega
    rcases h₁ with h₁ | h₁
    · have key : c q 1 + 2 * r ≤ 0 := by
        rw [hlow q h₁, ← mul_zero δ]
        exact lt' (by linarith)
      have h₂ : A.third q' = 1 ∨ A.third q' = 2 := by omega
      rcases h₂ with h₂ | h₂
      · rw [hmid q' h₂]
        exact key
      · rw [hup q' h₂]
        exact key.trans (mul_nonneg hδ (by linarith))
    · rw [hmid q h₁, hup q' (by omega), ← mul_zero δ]
      exact lt' (by linarith)
  · intro q q' _ _ _ _ e e'
    rw [hmid q e, hmid q' e']
  · intro q q' _ _ _ _ _ hc
    rcases hc.2 with ⟨a, b, hx⟩ | ⟨a, b, hx⟩
    · rw [hlow q a, hlow q' b]
      have hx' : (A.x q : ℝ) ≤ A.x q' := by exact_mod_cast hx
      have hj : (j q : ℝ) ≤ j q' := by exact_mod_cast hL q' q (by omega) (by omega) hc.1
      refine ⟨le' (by linarith), fun hlt ↦ lt' ?_⟩
      have : (j q : ℝ) + 1 ≤ j q' := by exact_mod_cast hL' q q' a b hlt
      linarith
    · rw [hup q a, hup q' b]
      have hx' : (A.x q' : ℝ) ≤ A.x q := by exact_mod_cast hx
      have hj : (j q' : ℝ) ≤ j q := by exact_mod_cast hU q q' (by omega) (by omega) hc.1
      refine ⟨le' (by linarith), fun hlt ↦ lt' ?_⟩
      have : (j q' : ℝ) + 1 ≤ j q := by exact_mod_cast hU' q q' a b hlt
      linarith

end Canon.LittleDiscs.ThirdsGrid
