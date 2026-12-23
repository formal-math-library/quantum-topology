import Canon.Algebra.Vertex.Virasoro.Character

open Complex
open scoped Real UpperHalfPlane

noncomputable section

namespace VirasoroAlgebra

/-- The index `n ∈ ℕ` of a degenerate weight `n²/4` is determined by the weight. -/
lemma natCast_sq_div_four_injective {m k : ℕ} (h : (m : ℂ) ^ 2 / 4 = (k : ℂ) ^ 2 / 4) :
    m = k := by
  have h2 : ((m ^ 2 : ℕ) : ℂ) = ((k ^ 2 : ℕ) : ℂ) := by
    push_cast
    linear_combination 4 * h
  exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective h2)

/-- The vacuum character (`h = 0`, `n = 0`) is `η⁻¹ (1 - q)`, because `L_{-1}|0⟩ = 0`
is the null vector at level 1.
Catalogue: qt-def-virasoro-character-at-c-1. -/
theorem characterCOne_zero (τ : ℍ) :
    characterCOne 0 τ = (1 - cexp (2 * π * I * τ)) / ModularForm.eta τ := by
  have hd : IsDegenerateWeightCOne 0 := ⟨0, by simp⟩
  have hc : hd.choose = 0 :=
    natCast_sq_div_four_injective (hd.choose_spec.symm.trans (by simp))
  rw [characterCOne, dif_pos hd, hc]
  norm_num

/-- The first nonzero degenerate weight `h = 1/4` (`n = 1`): the null vector at level 2 is
subtracted, `χ_{1/4} = η⁻¹ (q^{1/4} - q^{9/4})`.
Catalogue: qt-def-virasoro-character-at-c-1. -/
theorem characterCOne_one_div_four (τ : ℍ) :
    characterCOne (1 / 4) τ =
      (cexp (2 * π * I * (1 / 4) * τ) - cexp (2 * π * I * (9 / 4) * τ)) / ModularForm.eta τ := by
  have hd : IsDegenerateWeightCOne (1 / 4) := ⟨1, by norm_num⟩
  have hc : hd.choose = 1 :=
    natCast_sq_div_four_injective (hd.choose_spec.symm.trans (by norm_num))
  rw [characterCOne, dif_pos hd, hc]
  norm_num

/-- The degenerate weight `h = 1` (`n = 2`): the null vector at level 3 is subtracted,
`χ₁ = η⁻¹ (q - q⁴)`.
Catalogue: qt-def-virasoro-character-at-c-1. -/
theorem characterCOne_one (τ : ℍ) :
    characterCOne 1 τ =
      (cexp (2 * π * I * τ) - cexp (2 * π * I * 4 * τ)) / ModularForm.eta τ := by
  have hd : IsDegenerateWeightCOne 1 := ⟨2, by norm_num⟩
  have hc : hd.choose = 2 :=
    natCast_sq_div_four_injective (hd.choose_spec.symm.trans (by norm_num))
  rw [characterCOne, dif_pos hd, hc]
  norm_num

/-- Non-instance: `h = 1/2` is not a degenerate weight (`n² = 2` has no solution), so its
character is the Verma character `η⁻¹ q^{1/2}`.
Catalogue: qt-def-virasoro-character-at-c-1. -/
theorem characterCOne_one_div_two (τ : ℍ) :
    characterCOne (1 / 2) τ = cexp (2 * π * I * (1 / 2) * τ) / ModularForm.eta τ := by
  have hd : ¬ IsDegenerateWeightCOne (1 / 2) := by
    rintro ⟨n, hn⟩
    have h2 : ((n ^ 2 : ℕ) : ℂ) = ((2 : ℕ) : ℂ) := by
      push_cast
      linear_combination -4 * hn
    have hn2 : n ^ 2 = 2 := Nat.cast_injective h2
    have : n ≤ 1 := by nlinarith
    interval_cases n <;> omega
  rw [characterCOne, dif_neg hd]

end VirasoroAlgebra
