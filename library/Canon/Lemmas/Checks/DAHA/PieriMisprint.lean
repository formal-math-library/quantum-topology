/-
The coefficient of the genus two Pieri rules as it is printed: no family satisfies the rules.
-/
import Canon.DAHA.GenusTwo.Parameters
import Canon.Lemmas.Checks.DAHA.GenusTwoMacdonald
import Mathlib.Tactic.FieldSimp

/-!
# The genus two Pieri rules as printed: our formal reading has a counterexample

In the coefficient `C_{a,b}(j₁, j₂, j₃)` of Arthamonov and Shakirov the two brackets of `j₂` in the
denominator are printed with `(a + 3) / 2`; Cooke and Samuelson and the library have `(b + 3) / 2`.

## Main results

* `Checks.GenusTwoMisprint.not_satisfies_printed`: over the field of rational functions in `q^{1/4}`
  and `t^{1/4}` no family satisfies the three rules with the coefficient as printed, which we read as a likely misprint.
-/

noncomputable section

namespace Checks.GenusTwoMisprint

open GenusTwoDAHA GenusTwoMacdonald

/-- The coefficient `C_{a,b}(j₁, j₂, j₃)` as it is printed, with `a` in all four brackets of the
denominator. -/
def printedCoefficient {K : Type*} [Field K] (u w : Kˣ) (a b j₁ j₂ j₃ : ℤ) : K :=
  a * b * (bracket u w (a * j₁ + b * j₂ + j₃) (a + b + 2) *
      bracket u w (a * j₁ + b * j₂ - j₃) (a + b) *
      bracket u w (2 * (j₁ - 1)) 4 * bracket u w (2 * (j₂ - 1)) 4) /
    (bracket u w (2 * j₁) (a + 3) * bracket u w (2 * (j₁ - 1)) (a + 3) *
      bracket u w (2 * j₂) (a + 3) * bracket u w (2 * (j₂ - 1)) (a + 3))

variable {F : Type*} [Field F]

/-- A monomial in the two parameters is `1` only for the exponents zero. -/
theorem eq_zero_of_zpow_mul_zpow {m n : ℤ}
    (h : (qFourth F : ParameterField F) ^ m * (tFourth F : ParameterField F) ^ n = 1) :
    m = 0 ∧ n = 0 := by
  have hq := (qFourth F).ne_zero
  have ht := (tFourth F).ne_zero
  have e : (qFourth F : ParameterField F) ^ m.toNat * (tFourth F : ParameterField F) ^ n.toNat =
      (qFourth F : ParameterField F) ^ (-m).toNat *
        (tFourth F : ParameterField F) ^ (-n).toNat := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
      show ((m.toNat : ℕ) : ℤ) = m + ((-m).toNat : ℕ) by omega,
      show ((n.toNat : ℕ) : ℤ) = n + ((-n).toNat : ℕ) by omega, zpow_add₀ hq, zpow_add₀ ht,
      mul_mul_mul_comm, h, one_mul]
  have e' : (MvPolynomial.X 0 ^ m.toNat * MvPolynomial.X 1 ^ n.toNat : MvPolynomial (Fin 2) F) =
      MvPolynomial.X 0 ^ (-m).toNat * MvPolynomial.X 1 ^ (-n).toNat :=
    IsFractionRing.injective (MvPolynomial (Fin 2) F) (ParameterField F) (by
      simp only [map_mul, map_pow]
      exact e)
  simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, mul_one] at e'
  have e2 := MvPolynomial.monomial_left_injective (one_ne_zero (α := F)) e'
  have h0 := DFunLike.congr_fun e2 0
  have h1 := DFunLike.congr_fun e2 1
  simp at h0 h1
  omega

/-- No bracket vanishes except the one at zero. -/
theorem bracket_ne_zero {N M : ℤ} (h : N ≠ 0 ∨ M ≠ 0) :
    bracket (qFourth F) (tFourth F) N M ≠ 0 := by
  have key : ∀ m n : ℤ, m ≠ 0 ∨ n ≠ 0 → (qFourth F : ParameterField F) ^ m *
      (tFourth F : ParameterField F) ^ n - (qFourth F : ParameterField F) ^ (-m) *
        (tFourth F : ParameterField F) ^ (-n) ≠ 0 := by
    intro m n hmn h0
    have hq := (qFourth F).ne_zero
    have ht := (tFourth F).ne_zero
    have : (qFourth F : ParameterField F) ^ (m + m) * (tFourth F : ParameterField F) ^ (n + n) =
        1 := by
      rw [zpow_add₀ hq, zpow_add₀ ht, mul_mul_mul_comm]
      nth_rw 1 [sub_eq_zero.1 h0]
      rw [mul_mul_mul_comm, ← zpow_add₀ hq, ← zpow_add₀ ht]
      simp
    have := eq_zero_of_zpow_mul_zpow this
    omega
  exact div_ne_zero (key N M h) (by simpa using key 2 0 (by simp))

/-- **The printed coefficient, as we read and formalise it, fails in Lean.**  With `a` in all four brackets of its denominator the
three rules give two values of the polynomial of `(1, 2, 1)`, so no family satisfies them. -/
theorem not_satisfies_printed (Φ : ℤ → ℤ → ℤ → RatFun (ParameterField F)) :
    ¬ ((∀ j₁ j₂ j₃, ¬ Admissible j₁ j₂ j₃ → Φ j₁ j₂ j₃ = 0) ∧ Φ 0 0 0 = 1 ∧
      ∀ j₁ j₂ j₃, Admissible j₁ j₂ j₃ →
        (x12 + x12⁻¹) * Φ j₁ j₂ j₃ = ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
            printedCoefficient (qFourth F) (tFourth F) a b j₁ j₂ j₃ • Φ (j₁ + a) (j₂ + b) j₃ ∧
          (x13 + x13⁻¹) * Φ j₁ j₂ j₃ = ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
            printedCoefficient (qFourth F) (tFourth F) a b j₁ j₃ j₂ • Φ (j₁ + a) j₂ (j₃ + b) ∧
          (x23 + x23⁻¹) * Φ j₁ j₂ j₃ = ∑ a ∈ {-1, 1}, ∑ b ∈ {-1, 1},
            printedCoefficient (qFourth F) (tFourth F) a b j₂ j₃ j₁ • Φ j₁ (j₂ + a) (j₃ + b)) := by
  rintro ⟨hz, h1, h⟩
  have adm : ∀ j₁ j₂ j₃ : ℤ, j₁ < 0 ∨ j₂ < 0 ∨ j₃ < 0 → Φ j₁ j₂ j₃ = 0 := fun j₁ j₂ j₃ hj =>
    hz _ _ _ fun ⟨h₁, h₂, h₃, _⟩ => by omega
  have x : (x13 + x13⁻¹ : RatFun (ParameterField F)) ≠ 0 := by
    intro hx
    rw [x13] at hx
    have h1 := X_ne_zero (K := ParameterField F) 1
    have h2 : (X 1 : RatFun (ParameterField F)) ^ 2 + 1 = 0 := by
      field_simp at hx
      simpa using hx
    have h3 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) (ParameterField F)) ^ 2 + 1 = 0 :=
      IsFractionRing.injective _ (RatFun (ParameterField F)) (by
        simp only [map_add, map_pow, map_one, map_zero]
        exact h2)
    simpa using congrArg (MvPolynomial.eval 0) h3
  obtain ⟨e₁₂, e₁₃, e₂₃⟩ := h 0 0 0 (by simp [Admissible])
  obtain ⟨f₁₂, -, -⟩ := h 0 1 1 (by simp [Admissible])
  obtain ⟨-, -, f₂₃⟩ := h 1 1 0 (by simp [Admissible])
  simp [adm, h1] at e₁₂ e₁₃ e₂₃ f₁₂ f₂₃
  have hD : printedCoefficient (qFourth F) (tFourth F) 1 1 1 0 1 =
      printedCoefficient (qFourth F) (tFourth F) 1 1 0 1 1 := by
    simp [printedCoefficient]
    ring
  have key : printedCoefficient (qFourth F) (tFourth F) 1 (-1) 0 1 1 =
      printedCoefficient (qFourth F) (tFourth F) (-1) 1 1 0 1 := by
    have a₁ := congrArg (printedCoefficient (qFourth F) (tFourth F) 1 1 0 0 0 • ·) f₁₂
    have a₂ := congrArg (printedCoefficient (qFourth F) (tFourth F) 1 1 0 0 0 • ·) f₂₃
    simp only [← mul_smul_comm, ← e₁₂, ← e₂₃, hD] at a₁ a₂
    rw [mul_comm, a₂] at a₁
    refine sub_eq_zero.1 ((smul_eq_zero.1 (?_ : _ • (x13 + x13⁻¹ : RatFun _) = 0)).resolve_right x)
    rw [smul_add, smul_add, add_left_inj] at a₁
    rw [e₁₃, sub_smul, sub_eq_zero, smul_comm, ← a₁, smul_comm]
  have b : ∀ N M : ℤ, N ≠ 0 ∨ M ≠ 0 → bracket (qFourth F) (tFourth F) N M ≠ 0 := fun N M h =>
    bracket_ne_zero h
  have b₁ := b 0 2 (by simp)
  have b₂ := b (-2) 0 (by simp)
  have b₃ := b (-2) 4 (by simp)
  have b₄ := b 0 4 (by simp)
  have b₅ := b 2 4 (by simp)
  have b₆ := b 2 2 (by simp)
  have b₇ := b (-2) 2 (by simp)
  simp [printedCoefficient] at key
  field_simp at key
  have hd : (qFourth F : ParameterField F) ^ 4 - 1 ≠ 0 := fun h0 => by
    have h4 := (eq_zero_of_zpow_mul_zpow (F := F) (m := 4) (n := 0)
      (by simpa [sub_eq_zero, zpow_ofNat] using h0)).1
    omega
  have hq := (qFourth F).ne_zero
  have ht := (tFourth F).ne_zero
  simp only [bracket, zpow_neg, zpow_ofNat, inv_inv] at key
  field_simp at key
  rw [neg_inj] at key
  have key' : (MvPolynomial.X 1 ^ 8 * (MvPolynomial.X 1 ^ 4 - 1) ^ 2 *
      (MvPolynomial.X 1 ^ 4 * MvPolynomial.X 0 ^ 4 - 1) *
        (MvPolynomial.X 1 ^ 4 - MvPolynomial.X 0 ^ 4) : MvPolynomial (Fin 2) F) =
      (MvPolynomial.X 1 ^ 8 - MvPolynomial.X 0 ^ 4) * (MvPolynomial.X 1 ^ 8 - 1) ^ 2 *
        (MvPolynomial.X 1 ^ 8 * MvPolynomial.X 0 ^ 4 - 1) :=
    IsFractionRing.injective _ (ParameterField F) (by
      simp only [map_mul, map_sub, map_pow, map_one]
      exact key)
  simpa using congrArg (MvPolynomial.eval ![1, 0]) key'

end Checks.GenusTwoMisprint

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
