import Canon.DAHA.GenusTwo.Macdonald
import Canon.DAHA.GenusTwo.Parameters
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The Pieri coefficient of genus two as it was first printed

Arthamonov and Shakirov print all four brackets in the denominator of the Pieri coefficient with
the second argument `(a + 3) / 2`.  With this coefficient the three Pieri rules have no common
solution: multiplication by `x₁₂ + x₁₂⁻¹` and by `x₂₃ + x₂₃⁻¹` would not commute.  The two brackets
of `j₂` have the second argument `(b + 3) / 2`, as in `GenusTwoDAHA.pieriCoefficient`.

## Main results

* `GenusTwoDAHA.not_exists_family_of_printed_coefficient`
-/

noncomputable section

namespace GenusTwoDAHA

/-- For the formal parameters a product of brackets is not zero, and a product of brackets with
second arguments `1` is not the one with second arguments `2`. -/
theorem bracket_mul_ne (F : Type*) [Field F] [CharZero F] {u w : (ParameterField F)ˣ}
    (hu : u = qFourth F) (hw : w = tFourth F) :
    bracket u w 0 2 * bracket u w (-2) 0 * bracket u w (-2) 4 * bracket u w 0 4 ≠ 0 ∧
    bracket u w 0 4 * bracket u w (-2) 4 * bracket u w 2 4 * bracket u w 0 4 ≠
      bracket u w 2 2 * bracket u w 0 2 * bracket u w 0 2 * bracket u w (-2) 2 := by
  have hne : ∀ p q : MvPolynomial (Fin 2) F, MvPolynomial.eval ![2, 3] p ≠
      MvPolynomial.eval ![2, 3] q → algebraMap (MvPolynomial (Fin 2) F) (ParameterField F) p ≠
        algebraMap (MvPolynomial (Fin 2) F) (ParameterField F) q := fun p q h h' =>
    h (congrArg _ (IsFractionRing.injective (MvPolynomial (Fin 2) F) (ParameterField F) h'))
  have hu' : (u : ParameterField F) = algebraMap (MvPolynomial (Fin 2) F) (ParameterField F)
      (MvPolynomial.X 0) := by rw [hu]; rfl
  have hw' : (w : ParameterField F) = algebraMap (MvPolynomial (Fin 2) F) (ParameterField F)
      (MvPolynomial.X 1) := by rw [hw]; rfl
  have h1 : (u : ParameterField F) ^ 4 - 1 ≠ 0 := by
    have := hne (MvPolynomial.X 0 ^ 4) 1 (by simp; norm_num)
    rw [map_pow, map_one, ← hu'] at this
    exact sub_ne_zero.2 this
  have h2 : ((w : ParameterField F) ^ 8 - 1) ^ 2 * (w ^ 8 - u ^ 4) * (u ^ 4 * w ^ 8 - 1) ≠
      (w : ParameterField F) ^ 8 * (u ^ 4 * w ^ 4 - 1) * (w ^ 4 - 1) ^ 2 * (w ^ 4 - u ^ 4) := by
    have := hne ((MvPolynomial.X 1 ^ 8 - 1) ^ 2 * (MvPolynomial.X 1 ^ 8 - MvPolynomial.X 0 ^ 4) *
      (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 8 - 1))
      (MvPolynomial.X 1 ^ 8 * (MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 4 - 1) *
        (MvPolynomial.X 1 ^ 4 - 1) ^ 2 * (MvPolynomial.X 1 ^ 4 - MvPolynomial.X 0 ^ 4))
      (by simp; norm_num)
    simpa only [map_mul, map_pow, map_sub, map_one, ← hu', ← hw'] using this
  have h3 : ((w : ParameterField F) ^ 4 - 1) * (1 - u ^ 4) * (w ^ 8 - u ^ 4) * (w ^ 8 - 1) ≠ 0 := by
    have := hne ((MvPolynomial.X 1 ^ 4 - 1) * (1 - MvPolynomial.X 0 ^ 4) *
      (MvPolynomial.X 1 ^ 8 - MvPolynomial.X 0 ^ 4) * (MvPolynomial.X 1 ^ 8 - 1)) 0
      (by simp; norm_num)
    simpa only [map_mul, map_pow, map_sub, map_one, map_zero, ← hu', ← hw'] using this
  have hu0 := u.ne_zero
  have hw0 := w.ne_zero
  have hD : (u : ParameterField F) ^ (2 : ℤ) - (u : ParameterField F) ^ (-2 : ℤ) ≠ 0 := by
    rw [zpow_neg, zpow_ofNat, sub_ne_zero]
    intro h
    refine h1 (sub_eq_zero.2 ?_)
    field_simp at h
    linear_combination h
  refine ⟨fun h => h3 ?_, fun h => h2 ?_⟩
  · simp only [bracket, div_mul_div_comm] at h
    rw [div_eq_zero_iff, or_iff_left (by simpa using hD)] at h
    simp only [zpow_neg, zpow_ofNat, neg_neg, neg_zero] at h
    field_simp at h
    linear_combination h
  simp only [bracket, div_mul_div_comm] at h
  rw [div_left_inj' (by simpa using hD)] at h
  simp only [zpow_neg, zpow_ofNat, neg_neg, neg_zero] at h
  field_simp at h
  linear_combination h

/-- **The coefficient as first printed, as we read and formalise it, fails in Lean.**  No family of
rational functions, and so none of Laurent polynomials, that is `1` at `(0, 0, 0)` and `0` off the
admissible triples satisfies the three Pieri rules with the coefficient `C` of the paper of
Arthamonov and Shakirov as it is printed there.  The fourth roots `u` and `w` of `q` and `t` are indeterminates, as in the source. -/
theorem not_exists_family_of_printed_coefficient (F : Type*) [Field F] [CharZero F]
    {u w : (ParameterField F)ˣ} (hu : u = qFourth F) (hw : w = tFourth F)
    {C : ℤ → ℤ → ℤ → ℤ → ℤ → ParameterField F}
    (hC : ∀ a b j₁ j₂ j₃, C a b j₁ j₂ j₃ =
      ((a * b : ℤ) : ParameterField F) * (bracket u w (a * j₁ + b * j₂ + j₃) (a + b + 2) *
          bracket u w (a * j₁ + b * j₂ - j₃) (a + b) *
          bracket u w (2 * (j₁ - 1)) 4 * bracket u w (2 * (j₂ - 1)) 4) /
        (bracket u w (2 * j₁) (a + 3) * bracket u w (2 * (j₁ - 1)) (a + 3) *
          bracket u w (2 * j₂) (a + 3) * bracket u w (2 * (j₂ - 1)) (a + 3))) :
    ¬ ∃ Ψ : ℤ → ℤ → ℤ → RatFun (ParameterField F),
      (∀ j₁ j₂ j₃, ¬ IsAdmissible ![j₁, j₂, j₃] → Ψ j₁ j₂ j₃ = 0) ∧ Ψ 0 0 0 = 1 ∧
      ∀ j₁ j₂ j₃, IsAdmissible ![j₁, j₂, j₃] →
        (X 2 + (X 2)⁻¹) * Ψ j₁ j₂ j₃ = ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
          C a b j₁ j₂ j₃ • Ψ (j₁ + a) (j₂ + b) j₃ ∧
        (X 1 + (X 1)⁻¹) * Ψ j₁ j₂ j₃ = ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
          C a b j₁ j₃ j₂ • Ψ (j₁ + a) j₂ (j₃ + b) ∧
        (X 0 + (X 0)⁻¹) * Ψ j₁ j₂ j₃ = ∑ a ∈ ({1, -1} : Finset ℤ), ∑ b ∈ ({1, -1} : Finset ℤ),
          C a b j₂ j₃ j₁ • Ψ j₁ (j₂ + a) (j₃ + b) := by
  rintro ⟨Ψ, h0, h1, h⟩
  have adm : ∀ {i j k : ℤ}, IsAdmissible ![i, j, k] ↔ (0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k) ∧
      (i ≤ j + k ∧ j ≤ k + i ∧ k ≤ i + j) ∧ Even (i + j + k) := by
    intro i j k
    simp [IsAdmissible, Fin.forall_fin_succ]
  have z : ∀ {i j k : ℤ}, (i < 0 ∨ j < 0 ∨ k < 0 ∨ i + j < k ∨ j + k < i ∨ k + i < j) →
      Ψ i j k = 0 := fun hi => h0 _ _ _ fun hj => by
    have := adm.1 hj
    omega
  have a000 := h 0 0 0 (adm.2 (by simp))
  have a011 := (h 0 1 1 (adm.2 (by decide))).1
  have a110 := (h 1 1 0 (adm.2 (by decide))).2.2
  simp only [Finset.sum_insert (show (1 : ℤ) ∉ ({-1} : Finset ℤ) by decide),
    Finset.sum_singleton, h1, mul_one] at a000 a011 a110
  norm_num at a000 a011 a110
  simp only [z (i := 1) (j := -1) (k := 0) (by omega), z (i := -1) (j := 1) (k := 0) (by omega),
    z (i := -1) (j := -1) (k := 0) (by omega), z (i := 1) (j := 0) (k := -1) (by omega),
    z (i := -1) (j := 0) (k := 1) (by omega), z (i := -1) (j := 0) (k := -1) (by omega),
    z (i := 0) (j := 1) (k := -1) (by omega), z (i := 0) (j := -1) (k := 1) (by omega),
    z (i := 0) (j := -1) (k := -1) (by omega), z (i := -1) (j := 2) (k := 1) (by omega),
    z (i := 1) (j := 2) (k := -1) (by omega), smul_zero, add_zero] at a000 a011 a110
  obtain ⟨a2, a1, a0⟩ := a000
  have hcomm : C 1 1 0 0 0 • C 1 (-1) 0 1 1 • Ψ 1 0 1 = C 1 1 0 0 0 • C (-1) 1 1 0 1 • Ψ 1 0 1 := by
    have e : C 1 1 0 1 1 = C 1 1 1 0 1 := by
      rw [hC, hC]
      ring_nf
    have e' : (X 2 + (X 2)⁻¹ : RatFun (ParameterField F)) * (X 0 + (X 0)⁻¹) =
        (X 0 + (X 0)⁻¹) * (X 2 + (X 2)⁻¹) := mul_comm _ _
    rw [a0, mul_smul_comm, a011, ← a0, a2, mul_smul_comm, a110, e, smul_add, smul_add] at e'
    exact add_left_cancel e'
  have hX : (X 1 + (X 1)⁻¹ : RatFun (ParameterField F)) ≠ 0 := fun e => by
    have hx := X_ne_zero (K := ParameterField F) 1
    field_simp at e
    have h3 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) (ParameterField F)) ^ 2 + 1 = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin 3) _) (RatFun (ParameterField F))
        (by simpa [X] using e)
    simpa using congrArg (MvPolynomial.eval (0 : Fin 3 → ParameterField F)) h3
  rw [smul_comm, smul_comm (C 1 1 0 0 0), ← a1] at hcomm
  have hc : C 1 (-1) 0 1 1 = C (-1) 1 1 0 1 := smul_left_injective _ hX hcomm
  rw [hC, hC] at hc
  norm_num at hc
  obtain ⟨hne, hne'⟩ := bracket_mul_ne F hu hw
  rw [mul_right_comm (bracket u w 0 2 * _) (bracket u w 0 4)] at hc
  simp only [div_eq_mul_inv] at hc
  exact hne' (inv_injective (mul_left_cancel₀ (neg_ne_zero.2 hne) hc))

end GenusTwoDAHA

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
