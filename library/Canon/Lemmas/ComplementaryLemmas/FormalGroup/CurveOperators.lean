import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FunctionalEquation

/-!
# Functional equations and operators on coefficients

The operators `Σ x_n tⁿ ↦ Σ π x_{qn} tⁿ` and `Σ x_n tⁿ ↦ Σ x_{qⁱ} t^{qⁱ}` under the Frobenius
operator and the `q`-typification of curves preserve functional equations, in any set of variables.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {D : FunctionalEquationData A K}
variable {ι τ : Type*} [Fintype ι] {S : ℕ+ → Matrix ι ι K} {x y : ι → MvPowerSeries τ K}

/-- If `x` satisfies a functional equation of type `S` and `σ` fixes `a ∈ 𝔞`, then the series with
coefficients `a x_{qn}` satisfy one of the same type. -/
theorem IsOfType.mul_coeff_smul (h : IsOfType D S x)
    (hS : ∀ i j k, ∀ a ∈ D.𝔞, S i j k * algebraMap A K a ∈ (algebraMap A K).range) {a : A}
    (ha : a ∈ D.𝔞) (haσ : D.σ (algebraMap A K a) = algebraMap A K a)
    (hy : ∀ j n, coeff n (y j) = algebraMap A K a * coeff (D.q • n) (x j)) : IsOfType D S y := by
  have hy0 (j : ι) : constantCoeff (y j) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hy, smul_zero, coeff_zero_eq_constantCoeff_apply,
      h.constantCoeff_eq_zero, mul_zero]
  refine ⟨hy0, fun j n ↦ ?_⟩
  have hq := q_ne_zero D
  have hle : n.degree ≤ (D.q • n).degree := by
    rw [map_nsmul, smul_eq_mul]
    exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hq)
  have hx := h.coeff_remainder_mem j (n := D.q • n) le_rfl
  rw [← coeff_remainder_eq hy0 j hle]
  have hrem : coeff n (remainder D S y (D.q • n).degree j) =
      algebraMap A K a * coeff (D.q • n) (remainder D S x (D.q • n).degree j) +
        ∑ i ∈ range (D.q • n).degree, ∑ k, S i.succPNat j k *
          (algebraMap A K a * coeff (D.q • n) (twist D τ (i + 1) (x k)) -
            coeff n (twist D τ (i + 1) (y k))) := by
    simp only [remainder, map_sub, map_sum, ← smul_eq_C_mul, coeff_smul, hy, mul_sub, mul_sum,
      sum_sub_distrib, mul_left_comm (algebraMap A K a)]
    ring
  rw [hrem]
  refine add_mem (mul_mem ⟨a, rfl⟩ hx) (sum_mem fun i _ ↦ sum_mem fun k _ ↦ ?_)
  by_cases hd : ∀ l, D.q ^ (i + 1) ∣ n l
  · obtain ⟨m, rfl⟩ := exists_smul_eq hd
    rw [coeff_twist_smul, smul_comm, coeff_twist_smul, hy, map_mul, σ_pow_eq_self haσ, sub_self,
      mul_zero]
    exact zero_mem _
  rw [coeff_twist_of_not_dvd D _ _ hd, sub_zero, ← mul_assoc]
  by_cases hd' : ∀ l, D.q ^ (i + 1) ∣ (D.q • n) l
  · obtain ⟨m, hm⟩ := exists_smul_eq hd'
    have hmq : ¬ ∀ l, D.q ^ (0 + 1) ∣ m l := fun hmq ↦ hd fun l ↦ by
      have := Finsupp.ext_iff.1 hm l
      rw [Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, pow_succ', mul_assoc,
        Nat.mul_left_cancel_iff (Nat.pos_of_ne_zero hq)] at this
      rw [this, pow_succ]
      exact mul_dvd_mul_left _ (by simpa using hmq l)
    obtain ⟨b, hb⟩ := h.mul_coeff_mem hS m 0 hmq k 1 (by rw [pow_zero, Ideal.one_eq_top]; trivial)
    rw [map_one, one_mul] at hb
    rw [hm, coeff_twist_smul, ← hb, ← algebraMap_restrict_pow]
    exact mul_mem (hS _ _ _ _ ha) ⟨_, rfl⟩
  · rw [coeff_twist_of_not_dvd D _ _ hd', mul_zero]
    exact zero_mem _

/-- If `x` satisfies a functional equation of type `S`, so does the part of `x` in the exponents of
a set that is stable under multiplication and division by `q`. -/
theorem IsOfType.restrict (h : IsOfType D S x) {P : (τ →₀ ℕ) → Prop} [DecidablePred P]
    (hP : ∀ n, P (D.q • n) ↔ P n) (hy : ∀ j n, coeff n (y j) = if P n then coeff n (x j) else 0) :
    IsOfType D S y := by
  have hP' (i : ℕ) (n : τ →₀ ℕ) : P (D.q ^ i • n) ↔ P n := by
    induction i with
    | zero => rw [pow_zero, one_smul]
    | succ i ih => rw [pow_succ', mul_smul, hP, ih]
  refine ⟨fun j ↦ ?_, fun j n ↦ ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, hy, coeff_zero_eq_constantCoeff_apply,
      h.constantCoeff_eq_zero, ite_self]
  have htw (i : ℕ) (k : ι) : coeff n (twist D τ i (y k)) =
      if P n then coeff n (twist D τ i (x k)) else 0 := by
    by_cases hd : ∀ l, D.q ^ i ∣ n l
    · obtain ⟨m, rfl⟩ := exists_smul_eq hd
      rw [coeff_twist_smul, coeff_twist_smul, hy, if_congr (hP' i m) rfl rfl, apply_ite (D.σ ^ i),
        map_zero]
    · rw [coeff_twist_of_not_dvd D _ _ hd, coeff_twist_of_not_dvd D _ _ hd, ite_self]
  have := h.coeff_mem j n
  rw [remainder, map_sub, map_sum] at this ⊢
  simp only [map_sum, ← smul_eq_C_mul, coeff_smul, hy, htw] at this ⊢
  split_ifs
  · exact this
  · simp

end ComplementaryLemmas.FunctionalEquation
