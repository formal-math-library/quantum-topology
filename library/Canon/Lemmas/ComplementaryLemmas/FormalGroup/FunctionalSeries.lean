import Canon.Lemmas.ComplementaryLemmas.FormalGroup.FunctionalEquation

/-!
# The series with a given functional equation

The tuple `f_g(X)` of Hazewinkel's construction (10.1.2) satisfies its functional equation.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K] {D : FunctionalEquationData A K}
variable {m : ℕ} {σ : K →+* K} {q : ℕ}

/-- The coefficients of `f_g(X)`. -/
theorem coeff_functionalEquationSeries (hq : 1 < q) (S : ℕ+ → Matrix (Fin m) (Fin m) K)
    (g : Fin m → MvPowerSeries (Fin m) A) {n : Fin m →₀ ℕ} (hn : n ≠ 0) (j : Fin m) :
    coeff n (functionalEquationSeries σ q hq S g j) = algebraMap A K (coeff n (g j)) +
      ∑ i ∈ (range n.degree).filter fun i ↦ ∀ l, q ^ (i + 1) ∣ n l, ∑ k, S i.succPNat j k *
        (σ ^ (i + 1)) (coeff (quot (q ^ (i + 1)) n) (functionalEquationSeries σ q hq S g k)) := by
  obtain ⟨N, hN⟩ : ∃ N, n.degree = N + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦
    hn ((Finsupp.degree_eq_zero_iff n).1 h)
  change functionalEquationSeries.go σ q S g hq n.degree n j = _
  rw [hN, functionalEquationSeries.go, Pi.add_apply, sum_filter, Finset.sum_apply]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  split_ifs with h
  · have hdeg : (quot (q ^ (i + 1)) n).degree = (N + 1) / q ^ (i + 1) := by
      rw [← hN, ← smul_quot h, map_nsmul, smul_eq_mul, smul_quot h,
        Nat.mul_div_cancel_left _ (pow_pos (by omega) _)]
    rw [← hdeg]
    rfl
  · rfl

/-- `f_g(X)` has no constant term. -/
theorem constantCoeff_functionalEquationSeries (hq : 1 < q) (S : ℕ+ → Matrix (Fin m) (Fin m) K)
    (g : Fin m → MvPowerSeries (Fin m) A) (j : Fin m) :
    constantCoeff (functionalEquationSeries σ q hq S g j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change functionalEquationSeries.go σ q S g hq (0 : Fin m →₀ ℕ).degree 0 j = 0
  rw [map_zero, functionalEquationSeries.go]
  rfl

/-- The tuple `f_g(X)` satisfies its functional equation. -/
theorem isOfType_functionalEquationSeries (hσ : D.σ = σ) (hqD : D.q = q) (hq : 1 < q)
    (S : ℕ+ → Matrix (Fin m) (Fin m) K) (g : Fin m → MvPowerSeries (Fin m) A) :
    IsOfType D S (functionalEquationSeries σ q hq S g) := by
  subst hσ hqD
  refine ⟨constantCoeff_functionalEquationSeries hq S g, fun j n ↦ ?_⟩
  rw [coeff_remainder]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [map_zero, range_zero, filter_empty, sum_empty, sub_zero, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_functionalEquationSeries]
    exact zero_mem _
  · rw [coeff_functionalEquationSeries hq S g hn, add_sub_cancel_right]
    exact ⟨_, rfl⟩

end ComplementaryLemmas.FunctionalEquation
