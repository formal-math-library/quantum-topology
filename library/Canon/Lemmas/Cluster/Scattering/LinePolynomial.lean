/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.SeriesRatPower
import Canon.Lemmas.Cluster.Scattering.WallAutomorphism

/-!
# Classical path-ordered products are polynomial along lines

At the quantum parameter `1` and over a field of characteristic zero, every coefficient of a
path-ordered product is a polynomial in `t` along each line `a + t m` of exponents. So a product
is determined by its values on the exponents of a sublattice of finite index.

## Main definitions

* `Cluster.IsLinePolynomial`.

## Main statements

* `Cluster.crossingSeries_one_eq_ratPower`;
* `Cluster.isLinePolynomial_pathOrderedProduct`;
* `Cluster.IsLinePolynomial.coeff_eq_of_forall_multiple`.
-/

noncomputable section

namespace Cluster

open Matrix Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}
variable {k : Type*} [Field k] [CharZero k] {B : Matrix ι ex ℤ}

/-- For the parameter `1` a crossing with velocity of non-zero sign `σ` multiplies a monomial of
height `s` by `f ^ (-σ s)`. -/
theorem crossingSeries_one_eq_ratPower {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (s : ℤ) {σ : SignType} (hσ : σ ≠ 0) :
    crossingSeries 1 f s σ = ratPower f ((-(σ : ℤ) * s : ℤ) : ℚ) := by
  have hw : ∀ a : ℤ, wallFactor (1 : kˣ) f a = f ^ a.natAbs := fun a => by
    simp [wallFactor, PowerSeries.rescale_one]
  have hpow : ∀ d : ℕ, PowerSeries.invOfUnit (f ^ d) 1 = ratPower f (-(d : ℚ)) := fun d => by
    refine left_inv_eq_right_inv
      (PowerSeries.invOfUnit_mul (f ^ d) 1 (by rw [map_pow, hf, one_pow, Units.val_one])) ?_
    rw [← ratPower_natCast hf, ← ratPower_add hf, add_neg_cancel, ratPower_zero hf]
  unfold crossingSeries
  split_ifs with h
  · rw [hw, hpow]
    congr 1
    subst h
    rw [← Int.cast_natCast (R := ℚ), ← Int.cast_neg]
    congr 1
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [sign_neg hs, Int.ofNat_natAbs_of_nonpos hs.le]; simp
    · simp
    · rw [sign_pos hs, Int.natAbs_of_nonneg hs.le]; simp
  · rw [hw, ← ratPower_natCast hf, ← Int.cast_natCast (R := ℚ)]
    congr 2
    rcases lt_trichotomy s 0 with hs | rfl | hs
    · rw [sign_neg hs] at h
      rw [Int.ofNat_natAbs_of_nonpos hs.le]
      cases σ <;> simp_all
    · simp
    · rw [sign_pos hs] at h
      rw [Int.natAbs_of_nonneg hs.le]
      cases σ <;> simp_all

/-- Every coefficient of a power of a series is a polynomial in the exponent. -/
theorem exists_polynomial_coeff_ratPower {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) (j : ℕ) :
    ∃ P : Polynomial k, ∀ s : ℤ,
      PowerSeries.coeff j (ratPower f (s : ℚ)) = P.eval (s : k) := by
  refine ⟨∑ d ∈ range (j + 1), Polynomial.C (PowerSeries.coeff j ((f - 1) ^ d) / (Nat.factorial d : k)) *
    (descPochhammer k d), fun s => ?_⟩
  rw [ratPower, PowerSeries.coeff_subst' (hasSubst_sub_one hf),
    finsum_eq_sum_of_support_subset _ (s := range (j + 1)) fun d hd => ?_]
  · rw [Polynomial.eval_finsetSum]
    refine sum_congr rfl fun d _ => ?_
    have h : (descPochhammer ℤ d).eval s = d.factorial * Ring.choose s d := by
      rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
        Polynomial.eval_eq_smeval]
    have hc : Ring.choose (s : ℚ) d = ((Ring.choose s d : ℤ) : ℚ) :=
      (Ring.map_choose (Int.castRingHom ℚ) s d).symm
    have hd0 : (d.factorial : k) ≠ 0 := Nat.cast_ne_zero.2 d.factorial_ne_zero
    rw [Polynomial.eval_mul, Polynomial.eval_C, PowerSeries.binomialSeries_coeff,
      ← descPochhammer_eval_cast, h, hc, Rat.smul_def, mul_one, Rat.cast_intCast,
      Int.cast_mul, Int.cast_natCast, smul_eq_mul]
    field_simp
  · rw [Finset.coe_range, Set.mem_Iio]
    by_contra hlt
    have hdvd : PowerSeries.X ^ d ∣ (f - 1) ^ d := pow_dvd_pow_of_dvd
      (PowerSeries.X_dvd_iff.2 (by rw [map_sub, hf, map_one, sub_self])) d
    exact hd (by simp [PowerSeries.X_pow_dvd_iff.1 hdvd j (by omega)])

/-- Every coefficient is a polynomial along each line of exponents. -/
def IsLinePolynomial (Θ : (ι → ℤ) → MvPowerSeries ex k) : Prop :=
  ∀ (a m : ι → ℤ) (ν : ex →₀ ℕ), ∃ P : Polynomial k,
    ∀ t : ℤ, MvPowerSeries.coeff ν (Θ (a + t • m)) = P.eval (t : k)

omit [Fintype ι] [CharZero k] in
/-- A composite of maps that are polynomial along lines is polynomial along lines. -/
theorem IsLinePolynomial.crossingComp {Θ₁ Θ₂ : (ι → ℤ) → MvPowerSeries ex k}
    (h₁ : IsLinePolynomial Θ₁) (h₂ : IsLinePolynomial Θ₂) :
    IsLinePolynomial (crossingComp B Θ₂ Θ₁) := by
  intro a m ν
  choose P hP using fun p : (ex →₀ ℕ) × (ex →₀ ℕ) => h₁ a m p.1
  choose Q hQ using fun p : (ex →₀ ℕ) × (ex →₀ ℕ) => h₂ (a + wallExponent B p.1) m p.2
  refine ⟨∑ p ∈ antidiagonal ν, P p * Q p, fun t => ?_⟩
  rw [coeff_crossingComp, Polynomial.eval_finsetSum]
  refine sum_congr rfl fun p _ => ?_
  rw [Polynomial.eval_mul, ← hP, ← hQ, add_right_comm]

/-- A crossing is polynomial along lines. -/
theorem isLinePolynomial_wallAutomorphism {n : ex →₀ ℕ} (hn : n ≠ 0) {f : PowerSeries k}
    (hf : PowerSeries.constantCoeff f = 1) {σ : SignType} (hσ : σ ≠ 0) :
    IsLinePolynomial (wallAutomorphism (ι := ι) 1 n f σ) := by
  intro a m ν
  by_cases hν : ∃ j : ℕ, ν = j • n
  · obtain ⟨j, rfl⟩ := hν
    obtain ⟨P, hP⟩ := exists_polynomial_coeff_ratPower hf j
    refine ⟨P.comp (Polynomial.C ((-(σ : ℤ) * wallHeight n a : ℤ) : k) +
      Polynomial.C ((-(σ : ℤ) * wallHeight n m : ℤ) : k) * Polynomial.X), fun t => ?_⟩
    rw [wallAutomorphism, coeff_monomialAutomorphism_nsmul 1 hn,
      crossingSeries_one_eq_ratPower hf _ hσ, hP]
    have hh : wallHeight n (a + t • m) = wallHeight n a + t * wallHeight n m := by
      simp only [wallHeight, add_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [hh, one_zpow, Units.val_one, one_mul, Polynomial.eval_comp]
    refine congrArg (Polynomial.eval · P) ?_
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    push_cast
    ring
  · push Not at hν
    exact ⟨0, fun t => by
      rw [wallAutomorphism, coeff_monomialAutomorphism_eq_zero 1 n _ _ hν, Polynomial.eval_zero]⟩

/-- A path-ordered product of transversal crossings is polynomial along lines. -/
theorem isLinePolynomial_pathOrderedProduct (γ : ℝ → ι → ℝ) (l : List (ℝ × Wall B k))
    (hl : ∀ x ∈ l, intPairing (wallNormal x.2.normal) (deriv γ x.1) ≠ 0) :
    IsLinePolynomial (pathOrderedProduct 1 γ l) := by
  induction l with
  | nil =>
    intro a m ν
    exact ⟨Polynomial.C (MvPowerSeries.coeff ν (1 : MvPowerSeries ex k)), fun t => by
      rw [Polynomial.eval_C]; rfl⟩
  | cons x l ih =>
    refine IsLinePolynomial.crossingComp ?_ (ih fun y hy => hl y (List.mem_cons_of_mem x hy))
    rw [Wall.crossing_eq_wallAutomorphism]
    exact isLinePolynomial_wallAutomorphism (ne_zero_of_gcd_eq_one x.2.normal_primitive)
      x.2.series_constantCoeff (sign_ne_zero.2 (hl x List.mem_cons_self))

omit [Fintype ι] [DecidableEq ι] in
/-- Maps that are polynomial along lines and agree on the multiples of a non-zero number agree. -/
theorem IsLinePolynomial.coeff_eq_of_forall_multiple {Θ Θ' : (ι → ℤ) → MvPowerSeries ex k}
    (h : IsLinePolynomial Θ) (h' : IsLinePolynomial Θ') {D : ℤ} (hD : D ≠ 0) (ν : ex →₀ ℕ)
    (heq : ∀ m : ι → ℤ,
      MvPowerSeries.coeff ν (Θ (D • m)) = MvPowerSeries.coeff ν (Θ' (D • m)))
    (m : ι → ℤ) : MvPowerSeries.coeff ν (Θ m) = MvPowerSeries.coeff ν (Θ' m) := by
  obtain ⟨P, hP⟩ := h 0 m ν
  obtain ⟨Q, hQ⟩ := h' 0 m ν
  have hPQ : P = Q := by
    refine Polynomial.eq_of_infinite_eval_eq P Q
      (Set.infinite_of_injective_forall_mem (f := fun t : ℤ => ((D * t : ℤ) : k))
        (Int.cast_injective.comp (mul_right_injective₀ hD)) fun t => ?_)
    show P.eval _ = Q.eval _
    rw [← hP, ← hQ, zero_add, mul_smul]
    exact heq (t • m)
  have h1 := hP 1
  have h2 := hQ 1
  rw [one_smul, zero_add] at h1 h2
  rw [h1, h2, hPQ]

end Cluster
