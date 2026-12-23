/-
The series of an algebraically split link as formal Gaussian moments.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.DiagonalSeries
import Canon.Lemmas.WRT.OhtsukiCongruence.ExpTransform

/-!
# The Ohtsuki series of an algebraically split link in the variable `ħ`

An expansion of the coloured bracket in the cyclotomic basis gives a series of polynomials in the
colours, the integrand. With `q = exp ħ` its formal Gaussian moments for the variances
`-2 / f_i` are the series of the link times those of the unknots framed by the signs.

## Main definitions and results

* `OhtsukiGauss.integrand`
* `OhtsukiGauss.toHbar_expansionLimit_mul_eq_moments`
-/

noncomputable section

open Finset LaurentPolynomial OhtsukiLaplace FormalGauss Canon Canon.SpatialFramedLink

namespace OhtsukiGauss

/-- The series `(exp ħ - 1) / ħ`. -/
def expQuotient : PowerSeries ℚ :=
  PowerSeries.mk fun n => PowerSeries.coeff (n + 1) (PowerSeries.exp ℚ - 1)

theorem X_mul_expQuotient : PowerSeries.X * expQuotient = PowerSeries.exp ℚ - 1 := by
  ext n
  cases n <;> simp [expQuotient]

theorem constantCoeff_expQuotient : PowerSeries.constantCoeff expQuotient = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, expQuotient, PowerSeries.coeff_mk]
  simp [PowerSeries.coeff_exp]

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The total shift `∑ (q_x + 1)` of a basis element. -/
def basisShift (q : σ → ℕ) : ℕ := ∑ x, (q x + 1)

/-- The coefficient, without colours, of the basis element `q` in the integrand. -/
def termCoefficient (g : σ → ℤ) (c : (σ → ℕ) → ℤ[T;T⁻¹]) (q : σ → ℕ) : PowerSeries ℚ :=
  toHbar (laurentSeries (c q) * ∏ x, qPow (-(g x : ℚ) / 4) * basisSeries (q x)) *
    expQuotient⁻¹ ^ basisShift q

/-- The term of the basis element `q` of the integrand, times `ħ ^ basisShift q`. -/
def termNumerator (g : σ → ℤ) (c : (σ → ℕ) → ℤ[T;T⁻¹]) (q : σ → ℕ) :
    PowerSeries (MvPolynomial σ ℚ) :=
  PowerSeries.map MvPolynomial.C (termCoefficient g c q) * ∏ x, colourExp x (factorSeries (q x))

/-- The term of the basis element `q` of the integrand. -/
def termIntegrand (g : σ → ℤ) (c : (σ → ℕ) → ℤ[T;T⁻¹]) (q : σ → ℕ) :
    PowerSeries (MvPolynomial σ ℚ) :=
  PowerSeries.mk fun d => PowerSeries.coeff (d + basisShift q) (termNumerator g c q)

/-- The basis elements that reach `ħ ^ N`. -/
def basisBox (σ : Type*) [Fintype σ] [DecidableEq σ] (N : ℕ) : Finset (σ → ℕ) :=
  Fintype.piFinset fun _ => range (N + 1)

/-- The integrand: the sum of the terms, finite at every power of `ħ`. -/
def integrand (g : σ → ℤ) (c : (σ → ℕ) → ℤ[T;T⁻¹]) : PowerSeries (MvPolynomial σ ℚ) :=
  PowerSeries.mk fun d => ∑ q ∈ basisBox σ d, PowerSeries.coeff d (termIntegrand g c q)

theorem X_pow_dvd_prod_colourExp (q : σ → ℕ) :
    PowerSeries.X ^ (2 * basisShift q) ∣ ∏ x, colourExp x (factorSeries (q x)) := by
  rw [basisShift, mul_sum, ← prod_pow_eq_pow_sum]
  refine prod_dvd_prod_of_dvd _ _ fun x _ => ?_
  rw [factorSeries, map_prod, show 2 * (q x + 1) = 2 * q x + 2 by ring]
  have h : (PowerSeries.X : PowerSeries (MvPolynomial σ ℚ)) ^ (2 * q x + 2) =
      ∏ _i ∈ range (2 * q x + 2), PowerSeries.X := by simp
  rw [h]
  exact prod_dvd_prod_of_dvd _ _ fun i _ =>
    PowerSeries.X_dvd_iff.2 (constantCoeff_colourExp_factor x _)

theorem X_pow_mul_termIntegrand (g : σ → ℤ) (c : (σ → ℕ) → ℤ[T;T⁻¹]) (q : σ → ℕ) :
    PowerSeries.X ^ basisShift q * termIntegrand g c q = termNumerator g c q := by
  ext1 d
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [termIntegrand, PowerSeries.coeff_mk, Nat.sub_add_cancel h]
  · refine (PowerSeries.X_pow_dvd_iff.1 ?_ d (not_le.1 h)).symm
    exact ((pow_dvd_pow _ (by omega)).trans (X_pow_dvd_prod_colourExp q)).mul_left _

variable {g : σ → ℤ} {c : (σ → ℕ) → ℤ[T;T⁻¹]}
  (hdiv : ∀ q x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * q x + 1 : ℕ) (q x) *
    qNat (isUnit_T (R := ℤ) 1).unit (q x + 1) ∣ c q)

include hdiv in
omit [DecidableEq σ] in
theorem X_pow_dvd_termCoefficient (q : σ → ℕ) (x : σ) :
    PowerSeries.X ^ q x ∣ termCoefficient g c q :=
  (X_pow_dvd_toHbar ((X_pow_dvd_laurentSeries (hdiv q x)).mul_right _)).mul_right _

include hdiv in
/-- A monomial of the term of `q` at `ħ ^ d` has degree at most `2 (d - q_x)` for every colour,
and at most `d` plus the shift. -/
theorem degree_le_of_coeff_termIntegrand {q : σ → ℕ} {d : ℕ} {e : σ →₀ ℕ}
    (he : (PowerSeries.coeff d (termIntegrand g c q)).coeff e ≠ 0) :
    e.degree ≤ d + basisShift q ∧ ∀ x, e.degree + 2 * q x ≤ 2 * d := by
  rw [termIntegrand, PowerSeries.coeff_mk, termNumerator, PowerSeries.coeff_mul,
    MvPolynomial.coeff_sum] at he
  obtain ⟨⟨u, v⟩, huv, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  rw [HasAntidiagonal.mem_antidiagonal] at huv
  simp only at huv hne
  rw [PowerSeries.coeff_map, MvPolynomial.coeff_C_mul] at hne
  have hv : e.degree ≤ v :=
    IsExpType.prod (fun x _ => isExpType_colourExp x _) v e (right_ne_zero_of_mul hne)
  have hv' : 2 * basisShift q ≤ v := by
    by_contra h
    refine right_ne_zero_of_mul hne ?_
    rw [PowerSeries.X_pow_dvd_iff.1 (X_pow_dvd_prod_colourExp q) v (not_le.1 h),
      MvPolynomial.coeff_zero]
  refine ⟨by omega, fun x => ?_⟩
  have hu : q x ≤ u := by
    by_contra h
    exact left_ne_zero_of_mul hne
      (PowerSeries.X_pow_dvd_iff.1 (X_pow_dvd_termCoefficient hdiv q x) u (not_le.1 h))
  omega

include hdiv in
theorem isSummable_termIntegrand (q : σ → ℕ) : IsSummable (termIntegrand g c q) :=
  ⟨fun d e he => by
    rcases isEmpty_or_nonempty σ with hσ | ⟨⟨x⟩⟩
    · simp [Subsingleton.elim e 0]
    · have := (degree_le_of_coeff_termIntegrand hdiv he).2 x; omega,
  fun N => ⟨2 * (N + basisShift q), fun e he => by
    have := (degree_le_of_coeff_termIntegrand hdiv he).1; omega⟩⟩

include hdiv in
/-- The moments of the term of `q` are the series of the basis element, in `ħ`. -/
theorem moments_termIntegrand (q : σ → ℕ) :
    moments (fun x => -2 / (g x : ℚ)) (termIntegrand g c q) =
      toHbar (laurentSeries (c q) * ∏ x, termSeries (g x) (q x)) := by
  set S := toHbar (laurentSeries (c q) * ∏ x, qPow (-(g x : ℚ) / 4) * basisSeries (q x))
  have h := congrArg (moments fun x => -2 / (g x : ℚ)) (X_pow_mul_termIntegrand g c q)
  rw [show (PowerSeries.X : PowerSeries (MvPolynomial σ ℚ)) ^ basisShift q =
      PowerSeries.map MvPolynomial.C (PowerSeries.X ^ basisShift q) by
    rw [map_pow, PowerSeries.map_X], moments_map_C_mul (isSummable_termIntegrand hdiv q),
    termNumerator, moments_map_C_mul (IsExpType.prod fun x _ => isExpType_colourExp x _).isSummable,
    moments_prod_colourExp (fun x => (g x : ℚ)) fun x => factorSeries (q x)] at h
  simp only [← X_pow_mul_reducedTransform, map_mul, map_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
    at h
  rw [toHbar_apply PowerSeries.X, PowerSeries.subst_X hasSubst_expSubOne, ← X_mul_expQuotient,
    termCoefficient, show (∑ x, (q x + 1)) = basisShift q from rfl] at h
  refine mul_left_cancel₀ (pow_ne_zero (basisShift q) PowerSeries.X_ne_zero) (h.trans ?_)
  have hu : expQuotient⁻¹ ^ basisShift q * expQuotient ^ basisShift q = 1 := by
    rw [← mul_pow, PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_expQuotient]; exact one_ne_zero),
      one_pow]
  simp only [termSeries, map_mul, map_prod, prod_mul_distrib]
  rw [mul_pow]
  linear_combination (PowerSeries.X ^ basisShift q * toHbar (laurentSeries (c q)) *
    (∏ x, toHbar (qPow (-(g x : ℚ) / 4))) * (∏ x, toHbar (reducedTransform (g x) (q x))) *
      (∏ x, toHbar (basisSeries (q x)))) * hu

include hdiv in
/-- The moments of the integrand are the sum of the series of the basis elements. -/
theorem coeff_moments_integrand (N : ℕ) :
    IsSummable (integrand g c) ∧
      PowerSeries.coeff N (moments (fun x => -2 / (g x : ℚ)) (integrand g c)) =
        PowerSeries.coeff N
          (toHbar (∑ q ∈ basisBox σ N, laurentSeries (c q) * ∏ x, termSeries (g x) (q x))) := by
  have h := coeff_moments_eq_sum (c := fun x => -2 / (g x : ℚ)) (R := integrand g c)
    (F := termIntegrand g c) (J := basisBox σ)
    (fun a b hab q hq => Fintype.mem_piFinset.2 fun x =>
      mem_range.2 ((mem_range.1 (Fintype.mem_piFinset.1 hq x)).trans_le (by omega)))
    (fun d => by rw [integrand, PowerSeries.coeff_mk]) (fun q => isSummable_termIntegrand hdiv q)
    fun q d e he => Fintype.mem_piFinset.2 fun x => mem_range.2 (by
      have := (degree_le_of_coeff_termIntegrand hdiv he).2 x; omega)
  refine ⟨h.1, ?_⟩
  rw [h.2, map_sum, map_sum]
  exact sum_congr rfl fun q _ => by rw [moments_termIntegrand hdiv]

end OhtsukiGauss

namespace Canon.SpatialFramedLink

variable {D : LinkDiagram}

open OhtsukiGauss in
/-- The series of the link times those of the unknots framed by the signs is, in `ħ`, the
Gaussian moments of the integrand. -/
theorem toHbar_expansionLimit_mul_eq_moments {g : D.Component → ℤ}
    (hg : ∀ x, g x ≠ 0) {c : (D.Component → ℕ) → ℤ[T;T⁻¹]}
    (hdiv : ∀ q x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * q x + 1 : ℕ) (q x) *
      qNat (isUnit_T (R := ℤ) 1).unit (q x + 1) ∣ c q) :
    toHbar (expansionLimit g c) * ∏ x, toHbar (termSeries (g x).sign 0) =
      moments (fun x => -2 / (g x : ℚ)) (integrand g c) := by
  classical
  ext N
  rw [(coeff_moments_integrand hdiv N).2, ← map_prod, ← map_mul]
  have hne : ∀ x, PowerSeries.constantCoeff (termSeries (g x).sign 0) ≠ 0 := fun x => by
    rw [constantCoeff_termSeries_zero]
    simp [hg x]
  have hsum : expansionSeries g c (N + 1) * ∏ x, termSeries (g x).sign 0 =
      ∑ q ∈ basisBox D.Component N, laurentSeries (c q) * ∏ x, termSeries (g x) (q x) := by
    rw [expansionSeries, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_assoc, ← prod_mul_distrib]
    exact congrArg _ (prod_congr rfl fun x _ => by
      rw [ratioSeries, mul_assoc, PowerSeries.inv_mul_cancel _ (hne x), mul_one])
  rw [← hsum, ← sub_eq_zero, ← map_sub, ← map_sub, ← sub_mul]
  refine PowerSeries.X_pow_dvd_iff.1 (X_pow_dvd_toHbar (Dvd.dvd.mul_right ?_ _)) N N.lt_succ_self
  refine PowerSeries.X_pow_dvd_iff.2 fun n hn => ?_
  rw [map_sub, expansionLimit, PowerSeries.coeff_mk, coeff_expansionSeries_eq hdiv hn, sub_self]

end Canon.SpatialFramedLink

end
