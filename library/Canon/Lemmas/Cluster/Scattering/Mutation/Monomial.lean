/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.ExchangeMatrix
import Canon.Lemmas.Cluster.ExchangeType
import Canon.Lemmas.Cluster.Scattering.Mutation.Shear
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.Cluster.Scattering.SeriesRatPower
import Mathlib.Algebra.BigOperators.Finprod

/-!
# The exchange relation on series in the coordinates of two adjacent seeds

The series of an exponent on the two sides of the hyperplane of `e k` differ on each layer of
degrees with the same coordinates off `k` by a power of `1 + z ^ p*(e k)`. If the series on the
side of the mutated seed is finite, reflected, then the series on the other side is finite, and
the exchange relation carries the sum of the monomials of one to that of the other.

## Main definitions

* `Cluster.scaledMatrix`: an exchange matrix in the coordinates of the walls.
* `Cluster.exchangeShift`: the shifts of a side in the coordinates of `M°`.

## Main statements

* `Cluster.scaledMatrix_matrixMutation`;
* `Cluster.finsum_monomial_eq_of_crossing`.
-/

noncomputable section

open Matrix Finset

namespace Cluster

/-! ### One layer -/

/-- A coefficient of a natural power of `1 + X` is a binomial number. -/
theorem coeff_one_add_X_pow (p i : ℕ) :
    PowerSeries.coeff i ((1 + PowerSeries.X : PowerSeries ℚ) ^ p) = (p.choose i : ℚ) := by
  rw [← Polynomial.coeff_one_add_X_pow ℚ p i, ← Polynomial.coeff_coe, Polynomial.coe_pow,
    Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_X]

/-- Sequences with a natural one that differ by an integral power of `1 + X`, the other one
finite: both are finite, and their values at a point differ by this power. -/
theorem eval_eq_of_crossing {A C : ℕ → ℚ} {H : ℤ} {N : ℕ} (hA : ∀ i, ∃ a : ℕ, A i = a)
    (hC : ∀ l, N < l → C l = 0)
    (h : ∀ l, C l = ∑ i ∈ range (l + 1),
      PowerSeries.coeff i (ratPower (1 + PowerSeries.X) (H : ℚ)) * A (l - i)) :
    ((∀ l, C l = 0) → ∀ i, A i = 0) ∧ (∀ i, N + H.natAbs < i → A i = 0) ∧
      ∀ (F : Type*) [Field F] [Algebra ℚ F] (u : F), 1 + u ≠ 0 → ∀ L, N + H.natAbs < L →
        ∑ i ∈ range L, algebraMap ℚ F (A i) * u ^ i =
          (1 + u) ^ (-H) * ∑ l ∈ range (N + 1), algebraMap ℚ F (C l) * u ^ l := by
  classical
  have hone : PowerSeries.constantCoeff (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by simp
  set p := H.toNat with hp
  set q := (-H).toNat with hq
  have hser : PowerSeries.mk C = ratPower (1 + PowerSeries.X) (H : ℚ) * PowerSeries.mk A := by
    ext l
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, h]
    exact Finset.sum_congr rfl fun i _ => by rw [PowerSeries.coeff_mk]
  have hpq : (1 + PowerSeries.X : PowerSeries ℚ) ^ p * PowerSeries.mk A =
      (1 + PowerSeries.X) ^ q * PowerSeries.mk C := by
    have hHq : (H : ℚ) + (q : ℚ) = (p : ℚ) := by
      have : H + (q : ℤ) = p := by omega
      exact_mod_cast this
    rw [hser, ← mul_assoc, ← ratPower_natCast hone p, ← hHq, ← ratPower_natCast hone q,
      ← ratPower_add hone, add_comm (q : ℚ)]
  have hvanish : (∀ l, C l = 0) → ∀ i, A i = 0 := fun h0 i => by
    have h1 : PowerSeries.mk C = 0 := by ext l; simp [h0]
    rw [h1, mul_zero, mul_eq_zero] at hpq
    rcases hpq with h2 | h2
    · exact absurd (congrArg PowerSeries.constantCoeff h2) (by simp)
    · simpa using congrArg (PowerSeries.coeff i) h2
  have hbound : ∀ i, N + H.natAbs < i → A i = 0 := by
    intro i hi
    have hcoeff := congrArg (PowerSeries.coeff i) hpq
    simp only [PowerSeries.coeff_mul, coeff_one_add_X_pow, PowerSeries.coeff_mk] at hcoeff
    rw [Finset.sum_eq_zero (s := antidiagonal i) (f := fun x => (q.choose x.1 : ℚ) * C x.2)
      fun x hx => ?_] at hcoeff
    · have hnn : ∀ x ∈ antidiagonal i, (0 : ℚ) ≤ (p.choose x.1 : ℚ) * A x.2 := fun x _ => by
        obtain ⟨a, ha⟩ := hA x.2
        rw [ha]
        positivity
      simpa using (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hcoeff (0, i) (by simp)
    · have := mem_antidiagonal.1 hx
      rcases lt_or_ge q x.1 with hq' | hq'
      · rw [Nat.choose_eq_zero_of_lt hq', Nat.cast_zero, zero_mul]
      · rw [hC x.2 (by omega), mul_zero]
  refine ⟨hvanish, hbound, fun F _ _ u hu L hL => ?_⟩
  set PA : Polynomial ℚ := ∑ i ∈ range L, Polynomial.monomial i (A i) with hPA
  set PC : Polynomial ℚ := ∑ l ∈ range (N + 1), Polynomial.monomial l (C l) with hPC
  have hcoe : ∀ (f : ℕ → ℚ) (M : ℕ), (∀ i, M ≤ i → f i = 0) →
      ((∑ i ∈ range M, Polynomial.monomial i (f i) : Polynomial ℚ) : PowerSeries ℚ) =
        PowerSeries.mk f := fun f M hM => by
    ext i
    rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, PowerSeries.coeff_mk]
    simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with hi
    · rfl
    · exact (hM i (not_lt.1 hi)).symm
  have hpoly : (1 + Polynomial.X : Polynomial ℚ) ^ p * PA = (1 + Polynomial.X) ^ q * PC := by
    refine Polynomial.coe_injective ℚ ?_
    push_cast
    rw [hcoe A L fun i hi => hbound i (by omega), hcoe C (N + 1) fun i hi => hC i (by omega)]
    exact hpq
  have heval := congrArg (Polynomial.aeval u) hpoly
  simp only [map_mul, map_pow, map_add, map_one, Polynomial.aeval_X, hPA, hPC, map_sum,
    Polynomial.aeval_monomial] at heval
  have hH : -H = (q : ℤ) - p := by omega
  rw [hH, zpow_sub₀ hu, zpow_natCast, zpow_natCast, div_mul_eq_mul_div, ← heval,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]

/-! ### Exchange matrices in the coordinates of the walls -/

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The matrix of fixed data with the multipliers `d` of an exchange matrix, in the coordinates
of the walls. -/
def scaledMatrix (d : ι → ℕ+) (B : Matrix ι ex ℤ) : Matrix ι ex ℤ :=
  Matrix.of fun i j => dualBasisPoint d (fun a => B a j) i

/-- The scaled matrix is the matrix in the scaled coordinates. -/
theorem scaledMatrix_mulVec (d : ι → ℕ+) (B : Matrix ι ex ℤ) (v : ex → ℤ) :
    scaledMatrix d B *ᵥ v = dualBasisPoint d (B *ᵥ v) := by
  funext i
  simp only [scaledMatrix, mulVec, dotProduct, of_apply, dualBasisPoint, Finset.mul_sum, mul_assoc]

/-- An exchange matrix skew-symmetrised by the multipliers scales to a skew-symmetric one. -/
theorem scaledMatrix_skew {d : ι → ℕ+} {B : Matrix ι ex ℤ}
    (hB : ∀ i j : ex, ((d j : ℕ) : ℤ) * B i j = -(((d i : ℕ) : ℤ) * B j i)) (i j : ex) :
    scaledMatrix d B i j = -scaledMatrix d B j i := by
  have hi : ((d i : ℕ) : ℤ) * ((multiplierLcm d / d i : ℕ) : ℤ) = multiplierLcm d := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i)]
  have hj : ((d j : ℕ) : ℤ) * ((multiplierLcm d / d j : ℕ) : ℤ) = multiplierLcm d := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (coe_dvd_multiplierLcm d j)]
  refine mul_left_cancel₀ (mul_ne_zero (Nat.cast_ne_zero.2 (d i).ne_zero)
    (Nat.cast_ne_zero.2 (d j).ne_zero) : ((d i : ℕ) : ℤ) * ((d j : ℕ) : ℤ) ≠ 0) ?_
  simp only [scaledMatrix, of_apply, dualBasisPoint]
  linear_combination (((d j : ℕ) : ℤ) * B i j) * hi + (((d i : ℕ) : ℤ) * B j i) * hj +
    (multiplierLcm d : ℤ) * hB i j

/-- An exchange matrix with multipliers `1` off the exchangeable indices scales to the matrix of
fixed data with these multipliers. -/
theorem hasMultipliers_scaledMatrix {d : ι → ℕ+} (hd : ∀ i ∉ ex, d i = 1) {B : Matrix ι ex ℤ}
    (hB : ∀ i j : ex, ((d j : ℕ) : ℤ) * B i j = -(((d i : ℕ) : ℤ) * B j i)) :
    HasMultipliers (scaledMatrix d B) d := by
  intro i j
  have hi : ((d i : ℕ) : ℤ) * ((multiplierLcm d / d i : ℕ) : ℤ) = multiplierLcm d := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (coe_dvd_multiplierLcm d i)]
  have hcol : ∀ (a : ι) (b : ex), (multiplierLcm d : ℤ) ∣ (d a : ℕ) * scaledMatrix d B a b :=
    fun a b => isMultiplierExponent_dualBasisPoint d (fun c => B c b) a
  refine ⟨hcol i j, ?_⟩
  by_cases hie : i ∈ ex
  · lift i to ex using hie
    rw [scaledMatrix_skew hB i j, mul_neg, dvd_neg]
    exact hcol j i
  · simp only [scaledMatrix, of_apply, dualBasisPoint]
    rw [hd i hie, PNat.one_coe, Nat.cast_one] at hi
    rw [hd i hie, PNat.one_coe]
    refine ⟨((d j : ℕ) : ℤ) * B i j, ?_⟩
    linear_combination (((d j : ℕ) : ℤ) * B i j) * hi

variable [DecidableEq ι] {d : ι → ℕ+} {B : Matrix ι ex ℤ}

/-- The positive parts of `e` times the column `k` of an exchange matrix. -/
def exchangeShift (B : Matrix ι ex ℤ) (k : ex) (e : ℤ) (i : ι) : ℕ :=
  (e * B i k).toNat

omit [DecidableEq ι] in
/-- The shifts of a side in the coordinates of the walls. -/
theorem mutationShift_mul_scaledMatrix (hM : HasMultipliers (scaledMatrix d B) d) (k : ex)
    (e : ℤ) (i : ι) :
    (mutationShift (scaledMatrix d B) d k e i : ℤ) * ((multiplierLcm d / d k : ℕ) : ℤ) =
      ((multiplierLcm d / d i : ℕ) : ℤ) * (exchangeShift B k e i : ℤ) := by
  have hk : ((d k : ℕ) : ℤ) * ((multiplierLcm d / d k : ℕ) : ℤ) = multiplierLcm d := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (coe_dvd_multiplierLcm d k)]
  obtain ⟨b, hb⟩ := (hM i k).2
  have hD : (0 : ℤ) < multiplierLcm d := by
    exact_mod_cast Nat.pos_of_ne_zero (multiplierLcm_ne_zero d)
  rw [mutationShift, hb, Int.mul_ediv_cancel_left _ hD.ne', exchangeShift, Int.toNat_eq_max,
    Int.toNat_eq_max]
  refine mul_left_cancel₀ (Nat.cast_ne_zero.2 (d k).ne_zero : ((d k : ℕ) : ℤ) ≠ 0) ?_
  simp only [scaledMatrix, of_apply, dualBasisPoint] at hb
  rw [mul_left_comm, hk, ← mul_assoc, max_mul_of_nonneg _ _ hD.le, mul_max_of_nonneg _ _
    (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)), zero_mul, mul_zero]
  congr 1
  linear_combination -e * hb

/-- The shear of a side in the coordinates of `M°` is that of the coordinates of the walls. -/
theorem dualBasisPoint_shearPoint_exchangeShift (hM : HasMultipliers (scaledMatrix d B) d) (k : ex)
    (e : ℤ) (w : ι → ℤ) :
    dualBasisPoint d (shearPoint (k : ι) (exchangeShift B k e) w) =
      shearPoint (k : ι) (mutationShift (scaledMatrix d B) d k e) (dualBasisPoint d w) := by
  funext i
  rcases eq_or_ne i (k : ι) with rfl | h
  · simp [dualBasisPoint]
  · rw [shearPoint_of_ne h, dualBasisPoint, dualBasisPoint, shearPoint_of_ne h, mul_add,
      ← mul_assoc, ← mutationShift_mul_scaledMatrix hM k e i, mul_assoc]
    rfl

omit [DecidableEq ι] [Fintype ι] in
/-- The shifts of the negative side. -/
theorem exchangeShift_neg_one (B : Matrix ι ex ℤ) (k : ex) :
    exchangeShift B k (-1) = fun i => (-B i k).toNat := by
  funext i
  rw [exchangeShift, neg_one_mul]

/-- Matrix mutation is the shear of the scaled matrix. -/
theorem scaledMatrix_matrixMutation (hB : ∀ i j : ex, scaledMatrix d B i j = -scaledMatrix d B j i)
    (hM : HasMultipliers (scaledMatrix d B) d) (k : ex) :
    scaledMatrix d (matrixMutation (fun j : ex => (j : ι)) B k) =
      shearMatrix (scaledMatrix d B) k (mutationShift (scaledMatrix d B) d k (-1)) := by
  ext i j
  by_cases h : i = k ∨ j = k
  · simp only [scaledMatrix, shearMatrix, of_apply, dualBasisPoint, if_pos h,
      matrixMutation_of_eq _ B k i j h, mul_neg]
  · obtain ⟨hi, hj⟩ := not_or.1 h
    have h1 := mutationShift_mul_scaledMatrix hM k (-1) i
    have h2 := mutationShift_mul_scaledMatrix hM k (-1) (j : ι)
    have h3 := hB j k
    have hk : ((multiplierLcm d / d k : ℕ) : ℤ) ≠ 0 := multiplierLcm_div_ne_zero d k
    simp only [exchangeShift_neg_one] at h1 h2
    simp only [scaledMatrix, of_apply, dualBasisPoint] at h3
    have h4 : (mutationShift (scaledMatrix d B) d k (-1) j : ℤ) = max (B k j) 0 := by
      refine mul_left_cancel₀ hk ?_
      rw [mul_comm, h2, Int.toNat_eq_max, mul_max_of_nonneg _ _ (Int.natCast_nonneg _),
        mul_max_of_nonneg _ _ (Int.natCast_nonneg _)]
      congr 1
      linear_combination -h3
    simp only [scaledMatrix, shearMatrix, of_apply, dualBasisPoint, if_neg h] at h1 h4 ⊢
    rw [matrixMutation_of_ne _ B k i j hi hj, h4]
    rw [Int.toNat_eq_max] at h1
    have hmax : max (B i k) 0 = B i k + max (-B i k) 0 := by omega
    have hmax' : max (-B k j) 0 = max (B k j) 0 - B k j := by omega
    rw [hmax, hmax']
    linear_combination -(B k j) * h1

/-! ### The exchange relation -/

omit [DecidableEq ι] in
/-- Adding exponents multiplies monomials. -/
theorem prod_zpow_add {F : Type*} [Field F] {x : ι → F} (hx : ∀ i, x i ≠ 0) (a b : ι → ℤ) :
    ∏ i, x i ^ (a + b) i = (∏ i, x i ^ a i) * ∏ i, x i ^ b i := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (hx i) _ _

/-- The monomials of a mutated family. -/
theorem prod_zpow_update {F : Type*} [Field F] {x : ι → F} (hx : ∀ i, x i ≠ 0) (k : ex)
    (hkk : B k k = 0) {y : F}
    (hy : x k * y = ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) (w : ι → ℤ) :
    ∏ i, Function.update x k y i ^ w i =
      (∏ i, x i ^ shearPoint (k : ι) (fun i => (-B i k).toNat) w i) *
        (1 + ∏ i, x i ^ B i k) ^ w k := by
  have hsplit : ∀ i, x i ^ (B i k).toNat = x i ^ B i k * x i ^ (-B i k).toNat := fun i => by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx i), Int.toNat_eq_max, Int.toNat_eq_max]
    congr 1
    omega
  have hy' : y = (∏ i, x i ^ (-B i k).toNat) * (1 + ∏ i, x i ^ B i k) / x k := by
    rw [eq_div_iff (hx k), mul_comm y, hy, Finset.prod_congr rfl fun i _ => hsplit i,
      Finset.prod_mul_distrib]
    ring
  have h1 : ∏ i ∈ univ.erase (k : ι), Function.update x k y i ^ w i =
      ∏ i ∈ univ.erase (k : ι), x i ^ w i :=
    Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h2 : ∏ i ∈ univ.erase (k : ι), x i ^ shearPoint (k : ι) (fun i => (-B i k).toNat) w i =
      (∏ i ∈ univ.erase (k : ι), x i ^ w i) * (∏ i, x i ^ (-B i k).toNat) ^ w k := by
    rw [← Finset.prod_erase (s := univ) (a := (k : ι)) (f := fun i => x i ^ (-B i k).toNat)
      (by simp [hkk]), ← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [shearPoint_of_ne (Finset.ne_of_mem_erase hi), zpow_add₀ (hx i), ← zpow_natCast (x i),
      ← _root_.zpow_mul]
  rw [← Finset.mul_prod_erase _ (fun i => Function.update x k y i ^ w i)
      (Finset.mem_univ (k : ι)),
    ← Finset.mul_prod_erase _ (fun i => x i ^ shearPoint (k : ι) _ w i) (Finset.mem_univ (k : ι)),
    h1, h2, Function.update_self, shearPoint_self, hy', div_zpow, mul_zpow, _root_.zpow_neg,
    div_eq_mul_inv]
  ring

/-- If the reflected series is finite and differs from the natural series by the crossing of
`e k`, then the series is finite and the exchange relation carries one sum to the other. -/
theorem finsum_monomial_eq_of_crossing (hB : ∀ i j : ex, scaledMatrix d B i j = -scaledMatrix d B j i)
    (hM : HasMultipliers (scaledMatrix d B) d) (k : ex) {s : ℕ} {g g' : ι → ℤ}
    (hg : dualBasisPoint d g' =
      shearPoint (k : ι) (mutationShift (scaledMatrix d B) d k (-1)) (dualBasisPoint d g) +
        fun i => (s : ℤ) * scaledMatrix d B i k)
    {θ θ' : (ex →₀ ℕ) → ℚ} (hnat : ∀ ν, ∃ a : ℕ, θ ν = a) (hfin : (Function.support θ').Finite)
    (hsupp : ∀ ν, shearBound (mutationShift (scaledMatrix d B) d k (-1)) ν + s < ν k → θ' ν = 0)
    (hcross : ∀ ν,
      (if ν k ≤ shearBound (mutationShift (scaledMatrix d B) d k (-1)) ν + s then
        θ' (shearDegree k (mutationShift (scaledMatrix d B) d k (-1)) s ν) else 0) =
      ∑ i ∈ range (ν k + 1),
        PowerSeries.coeff i (ratPower (1 + PowerSeries.X) ((g + B *ᵥ (Nat.cast ∘ ν)) k : ℚ)) *
          θ (ν.update k (ν k - i)))
    {F : Type*} [Field F] [Algebra ℚ F] {x : ι → F} (hx : ∀ i, x i ≠ 0) {y : F} (hy0 : y ≠ 0)
    (hy : x k * y = ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat) :
    (Function.support θ).Finite ∧
      ∑ᶠ ν, algebraMap ℚ F (θ ν) * ∏ i, x i ^ (g + B *ᵥ (Nat.cast ∘ ν)) i =
        ∑ᶠ ν, algebraMap ℚ F (θ' ν) * ∏ i, Function.update x k y i ^
          (g' + matrixMutation (fun j : ex => (j : ι)) B k *ᵥ (Nat.cast ∘ ν)) i := by
  classical
  set c := mutationShift (scaledMatrix d B) d k (-1) with hc
  have hck : c k = 0 := mutationShift_self hB d k _
  have hkk : B k k = 0 := by
    have h : ((multiplierLcm d / d k : ℕ) : ℤ) * B k k = 0 := by
      have := hB k k
      simp only [scaledMatrix, of_apply, dualBasisPoint] at this
      omega
    exact (mul_eq_zero.1 h).resolve_left (multiplierLcm_div_ne_zero d k)
  set u : F := ∏ i, x i ^ B i k with hu
  have hu0 : 1 + u ≠ 0 := fun h0 => by
    have hsum : ∏ i, x i ^ (B i k).toNat + ∏ i, x i ^ (-B i k).toNat =
        (∏ i, x i ^ (-B i k).toNat) * (1 + u) := by
      rw [hu, mul_one_add, ← Finset.prod_mul_distrib, add_comm]
      refine congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx i), Int.toNat_eq_max, Int.toNat_eq_max]
      congr 1
      omega
    rw [hsum, h0, mul_zero, mul_eq_zero] at hy
    exact hy.elim (hx k) hy0
  set E : (ex →₀ ℕ) → ι → ℤ := fun ν => g + B *ᵥ (Nat.cast ∘ ν) with hE
  set N : (ex →₀ ℕ) → ℕ := fun μ => shearBound c μ + s with hN
  -- the layers
  set lay : (ex →₀ ℕ) → ℕ → (ex →₀ ℕ) := fun μ i => μ.update k i with hlay
  have hEadd : ∀ μ i, E (lay μ i) = E (lay μ 0) + fun a => (i : ℤ) * B a k := by
    intro μ i
    have hv : (Nat.cast ∘ lay μ i : ex → ℤ) = (Nat.cast ∘ lay μ 0) + Pi.single k (i : ℤ) := by
      funext j
      rcases eq_or_ne j k with rfl | hj
      · simp [hlay]
      · simp [hlay, hj]
    funext a
    simp only [hE, hv, mulVec_add, Matrix.mulVec_single, Pi.add_apply, Pi.smul_apply,
      Matrix.col_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    ring
  have hEk : ∀ μ i, E (lay μ i) k = E (lay μ 0) k := fun μ i => by
    rw [hEadd, Pi.add_apply, hkk, mul_zero, add_zero]
  have hbound : ∀ μ i, shearBound c (lay μ i) = shearBound c μ := fun μ i =>
    shearBound_update hck μ i
  have hrefl : ∀ μ i, shearDegree k c s (lay μ i) = lay μ (N μ - i) := fun μ i => by
    ext j
    rcases eq_or_ne j k with rfl | hj
    · simp [hlay, hN, shearBound_update hck]
    · rw [shearDegree_of_ne hj]
      simp [hlay, Function.update_of_ne hj]
  have hlayer := fun μ => eval_eq_of_crossing (A := fun i => θ (lay μ i))
    (C := fun i => if i ≤ N μ then θ' (lay μ (N μ - i)) else 0) (H := E (lay μ 0) k) (N := N μ)
    (fun i => hnat _) (fun l hl => if_neg (not_le.2 hl)) fun l => by
      have h := hcross (lay μ l)
      have hk' : (lay μ l) k = l := by simp [hlay]
      rw [hk', hbound, hrefl] at h
      refine h.trans (Finset.sum_congr rfl fun i _ => ?_)
      show PowerSeries.coeff i (ratPower _ ((E (lay μ l) k : ℤ) : ℚ)) * _ = _
      rw [hEk]
      congr 2
      ext j
      rcases eq_or_ne j k with rfl | hj <;> simp [*]
  -- the finite set of layers
  set M := hfin.toFinset.image fun ν => lay ν 0
  set L := M.sup (fun μ => N μ + (E (lay μ 0) k).natAbs) + 1 with hLdef
  have hlay0 : ∀ ν, lay (lay ν 0) (ν k) = ν := fun ν => by
    ext j
    rcases eq_or_ne j k with rfl | hj
    · simp [hlay]
    · simp [hlay]
  have hlaylay : ∀ μ i i', lay (lay μ i) i' = lay μ i' := fun μ i i' => by
    ext j
    rcases eq_or_ne j k with rfl | hj
    · simp [hlay]
    · simp [hlay, Function.update_of_ne hj]
  have hN0 : ∀ ν, N (lay ν 0) = shearBound c ν + s := fun ν => by simp only [hN, hbound]
  have hsubθ : ∀ ν, θ ν ≠ 0 → lay ν 0 ∈ M ∧ ν k < L := by
    intro ν hν
    have hmem : lay ν 0 ∈ M := by
      by_contra hnot
      refine hν ?_
      rw [← hlay0 ν]
      refine (hlayer (lay ν 0)).1 (fun l => ?_) (ν k)
      split_ifs
      · by_contra hne
        refine hnot (Finset.mem_image.2 ⟨_, hfin.mem_toFinset.2 hne, ?_⟩)
        rw [hlaylay, hlaylay]
      · rfl
    refine ⟨hmem, Nat.lt_succ_of_le (le_trans (not_lt.1 fun hlt => hν ?_)
      (Finset.le_sup (f := fun μ => N μ + (E (lay μ 0) k).natAbs) hmem))⟩
    rw [← hlay0 ν]
    exact (hlayer (lay ν 0)).2.1 _ hlt
  have hsubθ' : ∀ ν, θ' ν ≠ 0 → lay ν 0 ∈ M ∧ ν k < L := by
    intro ν hν
    have hmem : lay ν 0 ∈ M := Finset.mem_image.2 ⟨ν, hfin.mem_toFinset.2 hν, rfl⟩
    refine ⟨hmem, Nat.lt_succ_of_le (le_trans (not_lt.1 fun hlt => hν (hsupp ν ?_))
      (Finset.le_sup (f := fun μ => N μ + (E (lay μ 0) k).natAbs) hmem))⟩
    have := hN0 ν
    omega
  set S := (M ×ˢ range L).image fun p => lay p.1 p.2 with hS
  have hsub : ∀ f : (ex →₀ ℕ) → ℚ, (∀ ν, f ν ≠ 0 → lay ν 0 ∈ M ∧ ν k < L) →
      Function.support f ⊆ S := fun f hf ν hν => Finset.mem_coe.2 (Finset.mem_image.2
        ⟨(lay ν 0, ν k), Finset.mem_product.2 ⟨(hf ν hν).1, Finset.mem_range.2 (hf ν hν).2⟩,
          hlay0 ν⟩)
  refine ⟨S.finite_toSet.subset (hsub θ hsubθ), ?_⟩
  have hinj : Set.InjOn (fun p : (ex →₀ ℕ) × ℕ => lay p.1 p.2) ↑(M ×ˢ range L) := by
    intro p hp p' hp' heq
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 (Finset.mem_product.1 hp).1
    obtain ⟨a', -, ha'⟩ := Finset.mem_image.1 (Finset.mem_product.1 hp').1
    refine Prod.ext ?_ ?_
    · have h := congrArg (fun ν => lay ν 0) heq
      simp only [hlaylay] at h
      rwa [← ha, ← ha', hlaylay, hlaylay, ha, ha'] at h
    · simpa [hlay] using DFunLike.congr_fun heq k
  have hsum : ∀ (f : (ex →₀ ℕ) → ℚ) (P : (ex →₀ ℕ) → F),
      (∀ ν, f ν ≠ 0 → lay ν 0 ∈ M ∧ ν k < L) →
      ∑ᶠ ν, algebraMap ℚ F (f ν) * P ν =
        ∑ μ ∈ M, ∑ i ∈ range L, algebraMap ℚ F (f (lay μ i)) * P (lay μ i) := by
    intro f P hf
    rw [finsum_eq_sum_of_support_subset _ (s := S) fun ν hν => hsub f hf fun h0 => ?_,
      hS, Finset.sum_image hinj, Finset.sum_product]
    exact hν (by simp [h0])
  rw [hsum θ _ hsubθ, hsum θ' _ hsubθ']
  refine Finset.sum_congr rfl fun μ hμ => ?_
  obtain ⟨ν₀, -, rfl⟩ := Finset.mem_image.1 hμ
  set μ := lay ν₀ 0
  have hNL : N μ + (E (lay μ 0) k).natAbs < L :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun μ => N μ + (E (lay μ 0) k).natAbs) hμ)
  have hpowu : ∀ i, ∏ a, x a ^ E (lay μ i) a = (∏ a, x a ^ E (lay μ 0) a) * u ^ i := by
    intro i
    rw [hEadd, prod_zpow_add hx, hu, ← Finset.prod_pow]
    refine congrArg _ (Finset.prod_congr rfl fun a _ => ?_)
    rw [mul_comm, zpow_mul, zpow_natCast]
  calc ∑ i ∈ range L, algebraMap ℚ F (θ (lay μ i)) * ∏ a, x a ^ E (lay μ i) a
      = (∏ a, x a ^ E (lay μ 0) a) *
          ∑ i ∈ range L, algebraMap ℚ F (θ (lay μ i)) * u ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hpowu]; ring
    _ = (∏ a, x a ^ E (lay μ 0) a) * ((1 + u) ^ (-(E (lay μ 0) k)) *
          ∑ l ∈ range (N μ + 1), algebraMap ℚ F (θ' (lay μ (N μ - l))) * u ^ l) := by
        rw [(hlayer μ).2.2 F u hu0 L hNL]
        refine congrArg _ (congrArg _ (Finset.sum_congr rfl fun l hl => ?_))
        rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hl))]
    _ = ∑ l ∈ range (N μ + 1), algebraMap ℚ F (θ' (lay μ (N μ - l))) *
          ((∏ a, x a ^ E (lay μ l) a) * (1 + u) ^ (-(E (lay μ 0) k))) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hpowu l]; ring
    _ = ∑ l ∈ range (N μ + 1), algebraMap ℚ F (θ' (lay μ l)) *
          ∏ a, Function.update x k y a ^
            (g' + matrixMutation (fun j : ex => (j : ι)) B k *ᵥ (Nat.cast ∘ lay μ l)) a := by
        rw [← Finset.sum_range_reflect]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hl' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
        rw [show N μ + 1 - 1 - l = N μ - l by omega, show N μ - (N μ - l) = l by omega]
        congr 1
        set w := g' + matrixMutation (fun j : ex => (j : ι)) B k *ᵥ (Nat.cast ∘ lay μ l) with hw
        have hσ : shearPoint (k : ι) (fun i => (-B i k).toNat) w = E (lay μ (N μ - l)) := by
          refine dualBasisHom_injective d ?_
          show dualBasisPoint d _ = dualBasisPoint d _
          have hle : lay μ (N μ - l) k ≤ shearBound c (lay μ (N μ - l)) + s := by
            rw [hbound, show lay μ (N μ - l) k = N μ - l by simp [hlay]]
            exact Nat.sub_le _ _
          have h := shearPoint_add_wallExponent hB hck hg hle
          rw [hrefl, show N μ - (N μ - l) = l by omega] at h
          rw [← exchangeShift_neg_one, dualBasisPoint_shearPoint_exchangeShift hM,
            show dualBasisPoint d w = dualBasisPoint d g' + wallExponent
              (shearMatrix (scaledMatrix d B) k c) (lay μ l) by
              rw [← scaledMatrix_matrixMutation hB hM k, wallExponent, scaledMatrix_mulVec]
              exact map_add (dualBasisHom d) _ _,
            ← h, shearPoint_shearPoint, wallExponent, scaledMatrix_mulVec]
          exact (map_add (dualBasisHom d) _ _).symm
        rw [prod_zpow_update hx k hkk hy, hσ]
        congr 2
        have := congrFun hσ k
        rw [shearPoint_self, hEk] at this
        rw [← this, neg_neg]
    _ = _ := by
        refine Finset.sum_subset (fun l hl => Finset.mem_range.2 ?_) fun l _ hl => ?_
        · have := Finset.mem_range.1 hl
          omega
        · rw [hsupp (lay μ l) ?_, map_zero, zero_mul]
          rw [hbound, show lay μ l k = l by simp [hlay]]
          have := Finset.mem_range.not.1 hl
          show N μ < l
          omega

end Cluster
