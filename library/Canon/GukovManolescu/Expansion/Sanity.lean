import Canon.GukovManolescu.Expansion
import Canon.Algebra.LaurentPolynomial.BalancedExpansion.Sanity
import Canon.QHolonomic.RecurrencePolynomial
import Canon.Lemmas.QHolonomic.RecurrenceGenerators
import Canon.Published3.JonesFunction.Trefoil

/-!
# Tests of the two-variable series and its boundary value

The unknot, whose series `x^{1/2} - x^{-1/2}` is killed by the recursion of the quantum integers,
a series that is not, the right-handed trefoil, whose series is killed by the recursion of its
coloured Jones function, and its classical limit, whose coefficients are the signs `ε_m` of the
torus knot formula.  At `x = q^n` the operators act as on functions of `n`.
-/

namespace GukovManolescu.ExpansionTests

open scoped LaurentPolynomial
open LaurentPolynomial LaurentPolynomial.BalancedExpansionTests

/-- A power of `T = q^{1/2}` becomes a half-integral power of `q`. -/
theorem halfPowerSeries_C_mul_T (r : ℚ) (n : ℕ) :
    halfPowerSeries (C r * T n) = HahnSeries.single ((n : ℚ) / 2) r := by
  rw [halfPowerSeries, eval₂_C_mul_T, zpow_natCast, Units.val_pow_eq_pow_val]
  simp only [HahnSeries.single_pow, one_pow, HahnSeries.C_apply, HahnSeries.single_mul_single,
    zero_add, mul_one]
  congr 2
  rw [nsmul_eq_mul]
  ring

/-- The coefficients of the series: `f_m / 2` at `x^{m/2}`, minus that at `x^{-m/2}`, none at
integral powers of `x`. -/
theorem antisymmetrization_values (f : ℤ → HahnSeries ℚ ℚ) :
    antisymmetrization f 3 = (1 / 2 : ℚ) • f 3 ∧
      antisymmetrization f (-3) = -((1 / 2 : ℚ) • f 3) ∧ antisymmetrization f 2 = 0 ∧
      antisymmetrization f 0 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [antisymmetrization, Int.odd_iff]

/-- The series is odd under `x ↦ x⁻¹`. -/
theorem antisymmetrization_neg (f : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    antisymmetrization f (-k) = -antisymmetrization f k := by
  by_cases hk : Odd k
  · have h0 : k ≠ 0 := by rintro rfl; simp at hk
    rcases lt_or_gt_of_ne h0 with h | h
    · simp [antisymmetrization, hk, h, not_lt.2 h.le]
    · simp [antisymmetrization, hk, h, not_lt.2 h.le]
  · simp [antisymmetrization, hk]

/-- The operator is additive. -/
theorem operatorAction_add (α β : Polynomial (Polynomial ℚ[T;T⁻¹])) (φ : ℤ → HahnSeries ℚ ℚ)
    (k : ℤ) : operatorAction (α + β) φ k = operatorAction α φ k + operatorAction β φ k := by
  unfold operatorAction
  refine Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j a b => ?_
  exact Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i r s => by
    rw [map_add, add_mul, add_mul]

/-- A monomial `r x̂^i ŷ^j`: the coefficient at `x^{k/2}` comes from `x^{(k-2i)/2}`, which
`ŷ^j` multiplies by `q^{j(k-2i)/2}`. -/
theorem operatorAction_monomial (r : ℚ[T;T⁻¹]) (i j : ℕ) (φ : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    operatorAction (Polynomial.monomial j (Polynomial.monomial i r)) φ k =
      halfPowerSeries r * HahnSeries.single ((j : ℚ) * (k - 2 * i) / 2) (1 : ℚ) *
        φ (k - 2 * i) := by
  unfold operatorAction
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

/-- The recursion `T (x̂ - 1) ŷ - (T² x̂ - 1)` of the quantum integers, `T = q^{1/2}`. -/
noncomputable def unknotOperator : Polynomial (Polynomial ℚ[T;T⁻¹]) :=
  Polynomial.monomial 1 (Polynomial.monomial 1 (T 1)) +
    Polynomial.monomial 1 (Polynomial.monomial 0 (-T 1)) +
    Polynomial.monomial 0 (Polynomial.monomial 1 (-T 2)) +
    Polynomial.monomial 0 (Polynomial.monomial 0 1)

/-- The unknot's coefficients: `f_1 = 2` and `f_m = 0` for `m > 1`. -/
noncomputable def unknotCoefficients : ℤ → HahnSeries ℚ ℚ :=
  fun m => if m = 1 then HahnSeries.single 0 2 else 0

theorem antisymmetrization_unknot (k : ℤ) : antisymmetrization unknotCoefficients k =
    if k = 1 then HahnSeries.single 0 1 else if k = -1 then HahnSeries.single 0 (-1) else 0 := by
  have hs : (1 / 2 : ℚ) • HahnSeries.single (0 : ℚ) (2 : ℚ) = HahnSeries.single 0 1 := by
    ext e
    by_cases he : e = 0 <;> simp [he, HahnSeries.coeff_single_of_ne]
  by_cases h1 : k = 1
  · subst h1
    simp [antisymmetrization, unknotCoefficients, ← hs]
  by_cases h2 : k = -1
  · subst h2
    simp [antisymmetrization, unknotCoefficients, ← hs]
  rw [if_neg h1, if_neg h2, antisymmetrization]
  simp [unknotCoefficients, h1, show -k ≠ 1 by omega]

/-- The recursion of the unknot kills `x^{1/2} - x^{-1/2}`. -/
theorem operatorAction_unknot (k : ℤ) :
    operatorAction unknotOperator (antisymmetrization unknotCoefficients) k = 0 := by
  have hT : ∀ n : ℕ, halfPowerSeries (T n) = HahnSeries.single ((n : ℚ) / 2) 1 := fun n => by
    simpa using halfPowerSeries_C_mul_T 1 n
  have h1 := hT 1
  have h2 := hT 2
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2
  simp only [unknotOperator, operatorAction_add, operatorAction_monomial]
  simp only [map_neg, map_one, h1, h2, antisymmetrization_unknot, HahnSeries.single_zero_one,
    neg_mul]
  by_cases a : k = 3
  · subst a; simp [HahnSeries.single_mul_single]; norm_num
  by_cases b : k = 1
  · subst b; simp [HahnSeries.single_mul_single, ← HahnSeries.single_zero_one]; norm_num
  by_cases c : k = -1
  · subst c; simp [HahnSeries.single_mul_single, ← HahnSeries.single_zero_one]; norm_num
  simp [b, c, show k - 2 ≠ 1 by omega, show k - 2 ≠ -1 by omega]

/-- A non-example: it does not kill `x^{1/2}` alone. -/
theorem operatorAction_unknot_ne :
    operatorAction unknotOperator (fun k => if k = 1 then 1 else 0) 1 ≠ 0 := by
  have h1 : halfPowerSeries (T 1) = HahnSeries.single (1 / 2 : ℚ) 1 := by
    simpa using halfPowerSeries_C_mul_T 1 1
  simp only [unknotOperator, operatorAction_add, operatorAction_monomial]
  simp only [map_neg, map_one, h1]
  intro h
  have := congrArg (fun s : HahnSeries ℚ ℚ => s.coeff 0) h
  simp [HahnSeries.single_mul_single, ← HahnSeries.single_zero_one] at this
  norm_num [HahnSeries.coeff_single_of_ne] at this

/-- Values. `x̂ ŷ` sends `x^{1/2}` to `q^{1/2} x^{3/2}`, `ŷ²` sends `-x^{-1/2}` to
`-q^{-1} x^{-1/2}` and `T x̂` sends `x^{1/2}` to `q^{1/2} x^{3/2}`: `q x` is substituted, before the
power of `x` is raised. -/
theorem operatorAction_values :
    operatorAction (Polynomial.monomial 1 (Polynomial.monomial 1 1))
        (antisymmetrization unknotCoefficients) 3 = HahnSeries.single (1 / 2 : ℚ) 1 ∧
      operatorAction (Polynomial.monomial 2 (Polynomial.monomial 0 1))
        (antisymmetrization unknotCoefficients) (-1) = HahnSeries.single (-1 : ℚ) (-1) ∧
      operatorAction (Polynomial.monomial 0 (Polynomial.monomial 1 (T 1)))
        (antisymmetrization unknotCoefficients) 3 = HahnSeries.single (1 / 2 : ℚ) 1 := by
  have h1 : halfPowerSeries (T 1) = HahnSeries.single (1 / 2 : ℚ) 1 := by
    simpa using halfPowerSeries_C_mul_T 1 1
  simp only [operatorAction_monomial, h1]
  simp [antisymmetrization_unknot, HahnSeries.single_mul_single, ← HahnSeries.single_zero_one]
  norm_num

/-- The generators: `x̂` raises the power of `x` by one, and `ŷ` multiplies `x^{k/2}` by
`q^{k/2}`. -/
theorem operatorAction_generators (φ : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    operatorAction (Polynomial.C Polynomial.X) φ k = φ (k - 2) ∧
      operatorAction Polynomial.X φ k = HahnSeries.single ((k : ℚ) / 2) 1 * φ k := by
  constructor
  · simpa [Polynomial.monomial_one_one_eq_X] using operatorAction_monomial 1 1 0 φ k
  · simpa [Polynomial.monomial_one_one_eq_X] using operatorAction_monomial 1 0 1 φ k

/-- They satisfy `ŷ x̂ = q x̂ ŷ`. -/
theorem operatorAction_qCommute (φ : ℤ → HahnSeries ℚ ℚ) (k : ℤ) :
    operatorAction Polynomial.X (operatorAction (Polynomial.C Polynomial.X) φ) k =
      HahnSeries.single 1 1 *
        operatorAction (Polynomial.C Polynomial.X) (operatorAction Polynomial.X φ) k := by
  rw [(operatorAction_generators _ k).2, (operatorAction_generators φ k).1,
    (operatorAction_generators _ k).1, (operatorAction_generators φ (k - 2)).2, ← mul_assoc,
    HahnSeries.single_mul_single]
  congr 3
  · push_cast
    ring
  · norm_num

/-- The value at `x = q^n` of a series with finitely many terms. -/
noncomputable def valueAt (φ : ℤ → HahnSeries ℚ ℚ) (n : ℤ) : HahnSeries ℚ ℚ :=
  ∑ᶠ k : ℤ, HahnSeries.single ((k * n : ℚ) / 2) 1 * φ k

theorem val_zpow {t : (HahnSeries ℚ ℚ)ˣ} (ht : (t : HahnSeries ℚ ℚ) = HahnSeries.single (1 / 2) 1)
    (n : ℤ) :
    ((t ^ n : (HahnSeries ℚ ℚ)ˣ) : HahnSeries ℚ ℚ) = HahnSeries.single ((n : ℚ) / 2) 1 := by
  rw [Units.val_zpow_eq_zpow_val, ht]
  cases n with
  | ofNat n => simp [HahnSeries.single_pow, div_eq_mul_inv]
  | negSucc n =>
    rw [zpow_negSucc, HahnSeries.single_pow, HahnSeries.inv_single]
    simp [Int.negSucc_eq, div_eq_mul_inv]
    ring_nf

open Polynomial in
/-- At `x = q^n` the operator acts on values as the quantum torus acts on functions of `n`. -/
theorem valueAt_operatorAction {t : (HahnSeries ℚ ℚ)ˣ}
    (ht : (t : HahnSeries ℚ ℚ) = HahnSeries.single (1 / 2) 1) (α : ℚ[T;T⁻¹][X][X])
    {φ : ℤ → HahnSeries ℚ ℚ} (hφ : φ.support.Finite) :
    (operatorAction α φ).support.Finite ∧ valueAt (operatorAction α φ) =
      QHolonomic.torusAction t (QHolonomic.polynomialOperator t
        (α.map (mapRingHom halfPowerSeries))) (valueAt φ) := by
  have hQ (β : (HahnSeries ℚ ℚ)[X][X]) (n : ℤ) :
      QHolonomic.torusAction t (QHolonomic.polynomialOperator t β) (valueAt φ) n =
        β.sum fun j a => a.eval (HahnSeries.single (n : ℚ) 1) * valueAt φ (n + j) := by
    refine (QHolonomic.torusAction_polyOp t β (valueAt φ) n).trans ?_
    rw [val_zpow ht]
    simp
  have hadd (p q : ℚ[T;T⁻¹][X][X])
      (hp : (operatorAction p φ).support.Finite ∧ valueAt (operatorAction p φ) =
        QHolonomic.torusAction t (QHolonomic.polynomialOperator t
          (p.map (mapRingHom halfPowerSeries))) (valueAt φ))
      (hq : (operatorAction q φ).support.Finite ∧ valueAt (operatorAction q φ) =
        QHolonomic.torusAction t (QHolonomic.polynomialOperator t
          (q.map (mapRingHom halfPowerSeries))) (valueAt φ)) :
      (operatorAction (p + q) φ).support.Finite ∧ valueAt (operatorAction (p + q) φ) =
        QHolonomic.torusAction t (QHolonomic.polynomialOperator t
          ((p + q).map (mapRingHom halfPowerSeries))) (valueAt φ) := by
    have h1 : operatorAction (p + q) φ = operatorAction p φ + operatorAction q φ :=
      funext fun k => operatorAction_add p q φ k
    refine ⟨h1 ▸ (hp.1.union hq.1).subset (Function.support_add _ _), funext fun n => ?_⟩
    rw [hQ, Polynomial.map_add, Polynomial.sum_add_index _ _ _ (by simp) (by simp [add_mul]), ← hQ,
      ← hQ, ← hp.2, ← hq.2, h1]
    simp only [valueAt, Pi.add_apply, mul_add]
    exact finsum_add_distrib (hp.1.subset (Function.support_mul_subset_right _ _))
      (hq.1.subset (Function.support_mul_subset_right _ _))
  induction α using Polynomial.induction_on' with
  | add p q hp hq => exact hadd p q hp hq
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq => exact map_add (monomial j) p q ▸ hadd _ _ hp hq
    | monomial i r =>
      have h1 : operatorAction (monomial j (monomial i r)) φ = fun k : ℤ => halfPowerSeries r *
          HahnSeries.single ((j : ℚ) * (k - 2 * i) / 2) (1 : ℚ) * φ (k - 2 * i) :=
        funext fun k => operatorAction_monomial r i j φ k
      refine ⟨?_, funext fun n => ?_⟩
      · rw [h1]
        exact (hφ.preimage (sub_left_injective (b := (2 * i : ℤ))).injOn).subset
          (Function.support_mul_subset_right _ _)
      · rw [hQ, map_monomial, sum_monomial_index _ _ (by simp), coe_mapRingHom, map_monomial,
          eval_monomial, h1, valueAt, ← finsum_comp_equiv (Equiv.addRight (2 * i : ℤ)), valueAt,
          mul_finsum]
        refine finsum_congr fun k => ?_
        have h2 : HahnSeries.single (((k + 2 * i : ℤ) * n : ℚ) / 2) (1 : ℚ) *
            HahnSeries.single ((j : ℚ) * ((k + 2 * i : ℤ) - 2 * i) / 2) 1 =
            HahnSeries.single (n : ℚ) 1 ^ i *
              HahnSeries.single ((k * (n + j : ℤ) : ℚ) / 2) 1 := by
          rw [HahnSeries.single_pow, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
          congr 2
          · push_cast
            ring
          · simp
        rw [Equiv.coe_addRight, add_sub_cancel_right, mul_assoc, mul_left_comm,
          ← mul_assoc _ _ (φ k), h2, mul_assoc, mul_assoc]

/-- The unknot's boundary value is `x^{1/2} - x^{-1/2}`. -/
theorem boundaryCoeff_unknot (k : ℤ) :
    boundaryCoeff 1 (fun j => if j = 0 then 1 else 0) 0 k =
      (T 1 - T (-1) : ℚ[T;T⁻¹]).coeff k := by
  simp [boundaryCoeff, balancedExpansion_one_right]

/-- Value. Over the constant `2` the coefficient at `x^{-1/2}` is `-1/2`. -/
theorem boundaryCoeff_two : boundaryCoeff 2 (fun _ => 1) 0 (-1) = -1 / 2 := by
  have hT : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
    simpa using expansionAtOrigin_C_mul_T 1 e
  have h2 : (2 : LaurentSeries ℚ)⁻¹ = HahnSeries.single 0 (1 / 2) := by
    rw [← map_ofNat (HahnSeries.C : ℚ →+* LaurentSeries ℚ) 2, ← map_inv₀, HahnSeries.C_apply]
    norm_num
  simp [boundaryCoeff, balancedExpansion, hT, map_ofNat, div_eq_mul_inv, h2,
    HahnSeries.single_mul_single, HahnSeries.coeff_single_of_ne, add_mul, sub_mul]
  norm_num

/-- Value. In order `1` the power of the constant `2` is three and the numerator is `P_1`: the
coefficient at `x^{1/2}` is `2⁻³ / 1 = 1/8`. -/
theorem boundaryCoeff_two_order_one :
    boundaryCoeff 2 (fun j => if j = 1 then 1 else 0) 1 1 = 1 / 8 := by
  have hT : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
    simpa using expansionAtOrigin_C_mul_T 1 e
  have h2 : ((2 : LaurentSeries ℚ) ^ 3)⁻¹ = HahnSeries.single 0 (1 / 8) := by
    rw [← map_ofNat (HahnSeries.C : ℚ →+* LaurentSeries ℚ) 2, ← map_pow, ← map_inv₀,
      HahnSeries.C_apply]
    norm_num
  simp [boundaryCoeff, balancedExpansion, hT, map_ofNat, div_eq_mul_inv, h2,
    HahnSeries.single_mul_single, HahnSeries.coeff_single_of_ne, add_mul, sub_mul]
  norm_num

/-- Value. Over the constant `2` with numerators `1` the coefficient of `h^r x^{1/2}` is
`2^{-(2r+1)}` in every order `r`: no factorial of `r` enters. -/
theorem boundaryCoeff_two_every_order (r : ℕ) :
    boundaryCoeff 2 (fun _ => 1) r 1 = 1 / 2 ^ (2 * r + 1) := by
  have hT : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
    simpa using expansionAtOrigin_C_mul_T 1 e
  have h2 : ((2 : LaurentSeries ℚ) ^ (2 * r + 1))⁻¹ =
      HahnSeries.single 0 (1 / 2 ^ (2 * r + 1)) := by
    rw [← map_ofNat (HahnSeries.C : ℚ →+* LaurentSeries ℚ) 2, ← map_pow, ← map_inv₀,
      HahnSeries.C_apply, one_div]
  simp only [boundaryCoeff, balancedExpansion, map_one, mul_one, map_pow, map_ofNat, map_sub,
    invert_T, neg_neg, hT, div_eq_mul_inv, h2, sub_mul, HahnSeries.single_mul_single]
  simp [HahnSeries.coeff_single_of_ne]
  ring

/-- The signs of the trefoil: period `12`, `-1` at `1, 11` and `1` at `5, 7`. -/
def trefoilSign (n : ℕ) : ℚ :=
  if n % 12 = 1 ∨ n % 12 = 11 then -1 else if n % 12 = 5 ∨ n % 12 = 7 then 1 else 0

/-- The series `∑_{n} ε_n T^n` of the signs. -/
noncomputable def trefoilSeries : LaurentSeries ℚ :=
  HahnSeries.ofPowerSeries ℤ ℚ (PowerSeries.mk trefoilSign)

theorem coeff_trefoilSeries (n : ℕ) : trefoilSeries.coeff (n : ℤ) = trefoilSign n := by
  simp [trefoilSeries, HahnSeries.ofPowerSeries_apply_coeff]

theorem coeff_trefoilSeries_neg {k : ℤ} (hk : k < 0) : trefoilSeries.coeff k = 0 := by
  rw [trefoilSeries, HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
  rintro ⟨n, hn⟩
  simp at hn
  omega

theorem single_mul_coeff (d k : ℤ) :
    (HahnSeries.single d (1 : ℚ) * trefoilSeries).coeff k = trefoilSeries.coeff (k - d) := by
  conv_lhs => rw [show k = (k - d) + d by ring]
  rw [HahnSeries.coeff_single_mul_add, one_mul]

theorem mul_trefoilSeries :
    expansionAtOrigin (T 2 - 1 + T (-2)) * trefoilSeries = expansionAtOrigin (T 1 - T (-1)) := by
  have h : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
    simpa using expansionAtOrigin_C_mul_T 1 e
  ext k
  simp only [map_add, map_sub, map_one, h, add_mul, sub_mul, one_mul, HahnSeries.coeff_add,
    HahnSeries.coeff_sub, single_mul_coeff, sub_neg_eq_add]
  rcases lt_or_ge k 2 with hk | hk
  · rcases lt_or_ge k (-2) with hk' | hk'
    · rw [coeff_trefoilSeries_neg (by omega), coeff_trefoilSeries_neg (by omega),
        coeff_trefoilSeries_neg (by omega), HahnSeries.coeff_single_of_ne (by omega),
        HahnSeries.coeff_single_of_ne (by omega)]
      ring
    · have a := coeff_trefoilSeries 0; have b := coeff_trefoilSeries 1
      have c := coeff_trefoilSeries 2; have d := coeff_trefoilSeries 3
      simp [trefoilSign] at a b c d
      interval_cases k <;>
        simp [coeff_trefoilSeries_neg, HahnSeries.coeff_single_of_ne, a, b, c, d]
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) + 2 := ⟨(k - 2).toNat, by omega⟩
    rw [HahnSeries.coeff_single_of_ne (by omega), HahnSeries.coeff_single_of_ne (by omega),
      sub_self, show (n : ℤ) + 2 - 2 = ((n : ℕ) : ℤ) by ring,
      show (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) by push_cast; ring,
      show ((n + 2 : ℕ) : ℤ) + 2 = ((n + 4 : ℕ) : ℤ) by push_cast; ring,
      coeff_trefoilSeries, coeff_trefoilSeries, coeff_trefoilSeries]
    have h1 : (n + 2) % 12 = (n % 12 + 2) % 12 := by omega
    have h2 : (n + 4) % 12 = (n % 12 + 4) % 12 := by omega
    have h3 := Nat.mod_lt n (show 12 > 0 by norm_num)
    unfold trefoilSign
    rw [h1, h2]
    generalize n % 12 = r at h3
    interval_cases r <;> norm_num

theorem eval₂_trefoil : eval₂ ((C : ℚ →+* ℚ[T;T⁻¹]).comp (Int.castRingHom ℚ)) (isUnit_T 2).unit
    (T 1 - 1 + T (-1) : ℤ[T;T⁻¹]) = T 2 - 1 + T (-2) := by
  have h : (((isUnit_T (R := ℚ) 2).unit⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) = T (-2) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec, ← T_add]; simp)
  simp [eval₂_T, h]

/-- At `q = 1` the trefoil's series has the coefficients `ε_m / 2` of the torus knot formula, odd
under `x ↦ x⁻¹`: `-1/2` at `x^{1/2}`, `1/2` at `x^{5/2}`, `0` at `x^{3/2}`. -/
theorem boundaryCoeff_trefoil (P : ℕ → ℚ[T;T⁻¹]) (hP : P 0 = 1) (m : ℕ) (hm : 0 < m) :
    boundaryCoeff (T 1 - 1 + T (-1)) P 0 (m : ℤ) = trefoilSign m / 2 := by
  have hne : expansionAtOrigin (T 2 - 1 + T (-2)) ≠ 0 := fun h0 => by
    have hT : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
      simpa using expansionAtOrigin_C_mul_T 1 e
    have := congrArg (fun s : LaurentSeries ℚ => s.coeff 2) h0
    simp [hT] at this
  have hi : invert (T 1 - T (-1) : ℚ[T;T⁻¹]) = -(T 1 - T (-1)) := by
    simp [map_sub]
  have hi2 : invert (T 2 - 1 + T (-2) : ℚ[T;T⁻¹]) = T 2 - 1 + T (-2) := by
    simp [map_sub, map_add]; ring
  rw [boundaryCoeff, hP, map_one, mul_one, eval₂_trefoil, show 2 * 0 + 1 = 1 from rfl, pow_one,
    balancedExpansion, hi, hi2, map_neg, neg_div (expansionAtOrigin (T 2 - 1 + T (-2))),
    show expansionAtOrigin (T 1 - T (-1)) / expansionAtOrigin (T 2 - 1 + T (-2)) = trefoilSeries by
      rw [div_eq_iff hne, mul_comm, mul_trefoilSeries],
    HahnSeries.coeff_neg, coeff_trefoilSeries, coeff_trefoilSeries_neg (by omega)]
  ring

/-- Value. In order `1` the trefoil's series `2 (x^{1/2} - x^{-1/2}) Δ(x)⁻³` begins at
`x^{5/2}`, with the coefficient `-1`, and has nothing at `x^{3/2}`. -/
theorem boundaryCoeff_trefoil_order_one (P : ℕ → ℚ[T;T⁻¹]) (hP : P 1 = C 2) :
    boundaryCoeff (T 1 - 1 + T (-1)) P 1 5 = -1 ∧
      boundaryCoeff (T 1 - 1 + T (-1)) P 1 3 = 0 := by
  have hT : ∀ e : ℤ, expansionAtOrigin (T e) = HahnSeries.single e (1 : ℚ) := fun e => by
    simpa using expansionAtOrigin_C_mul_T 1 e
  let p : PowerSeries ℚ := 1 - PowerSeries.X ^ 2 + PowerSeries.X ^ 4
  let g : PowerSeries ℚ := 2 * (PowerSeries.X ^ 2 - 1) * (p ^ 3)⁻¹
  have hp0 : PowerSeries.constantCoeff (p ^ 3) ≠ 0 := by simp [p]
  have hg : g * p ^ 3 = 2 * (PowerSeries.X ^ 2 - 1) := by
    rw [mul_assoc, PowerSeries.inv_mul_cancel _ hp0, mul_one]
  have hd : expansionAtOrigin (T 2 - 1 + T (-2)) =
      HahnSeries.single (-2 : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ p := by
    simp [p, hT, mul_add, mul_sub, HahnSeries.single_mul_single, ← HahnSeries.single_zero_one]
    abel
  have hn : expansionAtOrigin ((T 1 - T (-1)) * C 2) =
      HahnSeries.single (-1 : ℤ) (1 : ℚ) *
        HahnSeries.ofPowerSeries ℤ ℚ (2 * (PowerSeries.X ^ 2 - 1)) := by
    rw [map_ofNat, mul_comm]
    simp [hT, map_ofNat, mul_left_comm (HahnSeries.single (-1 : ℤ) (1 : ℚ)), mul_sub,
      HahnSeries.single_mul_single]
    ring
  have hd0 : expansionAtOrigin ((T 2 - 1 + T (-2)) ^ 3) ≠ 0 := by
    rw [map_pow, hd]
    refine pow_ne_zero _ (mul_ne_zero (by simp) fun h => ?_)
    have := congrArg PowerSeries.constantCoeff (HahnSeries.ofPowerSeries_injective
      (h.trans (map_zero (HahnSeries.ofPowerSeries ℤ ℚ)).symm))
    simp [p] at this
  have hq : expansionAtOrigin ((T 1 - T (-1)) * C 2) /
      expansionAtOrigin ((T 2 - 1 + T (-2)) ^ 3) =
        HahnSeries.single (5 : ℤ) (1 : ℚ) * HahnSeries.ofPowerSeries ℤ ℚ g := by
    rw [div_eq_iff hd0, hn, map_pow, hd, ← hg, map_mul, map_pow, mul_pow, mul_mul_mul_comm,
      HahnSeries.single_pow, HahnSeries.single_mul_single]
    norm_num
  have hi : invert ((T 1 - T (-1)) * C 2 : ℚ[T;T⁻¹]) = -((T 1 - T (-1)) * C 2) := by
    simp [map_sub]; ring
  have hi2 : invert ((T 2 - 1 + T (-2)) ^ 3 : ℚ[T;T⁻¹]) = (T 2 - 1 + T (-2)) ^ 3 := by
    rw [map_pow]; congr 1; simp [map_sub, map_add]; ring
  have hz : ∀ j : ℤ, j < 0 → (HahnSeries.ofPowerSeries ℤ ℚ g).coeff j = 0 := fun j hj => by
    rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    simp at hn
    omega
  have h0 : (HahnSeries.ofPowerSeries ℤ ℚ g).coeff (0 : ℤ) = -2 := by
    simpa [g, p, map_ofNat] using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) g 0
  have e : ∀ k : ℤ, boundaryCoeff (T 1 - 1 + T (-1)) P 1 k =
      ((HahnSeries.ofPowerSeries ℤ ℚ g).coeff (k - 5) -
        (HahnSeries.ofPowerSeries ℤ ℚ g).coeff (-k - 5)) / 2 := fun k => by
    rw [boundaryCoeff, hP, eval₂_C, eval₂_trefoil, show 2 * 1 + 1 = 3 from rfl, balancedExpansion,
      hi, hi2, map_neg, neg_div (expansionAtOrigin ((T 2 - 1 + T (-2)) ^ 3)), hq,
      HahnSeries.coeff_neg]
    nth_rw 1 [show k = k - 5 + 5 by ring]
    nth_rw 1 [show -k = -k - 5 + 5 by ring]
    rw [HahnSeries.coeff_single_mul_add, HahnSeries.coeff_single_mul_add]
    ring
  refine ⟨?_, ?_⟩
  · rw [e, sub_self, h0, hz _ (by norm_num)]
    norm_num
  · rw [e, hz _ (by norm_num), hz _ (by norm_num)]
    norm_num

/-- Value. A polynomial numerator is read at `x`, whose half powers are counted: with `P_0 = x`
the series is `x^{3/2} - x^{1/2}`. -/
theorem boundaryCoeff_linear :
    boundaryCoeff 1 (fun _ => T 1) 0 3 = 1 ∧ boundaryCoeff 1 (fun _ => T 1) 0 1 = -1 ∧
      boundaryCoeff 1 (fun _ => T 1) 0 (-1) = 0 := by
  have hc : ∀ i l : ℤ, (T i : ℚ[T;T⁻¹]).coeff l = if l = i then 1 else 0 := fun i l => by
    rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [eq_comm]
  have h : ∀ k, boundaryCoeff 1 (fun _ => T 1) 0 k = (T 3 - T 1 : ℚ[T;T⁻¹]).coeff k := fun k => by
    rw [boundaryCoeff, show 2 * 0 + 1 = 1 from rfl, pow_one, map_one, balancedExpansion_one_right,
      eval₂_T, zpow_one, IsUnit.unit_spec, sub_mul, ← T_add, ← T_add]
    norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [h, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hc]

open Polynomial in
/-- The recursion `(T¹¹x⁵ - T⁹x³) ŷ² - (T¹⁰x⁵ - T⁴x³ - T²x² + 1) ŷ + (T - T⁷x²)` of the right-handed
trefoil, `T = q^{1/2}`. -/
noncomputable def trefoilOperator : ℚ[T;T⁻¹][X][X] :=
  Polynomial.C (Polynomial.C (T 11) * X ^ 5 - Polynomial.C (T 9) * X ^ 3) * X ^ 2 -
    Polynomial.C (Polynomial.C (T 10) * X ^ 5 - Polynomial.C (T 4) * X ^ 3 -
      Polynomial.C (T 2) * X ^ 2 + 1) * X + Polynomial.C (Polynomial.C (T 1) -
        Polynomial.C (T 7) * X ^ 2)

open Polynomial in
/-- Up to the unit `t¹⁸` it is the recurrence polynomial of the coloured Jones function of the knot,
written in `t = q^{1/4}` and `M`, `x = M²`. -/
theorem trefoilOperator_eq {R : Type*} [CommRing R] [Algebra ℚ R] (t : Rˣ) :
    trefoilOperator.map (eval₂RingHom (Polynomial.C.comp
        (LaurentPolynomial.eval₂ (algebraMap ℚ R) (t ^ 2))) (X ^ 2)) =
      Polynomial.C (Polynomial.C ((t : R) ^ 18)) *
        Published3.JonesFunction.trefoilRecurrence t := by
  have h0 : (Polynomial.C (Polynomial.C (t : R)) : R[X][X]) *
      Polynomial.C (Polynomial.C ((t⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
  have h (n : ℕ) : (Polynomial.C (Polynomial.C (t : R)) : R[X][X]) ^ n *
      Polynomial.C (Polynomial.C ((t⁻¹ : Rˣ) : R)) ^ n = 1 := by rw [← mul_pow, h0, one_pow]
  simp [trefoilOperator, Published3.JonesFunction.trefoilRecurrence]
  linear_combination X * h 18 -
    X * Polynomial.C X ^ 6 * Polynomial.C (Polynomial.C (t : R)) ^ 8 * h 10 -
    X * Polynomial.C X ^ 4 * Polynomial.C (Polynomial.C (t : R)) ^ 4 * h 14 -
    Polynomial.C (Polynomial.C (t : R)) ^ 2 * h 16 +
    Polynomial.C (Polynomial.C (t : R)) ^ 14 * Polynomial.C X ^ 4 * h 4

/-- The coefficients `f_m = ε_m q^{(m² + 23) / 24}` of the right-handed trefoil, `m > 0`. -/
noncomputable def trefoilCoefficients (m : ℤ) : HahnSeries ℚ ℚ :=
  HahnSeries.single (((m : ℚ) ^ 2 + 23) / 24) (trefoilSign m.natAbs)

theorem antisymmetrization_trefoil (k : ℤ) : antisymmetrization trefoilCoefficients k =
    HahnSeries.single (((k : ℚ) ^ 2 + 23) / 24) (k.sign * trefoilSign k.natAbs / 2) := by
  have h2 (e a : ℚ) : HahnSeries.single e (a / 2) = (1 / 2 : ℚ) • HahnSeries.single e a := by
    ext i
    by_cases hi : i = e <;> simp [hi, HahnSeries.coeff_single_of_ne, div_eq_inv_mul]
  by_cases hk : Odd k
  · rcases lt_or_ge 0 k with h | h
    · simp [antisymmetrization, trefoilCoefficients, hk, h, h.not_gt, h2, Int.sign_eq_one_of_pos h]
    · have h0 : k < 0 := h.lt_of_ne fun h0 => by simp [h0] at hk
      simp [antisymmetrization, trefoilCoefficients, hk, h0, h0.not_gt, h2,
        Int.sign_eq_neg_one_of_neg h0]
  · have h3 : trefoilSign k.natAbs = 0 := by
      rw [Int.odd_iff] at hk
      rw [trefoilSign, if_neg (by omega), if_neg (by omega)]
    simp [antisymmetrization, hk, h3]

theorem trefoilSign_add (n : ℕ) : trefoilSign (n + 6) = -trefoilSign n := by
  have h1 : (n + 6) % 12 = (n % 12 + 6) % 12 := by omega
  have h2 := Nat.mod_lt n (show 12 > 0 by norm_num)
  unfold trefoilSign
  rw [h1]
  generalize n % 12 = r at h2
  interval_cases r <;> norm_num

theorem sign_mul_trefoilSign_add (k : ℤ) :
    k.sign * trefoilSign k.natAbs / 2 + (k - 6).sign * trefoilSign (k - 6).natAbs / 2 =
      if k = 1 then -1 else if k = 5 then 1 else 0 := by
  rcases lt_or_ge 6 k with h | h
  · rw [Int.sign_eq_one_of_pos (by omega), Int.sign_eq_one_of_pos (by omega),
      show k.natAbs = (k - 6).natAbs + 6 by omega, trefoilSign_add, if_neg (by omega),
      if_neg (by omega)]
    ring
  rcases lt_or_ge k 0 with h0 | h0
  · rw [Int.sign_eq_neg_one_of_neg h0, Int.sign_eq_neg_one_of_neg (by omega),
      show (k - 6).natAbs = k.natAbs + 6 by omega, trefoilSign_add, if_neg (by omega),
      if_neg (by omega)]
    ring
  · interval_cases k <;> norm_num [trefoilSign, show Int.sign 5 = 1 from rfl]

/-- The recursion kills the series of the right-handed trefoil. -/
theorem operatorAction_trefoil (k : ℤ) :
    operatorAction trefoilOperator (antisymmetrization trefoilCoefficients) k = 0 := by
  set φ := antisymmetrization trefoilCoefficients with hφ
  -- the shift by `x³` is, up to two terms, minus the identity
  let D : ℤ → HahnSeries ℚ ℚ := fun k => φ k + HahnSeries.single (((k : ℚ) - 3) / 2) 1 * φ (k - 6)
  have hD (k : ℤ) : D k = HahnSeries.single (((k : ℚ) ^ 2 + 23) / 24)
      (if k = 1 then -1 else if k = 5 then 1 else 0) := by
    rw [← sign_mul_trefoilSign_add, HahnSeries.single_add]
    simp only [D, hφ, antisymmetrization_trefoil, HahnSeries.single_mul_single, one_mul]
    congr 3
    push_cast
    ring
  have h1 : operatorAction trefoilOperator φ k =
      (HahnSeries.single (((k : ℚ) - 2) / 2) 1 - HahnSeries.single (7 / 2 : ℚ) 1) * D (k - 4) -
        (HahnSeries.single ((k : ℚ) / 2) 1 - HahnSeries.single (1 / 2 : ℚ) 1) * D k := by
    have hm (r : ℚ) (n i j : ℕ) (l : ℤ) (a : ℚ) (hl : k - 2 * i = l)
        (ha : (n : ℚ) / 2 + j * l / 2 = a) :
        operatorAction (Polynomial.monomial j (Polynomial.monomial i (C r * T n))) φ k =
          HahnSeries.single a r * φ l := by
      rw [operatorAction_monomial, halfPowerSeries_C_mul_T, HahnSeries.single_mul_single, mul_one,
        hl, ← ha, ← hl]
      push_cast
      rfl
    have h2 : trefoilOperator =
        Polynomial.monomial 2 (Polynomial.monomial 5 (C 1 * T (11 : ℕ))) +
        Polynomial.monomial 2 (Polynomial.monomial 3 (C (-1) * T (9 : ℕ))) +
        Polynomial.monomial 1 (Polynomial.monomial 5 (C (-1) * T (10 : ℕ))) +
        Polynomial.monomial 1 (Polynomial.monomial 3 (C 1 * T (4 : ℕ))) +
        Polynomial.monomial 1 (Polynomial.monomial 2 (C 1 * T (2 : ℕ))) +
        Polynomial.monomial 1 (Polynomial.monomial 0 (C (-1) * T (0 : ℕ))) +
        Polynomial.monomial 0 (Polynomial.monomial 2 (C (-1) * T (7 : ℕ))) +
        Polynomial.monomial 0 (Polynomial.monomial 0 (C 1 * T (1 : ℕ))) := by
      simp [trefoilOperator, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    have hs (a b c : ℚ) (h : a + b = c) : HahnSeries.single a (1 : ℚ) * HahnSeries.single b 1 =
        HahnSeries.single c 1 := by rw [HahnSeries.single_mul_single, h, mul_one]
    simp only [h2, operatorAction_add]
    rw [hm 1 11 5 2 (k - 10) (k - 9 / 2) (by ring) (by push_cast; ring),
      hm (-1) 9 3 2 (k - 6) (k - 3 / 2) (by ring) (by push_cast; ring),
      hm (-1) 10 5 1 (k - 10) (k / 2) (by ring) (by push_cast; ring),
      hm 1 4 3 1 (k - 6) ((k - 2) / 2) (by ring) (by push_cast; ring),
      hm 1 2 2 1 (k - 4) ((k - 2) / 2) (by ring) (by push_cast; ring),
      hm (-1) 0 0 1 k (k / 2) (by ring) (by push_cast; ring),
      hm (-1) 7 2 0 (k - 4) (7 / 2) (by ring) (by push_cast; ring),
      hm 1 1 0 0 k (1 / 2) (by ring) (by push_cast; ring)]
    simp only [D, HahnSeries.single_neg, show k - 4 - 6 = k - 10 by ring]
    push_cast
    linear_combination -φ (k - 10) * hs ((k - 2) / 2) ((k - 4 - 3) / 2) (k - 9 / 2) (by ring) +
      φ (k - 10) * hs (7 / 2) ((k - 4 - 3) / 2) (k / 2) (by ring) +
      φ (k - 6) * hs (k / 2) ((k - 3) / 2) (k - 3 / 2) (by ring) -
      φ (k - 6) * hs (1 / 2) ((k - 3) / 2) ((k - 2) / 2) (by ring)
  rw [h1, hD, hD]
  by_cases a : k = 1
  · subst a
    norm_num
  by_cases b : k = 5
  · subst b
    norm_num [sub_mul, HahnSeries.single_mul_single]
  by_cases c : k = 9
  · subst c
    norm_num
  · simp [a, b, show k - 4 ≠ 1 by omega, show k - 4 ≠ 5 by omega]

end GukovManolescu.ExpansionTests
