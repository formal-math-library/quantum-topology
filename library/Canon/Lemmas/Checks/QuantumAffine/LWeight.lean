/-
The eigenvalues of an ℓ-weight as expansions of a rational function.
-/
import Canon.Lemmas.Checks.QuantumAffine.Expansion
import Canon.Lemmas.QuantumAffine.HighestVectorMonomial
import Canon.QuantumGroup.QuantumAffineDrinfeldTuple
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# ℓ-weights as rational functions

In the sources the eigenvalues of the `φ^±_{i,n}` that belong to a monomial are the coefficients of
the expansions, at `u = 0` and at `u = ∞`, of the rational function
`q_i ^ (deg Q - deg R) Q(u / q_i) R(u q_i) / (Q(u q_i) R(u / q_i))`. The library gives them by
products of power series, and the eigenvalues on a highest ℓ-weight vector by equations between
power series and polynomials.

## Main definitions

* `Checks.QuantumAffine.lWeightFunction`: the rational function.
* `Checks.QuantumAffine.drinfeldFunction`: for `R = 1`, in the normalisation of Chari and Pressley,
  `q_i ^ deg P * P (u / q_i²) / P u`.

## Main results

* `Checks.QuantumAffine.lWeightEigenvalue_eq`: the eigenvalues of a monomial.
* `Checks.QuantumAffine.isHighestLWeightVector_iff`: highest ℓ-weight vectors, in the normalisation
  of Frenkel and Reshetikhin.
* `Checks.QuantumAffine.hasDrinfeldTuple_iff`: highest ℓ-weight modules, in the normalisation of
  Chari and Pressley.
-/

open Polynomial QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
  Checks.RationalFunction

open scoped LaurentSeries

namespace Checks.QuantumAffine

section Function

/-- The rational function `r ^ (deg Q - deg R) Q(u / r) R(u r) / (Q(u r) R(u / r))`. -/
noncomputable def lWeightFunction (r : ℂˣ) (Q R : ℂ[X]) : RatFunc ℂ :=
  RatFunc.C ((r ^ ((Q.natDegree : ℤ) - R.natDegree) : ℂˣ) : ℂ) *
    (algebraMap ℂ[X] (RatFunc ℂ) (Q.comp (C ((r⁻¹ : ℂˣ) : ℂ) * X) * R.comp (C (r : ℂ) * X)) /
      algebraMap ℂ[X] (RatFunc ℂ) (Q.comp (C (r : ℂ) * X) * R.comp (C ((r⁻¹ : ℂˣ) : ℂ) * X)))

variable (r : ℂˣ) {P Q R : ℂ[X]}

/-- The function for `R = 1` is `r ^ deg P * P (u / r) / P (u r)`. -/
theorem lWeightFunction_one (P : ℂ[X]) : lWeightFunction r P 1 =
    algebraMap ℂ[X] (RatFunc ℂ) (C ((r : ℂ) ^ P.natDegree) * P.comp (C ((r⁻¹ : ℂˣ) : ℂ) * X)) /
      algebraMap ℂ[X] (RatFunc ℂ) (P.comp (C (r : ℂ) * X)) := by
  rw [lWeightFunction, natDegree_one, Nat.cast_zero, sub_zero, zpow_natCast, one_comp, one_comp,
    mul_one, mul_one, map_mul, RatFunc.algebraMap_C, mul_div_assoc, Units.val_pow_eq_pow_val]

/-- The function of `Q` and `R` is the quotient of those of `Q` and of `R`. -/
theorem lWeightFunction_eq_div :
    lWeightFunction r Q R = lWeightFunction r Q 1 / lWeightFunction r R 1 := by
  rw [lWeightFunction_one, lWeightFunction_one, lWeightFunction, div_div_div_eq]
  simp only [map_mul, RatFunc.algebraMap_C, zpow_sub, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, map_inv₀]
  field_simp

/-- Multiplying the variable of a polynomial by a unit does not change the degree. -/
theorem natDegree_comp_C_mul_X (P : ℂ[X]) : (P.comp (C (r : ℂ) * X)).natDegree = P.natDegree := by
  rw [natDegree_comp, natDegree_C_mul_X _ r.ne_zero, mul_one]

/-- A polynomial with constant term `1` is not zero after its variable is multiplied by a unit. -/
theorem comp_C_mul_X_ne_zero (hP : P.coeff 0 = 1) : P.comp (C (r : ℂ) * X) ≠ 0 := fun h => by
  simpa [hP] using congrArg (coeff · 0) h

/-- A power series is the expansion at zero of `r ^ deg P * P (u / r) / P (u r)` exactly when it
satisfies the equation of the library. -/
theorem coe_eq_lWeightFunction_iff (hP : P.coeff 0 = 1) (f : PowerSeries ℂ) :
    (f : ℂ⸨X⸩) = (lWeightFunction r P 1 : ℂ⸨X⸩) ↔
      f * ((P.comp (C (r : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) =
        ((C ((r : ℂ) ^ P.natDegree) * P.comp (C ((r⁻¹ : ℂˣ) : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) := by
  rw [lWeightFunction_one, coe_eq_div_iff (comp_C_mul_X_ne_zero r hP)]

/-- The same for the expansion at infinity. -/
theorem coe_eq_atInfinity_lWeightFunction_iff (hP : P.coeff 0 = 1) (f : PowerSeries ℂ) :
    (f : ℂ⸨X⸩) = atInfinity ℂ (lWeightFunction r P 1) ↔
      f * (((P.comp (C (r : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ) =
        ((C ((r : ℂ) ^ P.natDegree) * (P.comp (C ((r⁻¹ : ℂˣ) : ℂ) * X)).reverse : ℂ[X]) :
          PowerSeries ℂ) := by
  rw [lWeightFunction_one, coe_eq_atInfinity_div_iff (comp_C_mul_X_ne_zero r hP),
    reverse_mul_of_domain, reverse_C]
  rw [natDegree_C_mul (pow_ne_zero _ r.ne_zero), natDegree_comp_C_mul_X, natDegree_comp_C_mul_X]

end Function

section Monomial

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ}

/-- The polynomial `∏ (1 - a u)` of a multiset of points. -/
noncomputable def pointPolynomial (μ : Multiset ℂˣ) : ℂ[X] :=
  (μ.map fun a : ℂˣ => 1 - Polynomial.C (a : ℂ) * X).prod

/-- The polynomial of a multiset of points has the constant term `1`. -/
theorem pointPolynomial_coeff_zero (μ : Multiset ℂˣ) : (pointPolynomial μ).coeff 0 = 1 := by
  rw [pointPolynomial, coeff_zero_eq_eval_zero, eval_multiset_prod, Multiset.map_map]
  simp

/-- The series of a product of variables `Y_{i,a}` are the expansions of the function of
`∏ (1 - a u)`. -/
theorem series_variablesAt (r : I → ℂˣ) (i : I) (μ : Multiset ℂˣ) :
    ((((monomialSeries r i (variablesAt i μ)).toMul : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : ℂ⸨X⸩) =
        (lWeightFunction (r i) (pointPolynomial μ) 1 : ℂ⸨X⸩) ∧
      ((((monomialSeriesInfty r i (variablesAt i μ)).toMul : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) :
        ℂ⸨X⸩) = atInfinity ℂ (lWeightFunction (r i) (pointPolynomial μ) 1) := by
  have h0 := pointPolynomial_coeff_zero μ
  set P := pointPolynomial μ with hP
  have h (A B : PowerSeries ℂ) (hB : PowerSeries.constantCoeff B ≠ 0) :
      ∃ f : PowerSeries ℂ, f * B = A :=
    ⟨A * B⁻¹, by rw [mul_assoc, PowerSeries.inv_mul_cancel _ hB, mul_one]⟩
  obtain ⟨f, hf⟩ := h ((Polynomial.C ((r i : ℂ) ^ P.natDegree) *
    P.comp (Polynomial.C (((r i)⁻¹ : ℂˣ) : ℂ) * X) : ℂ[X]) : PowerSeries ℂ)
    ((P.comp (Polynomial.C (r i : ℂ) * X) : ℂ[X]) : PowerSeries ℂ) (by simp [h0])
  obtain ⟨g, hg⟩ := h ((Polynomial.C ((r i : ℂ) ^ P.natDegree) *
    (P.comp (Polynomial.C (((r i)⁻¹ : ℂˣ) : ℂ) * X)).reverse : ℂ[X]) : PowerSeries ℂ)
    ((P.comp (Polynomial.C (r i : ℂ) * X)).reverse : PowerSeries ℂ)
    (by simpa using comp_C_mul_X_ne_zero (r i) h0)
  obtain ⟨h1, h2⟩ := eq_series_of_highest (r := r) (i := i) hP
    (Ψ := fun s => if s = 1 then f else g) (by simpa using hf) (by simpa using hg)
  rw [← h1, ← h2, coe_eq_lWeightFunction_iff _ h0, coe_eq_atInfinity_lWeightFunction_iff _ h0]
  exact ⟨by simpa using hf, by simpa using hg⟩

/-- The series at a node depend on the exponents of its variables alone. -/
theorem monomialSeries_congr (r : I → ℂˣ) {i : I} {m m' : I × ℂˣ →₀ ℤ}
    (h : ∀ a, m (i, a) = m' (i, a)) : monomialSeries r i m = monomialSeries r i m' ∧
      monomialSeriesInfty r i m = monomialSeriesInfty r i m' := by
  classical
  rw [← sub_eq_zero, ← map_sub, ← sub_eq_zero (b := monomialSeriesInfty r i m'), ← map_sub,
    ← (m - m').sum_single, map_finsuppSum, map_finsuppSum]
  have h0 (x : I × ℂˣ) (hx : x.1 = i) : (m - m') x = 0 := by
    subst hx
    exact sub_eq_zero.2 (h x.2)
  refine ⟨Finset.sum_eq_zero fun x _ => ?_, Finset.sum_eq_zero fun x _ => ?_⟩ <;>
    by_cases hx : x.1 = i
  · simp [h0 x hx]
  · simp [monomialSeries_single, hx]
  · simp [h0 x hx]
  · generalize (m - m') x = n
    simp [monomialSeriesInfty, invertPoints, monomialSeries_single, hx]

/-- The exponent of `Y_{i,a}` in the product of the variables at the points of a multiset is the
multiplicity of `a`. -/
theorem variablesAt_apply [DecidableEq I] (i : I) (μ : Multiset ℂˣ) (a : ℂˣ) :
    variablesAt i μ (i, a) = μ.count a := by
  induction μ using Multiset.induction_on with
  | empty => simp [variablesAt]
  | cons b μ ih =>
    rw [variablesAt, Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ← variablesAt, ih,
      Multiset.count_cons, Finsupp.single_apply]
    simp [eq_comm, add_comm]

/-- **The eigenvalues of a monomial**: when its variables at the node `i` are the
`∏_{a ∈ μ} Y_{i,a} ∏_{b ∈ ν} Y_{i,b}⁻¹`, its eigenvalues at the `φ^±_{i,n}` are the coefficients of
the expansions at zero and at infinity of the rational function of `Q = ∏_{a ∈ μ} (1 - a u)` and
`R = ∏_{b ∈ ν} (1 - b u)`. -/
theorem lWeightEigenvalue_eq {m : I × ℂˣ →₀ ℤ} {i : I} {μ ν : Multiset ℂˣ}
    (hm : ∀ a, m (i, a) = μ.count a - ν.count a) :
    ((PowerSeries.mk (lWeightEigenvalue C q m 1 i) : PowerSeries ℂ) : ℂ⸨X⸩) =
        (lWeightFunction (qPow C q i) (pointPolynomial μ) (pointPolynomial ν) : ℂ⸨X⸩) ∧
      ((PowerSeries.mk (lWeightEigenvalue C q m (-1) i) : PowerSeries ℂ) : ℂ⸨X⸩) =
        atInfinity ℂ (lWeightFunction (qPow C q i) (pointPolynomial μ) (pointPolynomial ν)) := by
  classical
  have h (a : ℂˣ) : m (i, a) = (variablesAt i μ - variablesAt i ν) (i, a) := by
    rw [hm, Finsupp.sub_apply, variablesAt_apply, variablesAt_apply]
  have hdiv (a b : (PowerSeries ℂ)ˣ) : (((a / b : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) : ℂ⸨X⸩) =
      ((a : PowerSeries ℂ) : ℂ⸨X⸩) / ((b : PowerSeries ℂ) : ℂ⸨X⸩) := by
    rw [eq_div_iff, ← map_mul, div_eq_mul_inv, Units.val_mul, Units.inv_mul_cancel_right]
    exact (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).2 b.ne_zero
  obtain ⟨h1, h2⟩ := monomialSeries_congr (qPow C q) h
  have hmk (s : ℤˣ) : PowerSeries.mk (lWeightEigenvalue C q m s i) =
      ((if s = 1 then monomialSeries (qPow C q) i m
        else monomialSeriesInfty (qPow C q) i m).toMul : (PowerSeries ℂ)ˣ) := by
    ext n
    rw [PowerSeries.coeff_mk, lWeightEigenvalue]
  rw [hmk, hmk, if_pos rfl, if_neg (by decide), h1, h2, AddMonoidHom.map_sub, AddMonoidHom.map_sub,
    toMul_sub, toMul_sub, hdiv, hdiv, (series_variablesAt _ i μ).1, (series_variablesAt _ i ν).1,
    (series_variablesAt _ i μ).2, (series_variablesAt _ i ν).2,
    lWeightFunction_eq_div (Q := pointPolynomial μ) (R := pointPolynomial ν), map_div₀, map_div₀]
  exact ⟨rfl, rfl⟩

end Monomial

section Vector

variable {I : Type*} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- **Highest ℓ-weight vectors of a tuple of polynomials**: the polynomials have constant term `1`,
and the vector is of highest ℓ-weight with numbers `Φ^±_{i,n}` that are the coefficients of
`q_i ^ deg P_i * P_i (u / q_i) / P_i (u q_i)` at zero and at infinity. -/
theorem isHighestLWeightVector_iff {P : I → ℂ[X]} {v : V} :
    IsHighestLWeightVector C q V P v ↔ (∀ i, (P i).coeff 0 = 1) ∧ ∃ Φ : ℤˣ → I → ℤ → ℂ,
      IsHighestLWeightVectorOf C q V Φ v ∧ ∀ i,
        ((PowerSeries.mk fun n => Φ 1 i n : PowerSeries ℂ) : ℂ⸨X⸩) =
          (lWeightFunction (qPow C q i) (P i) 1 : ℂ⸨X⸩) ∧
        ((PowerSeries.mk fun n => Φ (-1) i (-n) : PowerSeries ℂ) : ℂ⸨X⸩) =
          atInfinity ℂ (lWeightFunction (qPow C q i) (P i) 1) := by
  constructor
  · rintro ⟨h0, hc, hx, h⟩
    choose hP Ψ hΨ h1 h2 using h
    refine ⟨hP, fun s i n =>
        if 0 ≤ (s : ℤ) * n then PowerSeries.coeff ((s : ℤ) * n).toNat (Ψ i s) else 0,
      ⟨h0, hc, hx, fun s i n => ?_⟩, fun i => ⟨?_, ?_⟩⟩
    · dsimp only
      split_ifs with hn
      · rw [← hΨ, Int.toNat_of_nonneg hn, ← mul_assoc, Int.units_coe_mul_self, one_mul]
      · rw [phi, freePhi, if_neg hn, map_zero, zero_smul, zero_smul]
    · rw [coe_eq_lWeightFunction_iff _ (hP i), ← h1 i]
      congr 1
      ext n
      simp
    · rw [coe_eq_atInfinity_lWeightFunction_iff _ (hP i), ← h2 i]
      congr 1
      ext n
      simp
  · rintro ⟨hP, Φ, ⟨h0, hc, hx, h⟩, hΦ⟩
    refine ⟨h0, hc, hx, fun i => ⟨hP i, fun s => PowerSeries.mk fun n => Φ s i (s * n),
      fun s n => ?_, ?_, ?_⟩⟩
    · rw [h, PowerSeries.coeff_mk]
    · rw [← coe_eq_lWeightFunction_iff _ (hP i), ← (hΦ i).1]
      simp
    · rw [← coe_eq_atInfinity_lWeightFunction_iff _ (hP i), ← (hΦ i).2]
      simp

variable (C q) in
/-- The rational function `q_i ^ deg P * P (u / q_i²) / P u` of Chari and Pressley. -/
noncomputable def drinfeldFunction (i : I) (P : ℂ[X]) : RatFunc ℂ :=
  algebraMap ℂ[X] (RatFunc ℂ) (Polynomial.C ((qPow C q i : ℂ) ^ P.natDegree) *
      P.comp (Polynomial.C ((qPow C q i ^ (-2 : ℤ) : ℂˣ) : ℂ) * X)) /
    algebraMap ℂ[X] (RatFunc ℂ) P

/-- The function of Chari and Pressley in the normalisation of Frenkel and Reshetikhin. -/
theorem lWeightFunction_frPolynomial (i : I) (P : ℂ[X]) :
    lWeightFunction (qPow C q i) (frPolynomial C q i P) 1 = drinfeldFunction C q i P := by
  have h (s : ℂˣ) : (frPolynomial C q i P).comp (Polynomial.C (s : ℂ) * X) =
      P.comp (Polynomial.C (((qPow C q i)⁻¹ * s : ℂˣ) : ℂ) * X) := by
    rw [frPolynomial, comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, Units.val_mul]
  rw [lWeightFunction_one, drinfeldFunction, h, h, inv_mul_cancel, ← zpow_neg_one, ← zpow_add,
    frPolynomial, natDegree_comp_C_mul_X]
  simp

/-- **Drinfeld tuples**: a module has the tuple `P` of polynomials of constant term `1` exactly when
it is a highest ℓ-weight module and the coefficients `Φ^±_{i,n}` of its highest ℓ-weight are those
of `q_i ^ deg P_i * P_i (u / q_i²) / P_i u` at zero and at infinity. -/
theorem hasDrinfeldTuple_iff {P : I → ℂ[X]} :
    HasDrinfeldTuple C q V P ↔ IsDrinfeldTuple P ∧ IsTypeOne C q V ∧
      ∃ (Φ : ℤˣ → I → ℤ → ℂ) (v : V), IsHighestLWeightVectorOf C q V Φ v ∧
        Submodule.span (QuantumAffine C q) {v} = ⊤ ∧ ∀ i,
          ((PowerSeries.mk fun n => Φ 1 i n : PowerSeries ℂ) : ℂ⸨X⸩) =
            (drinfeldFunction C q i (P i) : ℂ⸨X⸩) ∧
          ((PowerSeries.mk fun n => Φ (-1) i (-n) : PowerSeries ℂ) : ℂ⸨X⸩) =
            atInfinity ℂ (drinfeldFunction C q i (P i)) := by
  refine and_congr_right fun hP => and_congr_right fun _ => ?_
  simp only [isHighestLWeightVector_iff, lWeightFunction_frPolynomial]
  constructor
  · rintro ⟨v, ⟨-, Φ, hv, hΦ⟩, hs⟩
    exact ⟨Φ, v, hv, hs, hΦ⟩
  · rintro ⟨Φ, v, hv, hs, hΦ⟩
    exact ⟨v, ⟨fun i => by simp [frPolynomial, hP i], Φ, hv, hΦ⟩, hs⟩

end Vector

end Checks.QuantumAffine
