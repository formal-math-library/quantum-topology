/-
Coloured Jones polynomials divided by their lowest monomial.
-/
import Canon.ColoredJones.Tail.Normalisation
import Canon.Lemmas.LinkPoly.QDegree
import Mathlib.Algebra.Field.GeomSum

/-!
# Division by the lowest monomial

Garoufalidis and Lê divide a Laurent polynomial in `q ^ (1 / 2)` by its lowest monomial and get a
polynomial in `q`.  `LinkPoly.IsLowestNormalisation` says this of a rational function of the bracket
variable `A`, where `q ^ (1 / 2)` is `A ^ (-2)`.  Here it is compared with the division in the ring
of Laurent polynomials in `q ^ (1 / 2)`, and the value of the unknot is worked out.

## Main results

* `Checks.JonesStability.isLowestNormalisation_iff`
* `Checks.JonesStability.isLowestNormalisation_unknot`
-/

open LaurentPolynomial LinkPoly

namespace Checks.JonesStability

/-- The substitution `q ^ (1 / 2) = A ^ (-2)`. -/
noncomputable def inBracketVariable : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (AddMonoidHom.mulLeft (-2 : ℤ))

/-- The substitution takes `q ^ (n / 2)` to `A ^ (-2 n)`. -/
theorem inBracketVariable_T (n : ℤ) : inBracketVariable (T n) = T (-2 * n) :=
  AddMonoidAlgebra.mapDomain_single

/-- The coefficient of `A ^ (-2 k)` after the substitution is that of `q ^ (k / 2)`. -/
theorem coeff_inBracketVariable (g : ℤ[T;T⁻¹]) (k : ℤ) :
    (inBracketVariable g).coeff (-2 * k) = g.coeff k :=
  Finsupp.mapDomain_apply (f := AddMonoidHom.mulLeft (-2 : ℤ))
    (fun a b h => by simpa using h) g.coeff k

/-- After the substitution no odd power of `A` occurs. -/
theorem coeff_inBracketVariable_of_odd (g : ℤ[T;T⁻¹]) {k : ℤ} (hk : Odd k) :
    (inBracketVariable g).coeff k = 0 :=
  Finsupp.mapDomain_of_notMem_range (f := AddMonoidHom.mulLeft (-2 : ℤ)) g.coeff k (by
    rintro ⟨a, rfl⟩
    exact (Int.not_odd_iff_even.2 ⟨-a, by simp; ring⟩) hk)

/-- A Laurent polynomial is determined by its rational function. -/
theorem toRatFunc_injective : Function.Injective toRatFunc := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
  obtain ⟨n, p, hp⟩ := f.exists_T_pow
  have h := congrArg toRatFunc hp
  rw [toRatFunc_toLaurent, map_mul, hf, zero_mul,
    map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ),
    Polynomial.map_eq_zero_iff Int.cast_injective] at h
  rw [h, map_zero, eq_comm] at hp
  exact (isUnit_T n).mul_left_eq_zero.1 hp

/-- The coefficients of a monomial times a Laurent polynomial. -/
theorem coeff_C_mul_T_mul (a n k : ℤ) (f : ℤ[T;T⁻¹]) :
    (C a * T n * f).coeff k = a * f.coeff (k - n) := by
  rw [← single_eq_C_mul_T, AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]

/-- The coefficients of a polynomial in `q`. -/
theorem coeff_aeval (J : Polynomial ℤ) :
    (Polynomial.aeval (T 2 : ℤ[T;T⁻¹]) J).coeff 0 = J.coeff 0 ∧
      ∀ k < 0, (Polynomial.aeval (T 2 : ℤ[T;T⁻¹]) J).coeff k = 0 := by
  induction J using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by simp [hp.1, hq.1], fun k hk => by simp [hp.2 k hk, hq.2 k hk]⟩
  | monomial n a =>
    rw [Polynomial.aeval_monomial, T_pow, ← C_eq_algebraMap, ← single_eq_C_mul_T]
    simp only [Polynomial.coeff_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    exact ⟨by split_ifs <;> omega, fun k hk => if_neg (by omega)⟩

/-- **Division by the lowest monomial.**  Let `g` be a Laurent polynomial in `q ^ (1 / 2)` and `m`
the lowest exponent in it.  Its lowest normalisation is the polynomial `J` in `q` exactly when the
lowest coefficient is `1` or `-1` and `g` is its lowest monomial times `J`. -/
theorem isLowestNormalisation_iff {g : ℤ[T;T⁻¹]} {m : ℤ} (hm : g.coeff m ≠ 0)
    (hlt : ∀ k < m, g.coeff k = 0) (J : Polynomial ℤ) :
    IsLowestNormalisation (toRatFunc (inBracketVariable g)) J ↔
      IsUnit (g.coeff m) ∧ g = C (g.coeff m) * T m * Polynomial.aeval (T 2) J := by
  have hJ : ∀ (ε : ℤˣ) (n : ℤ), toRatFunc (C (ε : ℤ) * T n *
      inBracketVariable (Polynomial.aeval (T 2) J)) = ((ε : ℤ) : RatFunc ℚ) * RatFunc.X ^ n *
        J.eval₂ (Int.castRingHom (RatFunc ℚ)) (RatFunc.X ^ (-4 : ℤ)) := fun ε n => by
    rw [map_mul, map_mul, toRatFunc_C, toRatFunc_T, Polynomial.aeval_def, Polynomial.hom_eval₂,
      Polynomial.hom_eval₂, inBracketVariable_T, toRatFunc_T]
    congr 2
    exact RingHom.ext_int _ _
  constructor
  · rintro ⟨h0, ε, n, h⟩
    rw [← hJ] at h
    have hc : ∀ k, (inBracketVariable g).coeff k =
        ε * (inBracketVariable (Polynomial.aeval (T 2) J)).coeff (k - n) := fun k => by
      rw [toRatFunc_injective h, coeff_C_mul_T_mul]
    have hJ0 := coeff_aeval J
    obtain ⟨p, rfl⟩ : ∃ p, n = -2 * p := by
      rcases Int.even_or_odd n with ⟨r, hr⟩ | hn
      · exact ⟨-r, by omega⟩
      · have := hc n
        rw [coeff_inBracketVariable_of_odd g hn, sub_self, ← mul_zero (-2 : ℤ),
          coeff_inBracketVariable, hJ0.1, h0, mul_one] at this
        exact absurd this.symm (Units.ne_zero ε)
    have hg : ∀ k, g.coeff k = ε * (Polynomial.aeval (T 2 : ℤ[T;T⁻¹]) J).coeff (k - p) :=
      fun k => by rw [← coeff_inBracketVariable, hc, ← mul_sub, coeff_inBracketVariable]
    have hp : g.coeff p = ε := by rw [hg, sub_self, hJ0.1, h0, mul_one]
    obtain rfl : m = p := by
      refine le_antisymm (not_lt.1 fun h' => Units.ne_zero ε (hp ▸ hlt p h'))
        (not_lt.1 fun h' => ?_)
      exact hm (by rw [hg, hJ0.2 _ (by omega), mul_zero])
    rw [hp]
    exact ⟨ε.isUnit, LaurentPolynomial.ext fun k => by rw [hg, coeff_C_mul_T_mul]⟩
  · rintro ⟨⟨ε, hε⟩, h⟩
    refine ⟨?_, ε, -2 * m, ?_⟩
    · have := congrArg (fun f => f.coeff m) h
      simp only [coeff_C_mul_T_mul, sub_self, (coeff_aeval J).1] at this
      exact (mul_eq_left₀ hm).1 this.symm
    · have hC : inBracketVariable (C (ε : ℤ)) = C (ε : ℤ) := AddMonoidAlgebra.mapDomain_single
      rw [← hJ, h, ← hε]
      simp only [map_mul, inBracketVariable_T, hC]

/-- The value `(q ^ ((n + 1) / 2) - q ^ (-(n + 1) / 2)) / (q ^ (1 / 2) - q ^ (-1 / 2))` of the
unknot becomes `1 + q + ⋯ + q ^ n`. -/
theorem isLowestNormalisation_unknot (n : ℕ) :
    IsLowestNormalisation
      ((toRatFunc (inBracketVariable (T (n + 1) - T (-(n + 1))))) /
        toRatFunc (inBracketVariable (T 1 - T (-1))))
      (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) := by
  refine ⟨by simp [Polynomial.coeff_X_pow], 1, 2 * n, ?_⟩
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hden : toRatFunc (inBracketVariable (T 1 - T (-1))) ≠ 0 := fun h => by
    have := toRatFunc_injective (h.trans (map_zero _).symm)
    rw [map_sub, inBracketVariable_T, inBracketVariable_T] at this
    have := congrArg (fun f : ℤ[T;T⁻¹] => f.coeff 2) this
    simp [T_apply] at this
  have hq : (RatFunc.X : RatFunc ℚ) ^ 2 * (RatFunc.X ^ (-4 : ℤ) - 1) =
      toRatFunc (inBracketVariable (T 1 - T (-1))) := by
    simp only [map_sub, inBracketVariable_T, toRatFunc_T]
    rw [mul_sub, mul_one, ← zpow_natCast, ← zpow_add₀ hX]
    norm_num
  rw [div_eq_iff hden, ← hq]
  simp only [map_sub, inBracketVariable_T, toRatFunc_T, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_X_pow]
  calc
    _ = (RatFunc.X : RatFunc ℚ) ^ (2 * (n : ℤ) + 2) * ((RatFunc.X ^ (-4 : ℤ)) ^ (n + 1) - 1) := by
        rw [mul_sub, mul_one, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ hX]
        congr 2
        push_cast
        ring
    _ = _ := by
        rw [← geom_sum_mul, zpow_add₀ hX]
        simp only [Units.val_one, Int.cast_one, one_mul]
        norm_cast
        ring

end Checks.JonesStability
