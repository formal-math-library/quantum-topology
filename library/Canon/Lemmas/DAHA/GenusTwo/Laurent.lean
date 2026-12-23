/-
Laurent polynomials in three variables inject into the rational functions.
-/
import Canon.DAHA.GenusTwo.Operators

/-!
# Laurent monomials in the field of rational functions

* `GenusTwoDAHA.lift_monomialHom_injective`: distinct Laurent polynomials give distinct rational
  functions, so coefficients of symmetric polynomials are determined.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K]

/-- The evaluation of Laurent polynomials as rational functions is injective: multiplied by a
large power of the product of the variables it becomes the inclusion of polynomials. -/
theorem lift_monomialHom_injective :
    Function.Injective
      (AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro p hp
  let N : ℕ := ∑ e ∈ p.coeff.support, ∑ i, (e i).natAbs
  let sh (e : Fin 3 → ℤ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (e i + N).toNat
  have hN : ∀ e ∈ p.coeff.support, ∀ i, 0 ≤ e i + N := by
    intro e he i
    have : (e i).natAbs ≤ N := le_trans
      (Finset.single_le_sum (f := fun i => (e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun e : Fin 3 → ℤ => ∑ i, (e i).natAbs) (fun _ _ => Nat.zero_le _) he)
    omega
  let P : MvPolynomial (Fin 3) K := ∑ e ∈ p.coeff.support, MvPolynomial.monomial (sh e) (p.coeff e)
  have hP : algebraMap (MvPolynomial (Fin 3) K) (RatFun K) P =
      AddMonoidAlgebra.lift K (RatFun K) (Fin 3 → ℤ) monomialHom p * ∏ i, X i ^ (N : ℤ) := by
    rw [AddMonoidAlgebra.lift_apply, Finsupp.sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun i => pow_zero _), map_mul,
      map_prod, Algebra.smul_def, mul_assoc]
    congr 1
    show _ = (∏ i, X i ^ e i) * _
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsh : ((sh e i : ℕ) : ℤ) = e i + N := by simp [sh, Int.toNat_of_nonneg (hN e he i)]
    rw [map_pow, ← zpow_add₀ (X_ne_zero i), ← zpow_natCast, hsh]
    rfl
  have hP0 : P = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) K) (RatFun K)
    rw [hP, hp, zero_mul, map_zero]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun e => ?_)
  by_contra he
  have hmem : e ∈ p.coeff.support := Finsupp.mem_support_iff.2 he
  have hc := congrArg (MvPolynomial.coeff (sh e)) hP0
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single e (fun e' he' hne => ?_)
    (fun h => absurd hmem h), MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hc
  · exact he hc
  · rw [MvPolynomial.coeff_monomial, if_neg]
    intro h
    refine hne (funext fun i => ?_)
    have := congrArg (fun f : Fin 3 →₀ ℕ => f i) h
    simp only [sh, Finsupp.equivFunOnFinite_symm_apply_apply] at this
    have h1 := hN e hmem i
    have h2 := hN e' he' i
    omega

end GenusTwoDAHA
