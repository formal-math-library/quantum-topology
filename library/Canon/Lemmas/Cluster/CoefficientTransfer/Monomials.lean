/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.SemifieldSeed
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Laurent monomials in a seed

The monomials in the cluster of a seed with coefficients are independent over the integers, and
the Laurent polynomials in two groups of variables, for the cluster and for the coefficient tuple,
are evaluated at a seed.

## Main definitions

* `Cluster.SemifieldSeed.monomial`: the monomial of an exponent vector and a coefficient.
* `Cluster.SemifieldSeed.laurentEval`: the evaluation at the cluster and the coefficient tuple.

## Main results

* `Cluster.SemifieldSeed.linearIndependent_monomial`: the monomials are independent.
-/

namespace Cluster.SemifieldSeed

open ClusterAlgebra

variable {P : Type*} [CoefficientSemifield P] {F : Type*} [Field F]
  [Algebra (MonoidAlgebra ℤ P) F] {ι : Type*} [Fintype ι] (S : SemifieldSeed P F ι)

/-- The monomial of an exponent vector and a coefficient. -/
noncomputable def monomial (k : (ι → ℤ) × P) : F :=
  coeff k.2 * ∏ i, S.x i ^ k.1 i

/-- Monomials multiply by adding exponents. -/
theorem monomial_mul (k l : (ι → ℤ) × P) :
    S.monomial k * S.monomial l = S.monomial (k.1 + l.1, k.2 * l.2) := by
  simp only [monomial, Pi.add_apply, map_mul,
    zpow_add₀ (S.algebraicIndependent.ne_zero _), Finset.prod_mul_distrib]
  ring

/-- The monomials of a seed are linearly independent over the integers. -/
theorem linearIndependent_monomial : LinearIndependent ℤ S.monomial := by
  classical
  rw [linearIndependent_iff']
  intro s g hg k hk
  set N : ι → ℕ := fun i => ∑ l ∈ s, (l.1 i).natAbs with hN
  let ex : (ι → ℤ) × P → ι →₀ ℕ := fun l =>
    Finsupp.equivFunOnFinite.symm fun i => (l.1 i + N i).toNat
  have hex : ∀ l ∈ s, ∀ i, ((l.1 i + N i).toNat : ℤ) = l.1 i + N i := fun l hl i => by
    have : (l.1 i).natAbs ≤ N i := by
      simp only [hN]
      exact Finset.single_le_sum (f := fun l : (ι → ℤ) × P => (l.1 i).natAbs)
        (fun _ _ => Nat.zero_le _) hl
    omega
  let p : MvPolynomial ι (MonoidAlgebra ℤ P) :=
    ∑ l ∈ s, MvPolynomial.monomial (ex l) (MonoidAlgebra.single l.2 (g l))
  have hp : MvPolynomial.aeval S.x p = 0 := by
    have hterm : ∀ l ∈ s, MvPolynomial.aeval S.x
        (MvPolynomial.monomial (ex l) (MonoidAlgebra.single l.2 (g l))) =
        (g l • S.monomial l) * ∏ i, S.x i ^ (N i : ℤ) := by
      intro l hl
      rw [MvPolynomial.aeval_monomial, monomial, smul_mul_assoc, mul_assoc,
        ← Finset.prod_mul_distrib,
        Finsupp.prod_fintype _ _ (fun i => by simp), ← smul_mul_assoc]
      congr 1
      · rw [← mul_one (g l), ← smul_eq_mul, ← MonoidAlgebra.smul_single, map_zsmul, smul_eq_mul,
          mul_one]
        rfl
      · refine Finset.prod_congr rfl fun i _ => ?_
        rw [← zpow_add₀ (S.algebraicIndependent.ne_zero i), ← hex l hl i, zpow_natCast]
        simp [ex]
    simp only [p, map_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hg, zero_mul]
  have h0 : p = 0 := S.algebraicIndependent (hp.trans (map_zero _).symm)
  have hc := congrArg (fun q => (MvPolynomial.coeff (ex k) q).coeff k.2) h0
  simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MonoidAlgebra.coeff_sum,
    MvPolynomial.coeff_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
    Finsupp.finsetSum_apply] at hc
  rw [Finset.sum_eq_single_of_mem k hk] at hc
  · simpa using hc
  · intro l hl hne
    split_ifs with he
    · rw [MonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg]
      intro h2
      refine hne (Prod.ext (funext fun i => ?_) h2)
      have := congrArg (fun f => ((f i : ℕ) : ℤ)) he
      simp only [ex, Finsupp.equivFunOnFinite_symm_apply_apply] at this
      rw [hex l hl i, hex k hk i] at this
      omega
    · simp

/-- The monomial of a coefficient tuple exponent. -/
theorem prod_zpow_add (a a' : ι → ℤ) :
    ∏ j, S.y j ^ (a + a') j = (∏ j, S.y j ^ a j) * ∏ j, S.y j ^ a' j := by
  simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

/-- The evaluation of Laurent polynomials in two groups of variables at the cluster and the
coefficient tuple of a seed. -/
noncomputable def laurentEval : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ)) →+* F :=
  (AddMonoidAlgebra.lift ℤ F ((ι → ℤ) × (ι → ℤ))
    { toFun := fun e => S.monomial (e.toAdd.1, ∏ j, S.y j ^ e.toAdd.2 j)
      map_one' := by simp [monomial]
      map_mul' := fun e e' => by
        rw [monomial_mul, ← prod_zpow_add]
        rfl }).toRingHom

/-- The evaluation of a monomial. -/
theorem laurentEval_single (e : (ι → ℤ) × (ι → ℤ)) (z : ℤ) :
    S.laurentEval (AddMonoidAlgebra.single e z) =
      z • S.monomial (e.1, ∏ j, S.y j ^ e.2 j) := by
  rw [laurentEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AddMonoidAlgebra.lift_single]
  rfl

/-- A coefficient times an evaluation as a combination of monomials. -/
theorem coeff_mul_laurentEval (p : P) (G : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))) :
    coeff p * S.laurentEval G = Finsupp.linearCombination ℤ S.monomial
      (Finsupp.mapDomain (fun e => (e.1, p * ∏ j, S.y j ^ e.2 j)) G.coeff) := by
  induction G using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, mul_add, hf, hg, AddMonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add]
  | single e z =>
    rw [laurentEval_single, AddMonoidAlgebra.coeff_single, Finsupp.mapDomain_single,
      Finsupp.linearCombination_single, mul_smul_comm]
    congr 1
    simp only [monomial, map_mul]
    ring

end Cluster.SemifieldSeed
