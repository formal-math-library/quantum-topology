import Canon.Lemmas.Algebra.DividedDifference
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Order.Filter.Cofinite

/-!
# Moments from resolvents in a finite-dimensional algebra

An element `a` of a finite-dimensional complex algebra has a resolvent `(u - a)⁻¹` for all but
finitely many numbers `u`. If a linear form takes the value `∑ w i / (u - v i)` at the resolvent
for all but finitely many `u`, then it takes the value `∑ w i * h (v i)` at `h a` for every
polynomial `h`.
-/

open Filter Polynomial

namespace BMW

variable {B : Type*} [Ring B] [Algebra ℂ B]

/-- An element of a finite-dimensional subalgebra is annihilated by a monic polynomial. -/
theorem exists_monic_aeval_eq_zero {A : Subalgebra ℂ B} (hA : FiniteDimensional ℂ A) {a : B}
    (ha : a ∈ A) : ∃ p : ℂ[X], p.Monic ∧ aeval a p = 0 := by
  have hi : IsIntegral ℂ (⟨a, ha⟩ : A) := IsIntegral.of_finite ℂ _
  obtain ⟨p, hp, hp0⟩ := hi
  refine ⟨p, hp, ?_⟩
  have h : aeval (A.val ⟨a, ha⟩) p = A.val (aeval (⟨a, ha⟩ : A) p) := aeval_algHom_apply _ _ _
  rw [show aeval (⟨a, ha⟩ : A) p = 0 from hp0, map_zero] at h
  exact h

/-- A polynomial in an element of a subalgebra belongs to it. -/
theorem aeval_mem_subalgebra {A : Subalgebra ℂ B} {a : B} (ha : a ∈ A) (p : ℂ[X]) :
    aeval a p ∈ A := by
  have h : aeval (A.val ⟨a, ha⟩) p = A.val (aeval (⟨a, ha⟩ : A) p) := aeval_algHom_apply _ _ _
  exact h ▸ SetLike.coe_mem _

/-- For all but finitely many `u` the element `u - a` has an inverse in the subalgebra. -/
theorem eventually_exists_resolvent {A : Subalgebra ℂ B} (hA : FiniteDimensional ℂ A) {a : B}
    (ha : a ∈ A) :
    ∀ᶠ u : ℂ in cofinite, ∃ R ∈ A, R * (u • 1 - a) = 1 ∧ (u • 1 - a) * R = 1 := by
  obtain ⟨p, hp, hp0⟩ := exists_monic_aeval_eq_zero hA ha
  have hfin : {u : ℂ | p.IsRoot u}.Finite := Polynomial.finite_setOfPred_isRoot hp.ne_zero
  refine hfin.eventually_cofinite_notMem.mono fun u hu => ?_
  have hu' : p.eval u ≠ 0 := hu
  obtain ⟨g, hg⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := u) (p := p)
  refine ⟨(p.eval u)⁻¹ • aeval a g, Subalgebra.smul_mem _ (aeval_mem_subalgebra ha g) _, ?_⟩
  have h1 : (u • 1 - a) * aeval a g = p.eval u • 1 := by
    have h := congrArg (aeval a) hg
    rw [map_sub, hp0, map_mul, map_sub, aeval_X, aeval_C, aeval_C, zero_sub,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h
    rw [← neg_sub a, neg_mul, ← h, neg_neg]
  have h2 : aeval a g * (u • 1 - a) = p.eval u • 1 := by
    have hc : Commute (u • 1 - a) (aeval a g) := by
      have h : u • 1 - a = aeval a (C u - X) := by
        rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [h]
      exact (Commute.all (C u - X) g).map (aeval a)
    rw [← hc.eq, h1]
  constructor
  · rw [smul_mul_assoc, h2, smul_smul, inv_mul_cancel₀ hu', one_smul]
  · rw [mul_smul_comm, h1, smul_smul, inv_mul_cancel₀ hu', one_smul]

/-- **Moments from resolvents.** A linear form whose values at the resolvents of `a` are
`∑ w i / (u - v i)` has the moments `∑ w i * h (v i)`. -/
theorem apply_aeval_eq_sum_of_resolvent {A : Subalgebra ℂ B} (hA : FiniteDimensional ℂ A)
    {a : B} (ha : a ∈ A) (f : B →ₗ[ℂ] ℂ) {ι : Type*} (s : Finset ι) (w v : ι → ℂ)
    (h : ∀ᶠ u : ℂ in cofinite, ∀ R ∈ A, R * (u • 1 - a) = 1 → (u • 1 - a) * R = 1 →
      f R = ∑ i ∈ s, w i / (u - v i))
    (g : ℂ[X]) : f (aeval a g) = ∑ i ∈ s, w i * g.eval (v i) := by
  obtain ⟨p, hp, hp0⟩ := exists_monic_aeval_eq_zero hA ha
  set M : ℂ[X] := p * ∏ i ∈ s, (X - C (v i)) with hM
  have hMm : M.Monic := hp.mul (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _)
  have hMa : aeval a M = 0 := by rw [hM, map_mul, hp0, zero_mul]
  have hMv : ∀ i ∈ s, M.eval (v i) = 0 := fun i hi => by
    rw [hM, eval_mul, eval_prod, Finset.prod_eq_zero hi (by simp), mul_zero]
  let κ : ℂ[X] →ₗ[ℂ] ℂ := f ∘ₗ (aeval a).toLinearMap - ∑ i ∈ s, w i • (Polynomial.aeval (R := ℂ) (v i)).toLinearMap
  have hκ : ∀ g, κ g = f (aeval a g) - ∑ i ∈ s, w i * g.eval (v i) := fun g => by
    simp [κ, coe_aeval_eq_eval]
  have h0 : κ = 0 := by
    refine eq_zero_of_dividedDifference hMm κ (fun g => ?_) ?_
    · rw [hκ, map_mul, hMa, zero_mul, map_zero, zero_sub, neg_eq_zero]
      exact Finset.sum_eq_zero fun i hi => by rw [eval_mul, hMv i hi, zero_mul, mul_zero]
    · have hfin : ∀ᶠ u : ℂ in cofinite, ¬ M.IsRoot u :=
        (Polynomial.finite_setOfPred_isRoot hMm.ne_zero).eventually_cofinite_notMem
      filter_upwards [eventually_exists_resolvent hA ha, h, hfin] with u hu hf hMu g hg
      obtain ⟨R, hRA, hR, hR'⟩ := hu
      have hne : ∀ i ∈ s, u - v i ≠ 0 := fun i hi h0 => hMu (by
        rw [IsRoot, sub_eq_zero.mp h0]; exact hMv i hi)
      have hga : aeval a g = M.eval u • R := by
        have h1 := congrArg (aeval a) hg
        rw [map_sub, hMa, map_mul, map_sub, aeval_X, aeval_C, aeval_C, zero_sub,
          Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one] at h1
        calc aeval a g = R * ((u • 1 - a) * aeval a g) := by rw [← mul_assoc, hR, one_mul]
          _ = M.eval u • R := by
            rw [← neg_sub a, neg_mul, ← h1, neg_neg, mul_smul_comm, mul_one]
      have hgv : ∀ i ∈ s, g.eval (v i) = M.eval u / (u - v i) := fun i hi => by
        have h1 := congrArg (Polynomial.eval (v i)) hg
        simp only [eval_sub, eval_C, eval_mul, eval_X, hMv i hi, zero_sub] at h1
        rw [eq_div_iff (hne i hi)]
        linear_combination h1
      rw [hκ, hga, map_smul, hf R hRA hR hR', smul_eq_mul, Finset.mul_sum, sub_eq_zero]
      exact Finset.sum_congr rfl fun i hi => by rw [hgv i hi]; ring
  have := LinearMap.congr_fun h0 g
  rwa [hκ, LinearMap.zero_apply, sub_eq_zero] at this

end BMW
