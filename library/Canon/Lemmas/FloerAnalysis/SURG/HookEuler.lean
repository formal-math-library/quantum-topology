/-
The coefficients of the Euler characteristic of a knot complex as signed counts by level.
-/
import Canon.HeegaardFloer.Holomorphic.KnotFiltered
import Canon.Lemmas.FloerAnalysis.ALG.StaircaseCount

/-!
# The shape of the Alexander polynomial

The coefficient of `t ^ i` in `∑ₓ (-1)^{M x} t^{A x}` is the signed count of the generators of
level `i`, so when all hooks of a full knot complex have rank one this polynomial has coefficients
in `{-1, 0, 1}`, alternating, with top coefficient one.
-/

namespace FloerAnalysis.Surgery

open HeegaardFloer KnotFloer Finsupp Module

open scoped LaurentPolynomial

variable {G : Type*} [Fintype G] {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)}
  {A M : G → ℤ}

/-- The coefficient of `t ^ i` in the Euler sum is the signed count at level `i`. -/
theorem coeff_eulerSum (M A : G → ℤ) (i : ℤ) :
    (IsKnotFilteredComplex.eulerSum M A).coeff i = levelSum M A (· = i) := by
  classical
  rw [IsKnotFilteredComplex.eulerSum, finsum_eq_sum_of_fintype, levelSum, Finset.sum_filter,
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, LaurentPolynomial.T_apply,
    mul_ite, mul_one, mul_zero]

variable (hD : D ∘ₗ D = 0)
  (hfil : ∀ p q, D (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1)
  (hU : ∀ x y a b, D (single (x, a + 1) 1) (y, b + 1) = D (single (x, a) 1) (y, b))
  (hdeg : ∀ p q, D (single p 1) q ≠ 0 → M q.1 + 2 * q.2 = M p.1 + 2 * p.2 - 1)
  (hA : ∀ s, regionRank D A {p : ℤ × ℤ | max p.1 (p.2 - s) = 0} = 1)
  (hχ : ∑ x : G, ((M x).negOnePow : ℤ) = 1)

include hD hfil hU hdeg hA hχ in
/-- **The Alexander polynomial of a complex whose hooks all have rank one**: coefficients in
`{-1, 0, 1}`, alternating signs and top coefficient one. -/
theorem eulerSum_shape :
    (∀ i, (IsKnotFilteredComplex.eulerSum M A).coeff i ∈ ({-1, 0, 1} : Set ℤ)) ∧
      (∀ a b : ℤ, a < b → (IsKnotFilteredComplex.eulerSum M A).coeff a ≠ 0 →
        (IsKnotFilteredComplex.eulerSum M A).coeff b ≠ 0 →
        (∀ c, a < c → c < b → (IsKnotFilteredComplex.eulerSum M A).coeff c = 0) →
        (IsKnotFilteredComplex.eulerSum M A).coeff a *
          (IsKnotFilteredComplex.eulerSum M A).coeff b < 0) ∧
      ∃ t, IsGreatest {i : ℤ | (IsKnotFilteredComplex.eulerSum M A).coeff i ≠ 0} t ∧
        (IsKnotFilteredComplex.eulerSum M A).coeff t = 1 := by
  classical
  have hS := levelSum_le_eq_zero_or_one hD hfil hU hdeg hA hχ
  simp only [coeff_eulerSum]
  refine ⟨fun i => ?_, fun a b hab ha hb h => levelSum_eq_mul_neg hS hab ha hb h,
    exists_isGreatest_levelSum_eq hS hχ⟩
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using levelSum_eq_mem hS i

end FloerAnalysis.Surgery
