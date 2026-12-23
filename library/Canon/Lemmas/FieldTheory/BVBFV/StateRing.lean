/-
Coefficients in the ring in which the states have their values.
-/
import Canon.FieldTheory.BVBFV.FeynmanState
import Mathlib.RingTheory.LaurentSeries

/-!
# Coefficients in the ring of states

States have their values in the power series over the Laurent polynomials in `ħ`.

## Main definitions

* `QuantisationTheory.BVBFV.laurentHom`: a Laurent polynomial as a series.

## Main results

* `QuantisationTheory.BVBFV.coeff_hbarMonomial_apply`: the coefficient of a monomial.
* `QuantisationTheory.BVBFV.coeff_finsum_C_mul`: the values at one of multiples.
* `FieldTheoryResults.BVBFV.EmptyStateModel.coeff_coeff_mul`: the coefficient of a product.
-/

noncomputable section

open BVBFV

namespace QuantisationTheory.BVBFV

/-- The coefficient of a monomial. -/
theorem coeff_hbarMonomial_apply (a : ℂ) (m e : ℤ) :
    (hbarMonomial a m).coeff e = if m = e then a else 0 := by
  rw [hbarMonomial, ← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]

/-- A Laurent polynomial as a Laurent series. -/
def laurentHom : LaurentPolynomial ℂ →+ LaurentSeries ℂ :=
  AddMonoidHom.mk' (fun z => HahnSeries.ofFinsupp z.coeff) fun x y => by
    ext p
    simp

/-- The coefficients of the series of a monomial times a series. -/
theorem coeff_laurentHom_monomial_mul (a : ℂ) (m : ℤ) (x : LaurentSeries ℂ) (e : ℤ) :
    (laurentHom (LaurentPolynomial.C a * LaurentPolynomial.T m) * x).coeff e =
      a * x.coeff (e - m) := by
  have h : laurentHom (LaurentPolynomial.C a * LaurentPolynomial.T m) = HahnSeries.single m a := by
    ext p
    show (LaurentPolynomial.C a * LaurentPolynomial.T m).coeff p = _
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    rcases eq_or_ne p m with rfl | hp
    · rw [Finsupp.single_eq_same, HahnSeries.coeff_single_same]
    · rw [Finsupp.single_eq_of_ne hp, HahnSeries.coeff_single_of_ne hp]
  rw [h, show e = (e - m) + m by ring, HahnSeries.coeff_single_mul_add, show e - m + m - m = e - m
    by ring]

/-- The value at one of a multiple by a constant series. -/
theorem coeff_finsum_C_mul (z : LaurentPolynomial ℂ) {s : StateRing} {x : LaurentSeries ℂ}
    (hfin : ∀ e, {K : ℕ | (PowerSeries.coeff K s).coeff e ≠ 0}.Finite)
    (hx : ∀ e, x.coeff e = ∑ᶠ K : ℕ, (PowerSeries.coeff K s).coeff e) (e : ℤ) :
    {K : ℕ | (PowerSeries.coeff K (PowerSeries.C z * s)).coeff e ≠ 0}.Finite ∧
      (laurentHom z * x).coeff e =
        ∑ᶠ K : ℕ, (PowerSeries.coeff K (PowerSeries.C z * s)).coeff e := by
  induction z using LaurentPolynomial.induction_on' with
  | add z w hz hw =>
    simp only [map_add, add_mul, HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply]
    refine ⟨(hz.1.union hw.1).subset fun K hK => ?_, ?_⟩
    · by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hK (by rw [hc.1, hc.2, add_zero])
    · rw [hz.2, hw.2]
      exact (finsum_add_distrib hz.1 hw.1).symm
  | C_mul_T m a =>
    have hK : ∀ K, (PowerSeries.coeff K
        (PowerSeries.C (LaurentPolynomial.C a * LaurentPolynomial.T m) * s)).coeff e =
          a * (PowerSeries.coeff K s).coeff (e - m) := fun K => by
      rw [PowerSeries.coeff_C_mul, ← LaurentPolynomial.single_eq_C_mul_T, mul_comm,
        AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (e - m) fun m' _ => ⟨fun h => by omega,
          fun h => by omega⟩]
      exact mul_comm _ _
    simp only [hK, coeff_laurentHom_monomial_mul, hx]
    exact ⟨(hfin (e - m)).subset fun K hK' => right_ne_zero_of_mul hK',
      mul_finsum' _ _ (hfin (e - m))⟩

end QuantisationTheory.BVBFV

namespace FieldTheoryResults.BVBFV.EmptyStateModel

/-- The coefficient of a product of two series of Laurent polynomials. -/
theorem coeff_coeff_mul (x y : StateRing) (K : ℕ) (e : ℤ) :
    (PowerSeries.coeff K (x * y)).coeff e = ∑ K' ∈ Finset.range (K + 1), ∑ᶠ e₁ : ℤ,
      (PowerSeries.coeff K' x).coeff e₁ * (PowerSeries.coeff (K - K') y).coeff (e - e₁) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  refine Finset.sum_congr rfl fun K' _ => ?_
  generalize PowerSeries.coeff K' x = u
  generalize PowerSeries.coeff (K - K') y = v
  rw [finsum_eq_sum_of_support_subset _ (s := u.coeff.support) fun e₁ he => by
    simp only [Function.mem_support] at he
    exact Finsupp.mem_support_iff.2 (left_ne_zero_of_mul he)]
  rw [AddMonoidAlgebra.coeff_mul_apply_left]
  simp [Finsupp.sum, sub_eq_neg_add]

end FieldTheoryResults.BVBFV.EmptyStateModel

end
