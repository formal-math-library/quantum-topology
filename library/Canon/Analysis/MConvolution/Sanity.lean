import Canon.Analysis.MConvolution
import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count

namespace MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]

/-- For a finite group with counting measure, the convolution of `ℤ`-valued functions is
the product of the group ring `ℤ[G]`.
Catalogue: rt-def-convolution-product. -/
theorem mconvolution_count_eq_monoidAlgebra_mul (f₁ f₂ : G → ℤ) (h : G) :
    mconvolution (fun g ↦ (f₁ g : ℝ)) (fun g ↦ (f₂ g : ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
        Measure.count h =
      (((MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f₁) *
        MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f₂) : MonoidAlgebra ℤ G).coeff h :
          ℤ) : ℝ) := by
  rw [mconvolution_apply, integral_fintype (Integrable.of_finite),
    MonoidAlgebra.coeff_mul_apply_left, MonoidAlgebra.coeff_ofCoeff,
    Finsupp.sum_fintype _ _
      (by simp only [Finsupp.equivFunOnFinite_symm_apply_apply, zero_mul, implies_true])]
  simp only [MeasurableSet.singleton, count_real_singleton', ContinuousLinearMap.mul_apply',
    smul_eq_mul, one_mul, Finsupp.equivFunOnFinite_symm_apply_apply, Int.cast_sum, Int.cast_mul]

/-- Characterisation: for a finite group with counting measure, `δ_a * δ_b = δ_{ab}`; in
particular the product is not commutative when `G` is not.
Catalogue: rt-def-convolution-product. -/
theorem mconvolution_count_single_single [DecidableEq G] (a b : G) :
    mconvolution (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) (ContinuousLinearMap.mul ℝ ℝ)
        Measure.count =
      Pi.single (a * b) 1 := by
  funext h
  rw [mconvolution_apply, integral_fintype (Integrable.of_finite), Finset.sum_eq_single a]
  · by_cases hab : h = a * b
    · subst hab
      simp only [MeasurableSet.singleton, count_real_singleton', Pi.single_eq_same,
        inv_mul_cancel_left, ContinuousLinearMap.mul_apply', mul_one, smul_eq_mul]
    · have : a⁻¹ * h ≠ b := fun e ↦ hab (by rw [← e, mul_inv_cancel_left])
      simp only [MeasurableSet.singleton, count_real_singleton', Pi.single_eq_same, ne_eq, this,
        not_false_eq_true, Pi.single_eq_of_ne, ContinuousLinearMap.mul_apply', mul_zero,
        smul_eq_mul, hab]
  · intro g _ hg
    simp only [MeasurableSet.singleton, count_real_singleton', ne_eq, hg, not_false_eq_true,
      Pi.single_eq_of_ne, map_zero, zero_apply, smul_eq_mul, mul_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, MeasurableSet.singleton,
      count_real_singleton', Pi.single_eq_same, ContinuousLinearMap.mul_apply', one_mul,
      smul_eq_mul, IsEmpty.forall_iff]

end MeasureTheory
