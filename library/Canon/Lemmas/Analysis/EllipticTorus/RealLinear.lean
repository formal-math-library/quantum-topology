/-
Real linear maps of the values and the Sobolev norms of coefficients.
-/
import Canon.Lemmas.Analysis.DifferentialOperator.PartialDeriv
import Canon.Lemmas.Analysis.EllipticTorus.Embedding
import Canon.Lemmas.Analysis.EllipticTorus.Parseval

/-!
# Real linear maps of values

Composing a periodic function with a real linear map of its values is bounded in the Sobolev
norms of natural order of the coefficients, although it does not act on each coefficient alone.

## Main results

* `EllipticTorus.exists_sobNorm_coeff_comp_le`: the bound.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

/-- A real linear map of the values is bounded by its norm in the norm of order zero. -/
theorem sobNorm_zero_coeff_comp_le (T : E →L[ℝ] F) {f : (ι → ℝ) → E} (hf : Continuous f) :
    sobNorm 0 (coeff fun x => T (f x)) ≤ ENNReal.ofReal ‖T‖ * sobNorm 0 (coeff f) := by
  have hTf : Continuous fun x => T (f x) := T.continuous.comp hf
  rw [sobNorm_zero_coeff (memLp_two_of_continuous hTf),
    sobNorm_zero_coeff (memLp_two_of_continuous hf), ← ENNReal.ofReal_mul (norm_nonneg T)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.sqrt (∫ x in unitCube ι, ‖T (f x)‖ ^ 2)
      ≤ Real.sqrt (‖T‖ ^ 2 * ∫ x in unitCube ι, ‖f x‖ ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on ((memLp_two_of_continuous hTf).integrable_norm_pow two_ne_zero)
          (((memLp_two_of_continuous hf).integrable_norm_pow two_ne_zero).const_mul _)
          measurableSet_unitCube fun x _ => ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm _) 2
    _ = ‖T‖ * Real.sqrt (∫ x in unitCube ι, ‖f x‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg T)]

variable [DecidableEq ι]

/-- A real linear map of the values is bounded in every natural order. -/
theorem exists_sobNorm_coeff_comp_le (T : E →L[ℝ] F) (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ f : (ι → ℝ) → E, IsPeriodic f → ContDiff ℝ ∞ f →
      sobNorm k (coeff fun x => T (f x)) ≤ C * sobNorm k (coeff f) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  obtain ⟨C, hC, h⟩ := exists_sobNorm_le_deriv (ι := ι) (V := F) 0 k
  set a : ℝ≥0∞ := ENNReal.ofReal ‖T‖
  set b : ℝ≥0∞ := ENNReal.ofReal ((2 * Real.pi) ^ k)
  refine ⟨C * (a + (Fintype.card ι : ℝ≥0∞) * (a * b)), ENNReal.mul_ne_top hC
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)⟩), fun f hf hd => ?_⟩
  have hTd : ContDiff ℝ ∞ fun x => T (f x) := T.contDiff.comp hd
  have h1 : sobNorm 0 (coeff fun x => T (f x)) ≤ a * sobNorm k (coeff f) :=
    (sobNorm_zero_coeff_comp_le T hd.continuous).trans
      (mul_le_mul' le_rfl (sobNorm_mono (by positivity) _))
  have h2 : ∀ i, sobNorm 0 (deriv (Pi.single i k) (coeff fun x => T (f x))) ≤
      a * b * sobNorm k (coeff f) := fun i => by
    have e : multiPartial (Pi.single i k) (fun x => T (f x)) =
        fun x => T (multiPartial (Pi.single i k) f x) := funext fun x =>
      DifferentialOperator.multiPartial_clm_comp isOpen_univ _ T hd.contDiffOn (mem_univ x)
    have hmc : Continuous (multiPartial (Pi.single i k) f) :=
      (DifferentialOperator.contDiff_multiPartial _ hd).continuous
    rw [← coeff_multiPartial (hf.comp T) hTd, e, mul_assoc]
    refine (sobNorm_zero_coeff_comp_le T hmc).trans (mul_le_mul' le_rfl ?_)
    rw [coeff_multiPartial hf hd]
    refine (sobNorm_deriv_le 0 (d := k) (by simp [degree]) (coeff f)).trans_eq ?_
    rw [zero_add]
  have key := h (coeff fun x => T (f x))
  rw [zero_add] at key
  refine key.trans ?_
  rw [mul_assoc, add_mul]
  refine mul_le_mul' le_rfl (add_le_add h1 ((Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc, mul_assoc, mul_assoc]

end EllipticTorus
