/-
Sobolev norms of smooth functions with support in the open unit cube.
-/
import Canon.Lemmas.Analysis.EllipticTorus.CutoffKernel

/-!
# Functions supported in the open cube

For a smooth function with support inside the open unit cube the norm of order `k` of its
coefficients is equivalent to the `L²` norms of its partial derivatives of order at most `k`.

## Main results

* `EllipticTorus.eLpNorm_multiPartial_le`, `EllipticTorus.exists_sobNorm_coeff_le`: the two
  halves of the equivalence.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

section Coefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The coefficients of a smooth function supported in the cube have finite norms of every
order. -/
theorem sobNorm_coeff_ne_top_of_tsupport (s : ℤ) {f : (ι → ℝ) → E}
    (hf : tsupport f ⊆ openCube ι) (hd : ContDiff ℝ ∞ f) : sobNorm s (coeff f) ≠ ⊤ := by
  rw [← coeff_periodize hf]
  exact sobNorm_coeff_ne_top s (isPeriodic_periodize f) (contDiff_periodize hf hd)

variable [CompleteSpace E] [DecidableEq ι]

omit [CompleteSpace E] in
/-- Derivatives with a multi-index are supported where the function is. -/
theorem tsupport_multiPartial_subset_openCube {f : (ι → ℝ) → E}
    (hf : tsupport f ⊆ openCube ι) (α : ι → ℕ) : tsupport (multiPartial α f) ⊆ openCube ι :=
  (partialList_periodize hf _).2

end Coefficients

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- Parseval with Mathlib's `L²` seminorm. -/
theorem sobNorm_zero_coeff_eq_eLpNorm {f : (ι → ℝ) → E}
    (hf : MemLp f 2 (volume.restrict (unitCube ι))) :
    sobNorm 0 (coeff f) = eLpNorm f 2 (volume.restrict (unitCube ι)) := by
  rw [sobNorm_zero_coeff hf, hf.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    Real.sqrt_eq_rpow, ENNReal.toReal_ofNat, one_div]
  simp

/-- For a function supported in the cube the `L²` norm is that of the whole space. -/
theorem sobNorm_zero_coeff_of_tsupport {f : (ι → ℝ) → E} (hf : tsupport f ⊆ openCube ι)
    (hc : Continuous f) : sobNorm 0 (coeff f) = eLpNorm f 2 volume := by
  rw [sobNorm_zero_coeff_eq_eLpNorm (memLp_two_of_continuous hc),
    ← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_unitCube,
    Set.indicator_eq_self.2 (show Function.support f ⊆ unitCube ι from fun x hx i hi =>
      Ioo_subset_Ioc_self (hf (subset_tsupport f hx) i hi))]

variable [DecidableEq ι]

/-- A derivative of order at most `k` is bounded in `L²` by the norm of order `k`. -/
theorem eLpNorm_multiPartial_le {k : ℕ} {α : ι → ℕ} (hα : degree α ≤ k) {f : (ι → ℝ) → E}
    (hf : tsupport f ⊆ openCube ι) (hd : ContDiff ℝ ∞ f) :
    eLpNorm (multiPartial α f) 2 volume ≤
      ENNReal.ofReal ((2 * Real.pi) ^ k) * sobNorm k (coeff f) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  have hm : Continuous (multiPartial α f) :=
    (contDiffOn_univ.1 (contDiffOn_multiPartial isOpen_univ hd.contDiffOn α)).continuous
  rw [← sobNorm_zero_coeff_of_tsupport (tsupport_multiPartial_subset_openCube hf α) hm,
    coeff_multiPartial_of_tsupport α hf hd]
  exact (sobNorm_deriv_le 0 hα (coeff f)).trans_eq (by rw [zero_add])

/-- The norm of order `k` is bounded by the `L²` norms of the function and of its pure
derivatives of order `k`. -/
theorem exists_sobNorm_coeff_le (k : ℕ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : (ι → ℝ) → E,
    tsupport f ⊆ openCube ι → ContDiff ℝ ∞ f → sobNorm k (coeff f) ≤
      C * (eLpNorm f 2 volume + ∑ i, eLpNorm (multiPartial (Pi.single i k) f) 2 volume) := by
  have : CompleteSpace E := FiniteDimensional.complete ℂ E
  obtain ⟨C, hC, h⟩ := exists_sobNorm_le_deriv (ι := ι) (V := E) 0 k
  refine ⟨C, hC, fun f hf hd => ?_⟩
  have hm : ∀ α, Continuous (multiPartial α f) := fun α =>
    (contDiffOn_univ.1 (contDiffOn_multiPartial isOpen_univ hd.contDiffOn α)).continuous
  have h' := h (coeff f)
  simp only [zero_add, ← coeff_multiPartial_of_tsupport _ hf hd] at h'
  rw [sobNorm_zero_coeff_of_tsupport hf hd.continuous] at h'
  simpa only [sobNorm_zero_coeff_of_tsupport (tsupport_multiPartial_subset_openCube hf _) (hm _)]
    using h'

end EllipticTorus
