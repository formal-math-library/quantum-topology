/-
The length of a multiple.
-/
import Canon.Lemmas.Topology.PoleDegree

/-!
# The length of a multiple

The length of a vector is homogeneous for multiples that are not negative.
-/

open scoped ContDiff Topology
open Set Filter Metric Function PoleDegree ComplexConjugate

noncomputable section

namespace FloerAnalysis.SpinClass

/-- The length of a positive multiple. -/
theorem len_smul_pos {c : ℝ} (hc : 0 ≤ c) (Y : ℝ × ℂ) : len (c • Y) = c * len Y := by
  simp only [len, Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_of_nonneg hc, smul_eq_mul]
  rw [show (c * Y.1) ^ 2 + (c * ‖Y.2‖) ^ 2 = c ^ 2 * (Y.1 ^ 2 + ‖Y.2‖ ^ 2) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

end FloerAnalysis.SpinClass
