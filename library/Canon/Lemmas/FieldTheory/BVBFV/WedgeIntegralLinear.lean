/-
The integral of a product of two forms is bilinear.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Linearity of the integral of a product

On a compact manifold the integral of `a ∧ b` is additive and homogeneous in each of the smooth
forms `a` and `b`.

## Main results

* `BVBFV.integral_wedgeForms_add_left`, `BVBFV.integral_wedgeForms_add_right`
* `BVBFV.integral_wedgeForms_smul_left`, `BVBFV.integral_wedgeForms_smul_right`
-/

open scoped Manifold ContDiff
open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {p q : ℕ} (o : Manifold.Orientation I M)

/-- The integral of a product vanishes unless the degrees add up to the dimension. -/
theorem integral_wedgeForms_eq_zero_of_ne {a : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (h : p + q ≠ finrank ℝ E) :
    Manifold.integral I o (Manifold.wedgeForms a b) = 0 :=
  dif_neg h

/-- The integral of a product of smooth forms is additive in the first. -/
theorem integral_wedgeForms_add_left {a a' : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {b : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (ha : Manifold.IsSmoothForm I a)
    (ha' : Manifold.IsSmoothForm I a') (hb : Manifold.IsSmoothForm I b) :
    Manifold.integral I o (Manifold.wedgeForms (a + a') b) =
      Manifold.integral I o (Manifold.wedgeForms a b) +
        Manifold.integral I o (Manifold.wedgeForms a' b) := by
  by_cases h : p + q = finrank ℝ E
  · rw [show Manifold.wedgeForms (a + a') b = fun x =>
      Manifold.wedgeForms a b x + Manifold.wedgeForms a' b x from
        funext fun x => Manifold.WedgeAlgebra.wedgeAt_add_left _ _ _]
    exact Manifold.integral_add_of_continuousInCharts I o
      ((Manifold.WedgeAlgebra.isSmoothForm_wedgeForms ha hb).continuousInCharts _)
      ((Manifold.WedgeAlgebra.isSmoothForm_wedgeForms ha' hb).continuousInCharts _) h
  · simp [Manifold.integral, h]

/-- The integral of a product of smooth forms is additive in the second. -/
theorem integral_wedgeForms_add_right {a : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ}
    {b b' : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ} (ha : Manifold.IsSmoothForm I a)
    (hb : Manifold.IsSmoothForm I b) (hb' : Manifold.IsSmoothForm I b') :
    Manifold.integral I o (Manifold.wedgeForms a (b + b')) =
      Manifold.integral I o (Manifold.wedgeForms a b) +
        Manifold.integral I o (Manifold.wedgeForms a b') := by
  by_cases h : p + q = finrank ℝ E
  · rw [show Manifold.wedgeForms a (b + b') = fun x =>
      Manifold.wedgeForms a b x + Manifold.wedgeForms a b' x from
        funext fun x => Manifold.WedgeAlgebra.wedgeAt_add_right _ _ _]
    exact Manifold.integral_add_of_continuousInCharts I o
      ((Manifold.WedgeAlgebra.isSmoothForm_wedgeForms ha hb).continuousInCharts _)
      ((Manifold.WedgeAlgebra.isSmoothForm_wedgeForms ha hb').continuousInCharts _) h
  · simp [Manifold.integral, h]

/-- The integral of a product is homogeneous in the first form. -/
theorem integral_wedgeForms_smul_left (c : ℝ) (a : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (b : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.integral I o (Manifold.wedgeForms (c • a) b) =
      c * Manifold.integral I o (Manifold.wedgeForms a b) := by
  rw [Manifold.LocalCohomology.wedgeForms_smul_left]
  by_cases h : p + q = finrank ℝ E
  · exact Manifold.LocalCohomology.integral_smul_form o c _ h
  · simp [Manifold.integral, h]

/-- The integral of a product is homogeneous in the second form. -/
theorem integral_wedgeForms_smul_right (c : ℝ) (a : (x : M) → TangentSpace I x [⋀^Fin p]→L[ℝ] ℝ)
    (b : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.integral I o (Manifold.wedgeForms a (c • b)) =
      c * Manifold.integral I o (Manifold.wedgeForms a b) := by
  rw [Manifold.LocalCohomology.wedgeForms_smul_right]
  by_cases h : p + q = finrank ℝ E
  · exact Manifold.LocalCohomology.integral_smul_form o c _ h
  · simp [Manifold.integral, h]

end BVBFV
