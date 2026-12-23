import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivatives of curves in Euclidean space, coordinate by coordinate
-/

/-- The `i`-th coordinate of the derivative of a differentiable curve in a Euclidean space is the
derivative of its `i`-th coordinate. -/
theorem deriv_euclidean_apply {ι : Type*} [Fintype ι] {γ : ℝ → EuclideanSpace ℝ ι} {t : ℝ}
    (h : DifferentiableAt ℝ γ t) (i : ι) : deriv γ t i = deriv (fun x => γ x i) t :=
  (((EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
    h.hasDerivAt).deriv).symm
