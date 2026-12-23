/-
A framing of a closed three-manifold, possibly without points, has exactly one number.
-/
import Canon.Lemmas.Manifold.Pontryagin.FillingDefect
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberExists
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberUnique

/-!
# Uniqueness of the number of a framing, also for the manifold without points

The manifold without points bounds the closed oriented four-manifolds.  By the signature theorem the
number that any of them gives is zero.

## Main results

* `ComparisonTheorems.FramingNumber.isFramingNumber_unique`: a smooth framing of a closed three-manifold
  has at most one number.
-/

open Set Module Manifold
open scoped Manifold ContDiff

namespace ComparisonTheorems.FramingNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The framing of the manifold without points has no number other than zero. -/
theorem isFramingNumber_eq_zero_of_isEmpty [IsEmpty M] {p : ℝ} (h : IsFramingNumber o τ p) :
    p = 0 := by
  let _ : MeasurableSpace BoundingModel := borel BoundingModel
  have : BorelSpace BoundingModel := ⟨rfl⟩
  obtain ⟨-, hτ, W, s, cov, hs, hcov, hpar, rfl⟩ := h
  have : BoundarylessManifold boundingCorners W.carrier :=
    ⟨fun x => (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_right
      fun hx => isEmptyElim (W.boundary_eq.le hx).choose.2⟩
  obtain ⟨n, D, hD⟩ := exists_tangentData_isConstantIn_collar W hτ
  have h := TangentData.integral_form_eq_three_mul_of_isSignature
    (fun _ V D => integral_form_eq_three_mul_signature V D) (by simp) hs D
  rw [integral_pontryaginForm_eq_of_isParallelNearBoundary W hτ
    D.contMDiffCovariantDerivative_connection hcov
    (TangentData.IsConstantIn.isParallelNearBoundary W one_pos hD fun _ _ => rfl) hpar,
    show pontryaginForm D.connection = D.form from funext D.pontryaginForm_connection, h, sub_self]

/-- **A smooth framing of a closed three-manifold has at most one number.** -/
theorem isFramingNumber_unique {p p' : ℝ} (h : IsFramingNumber o τ p)
    (h' : IsFramingNumber o τ p') : p = p' := by
  rcases isEmpty_or_nonempty M with hM | hM
  · rw [isFramingNumber_eq_zero_of_isEmpty h, isFramingNumber_eq_zero_of_isEmpty h']
  · have : CompactSpace M := h.2.2.choose.compactSpace_boundary
    exact h.unique h'

end ComparisonTheorems.FramingNumber
