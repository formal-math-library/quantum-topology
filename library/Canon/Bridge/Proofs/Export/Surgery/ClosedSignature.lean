/-
A closed oriented 4-manifold has one signature.
-/
import Canon.Bridge.Proofs.Spin.Signature
import Canon.Lemmas.SingularCohomology.RealFinite
import Canon.Other.Proofs.Lemmas.Manifold.ClosedSignature

/-!
# Uniqueness of the signature of a closed 4-manifold

## Main results

* `Export.isSignature_unique`: two signatures of a closed oriented 4-manifold are equal.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- Two signatures of a compact 4-manifold without boundary are equal. -/
theorem isSignature_unique {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
    {o : Manifold.Orientation (𝓡 4) M} {s s' : ℤ} (h : Manifold.IsSignature 1 o s)
    (h' : Manifold.IsSignature 1 o s') : s = s' := by
  have : Module.Finite ℝ (AlgebraicTopology.relativeCohomology ℝ M ℝ ((𝓡 4).boundary M) 2) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    exact AlgebraicTopology.finiteDimensional_relativeCohomology_empty_of_compactSpace (𝓡 4) M 1
  rw [Manifold.isSignature_one_iff_other] at h h'
  exact h.2.unique h'.2

end Export

end
