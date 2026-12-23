/-
A closed connected oriented 3-manifold has a Hennings value.
-/
import Canon.Hennings.Invariant

/-!
# Existence of the Hennings invariant

Every closed connected oriented 3-manifold has a value of the Hennings invariant.
-/

open scoped Manifold ContDiff TensorProduct

namespace Export

/-- Let `H` be a finite-dimensional ribbon Hopf algebra over a field, with universal R-matrix
`R = ∑ j, s j ⊗ t j` and ribbon element `v`, and `λ` a right integral on `H` with `λ(v) ≠ 0` and
`λ(v⁻¹) ≠ 0`. The balancing element `u v⁻¹` is a unit `G`, and every connected closed oriented
3-manifold `(M, o)` has a Hennings value: a scalar that is the normalised evaluation of a framed
link presenting `(M, o)` by surgery.

Catalogue: qt-thm-w-export-ishenningsvalue-exists-of-connectedspace -/
theorem isHenningsValue_exists_of_connectedSpace (k : Type*) [Field k] (H : Type*) [Ring H]
    [HopfAlgebra k H] [Module.Finite k H]
    (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam)
    (hpos : lam v ≠ 0) (hneg : lam (Ring.inverse v) ≠ 0)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      ∃ z, Hennings.IsValue lam G s t v M o z :=
  sorry

end Export
