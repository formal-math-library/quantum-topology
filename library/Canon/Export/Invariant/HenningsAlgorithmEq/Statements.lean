/-
The normalised value of the Hennings algorithm does not depend on the surgery link.
-/
import Canon.Export.Invariant.HenningsAlgorithm
import Canon.Kirby.Surgery

/-!
# Independence of the surgery link

For two framed links presenting one closed oriented 3-manifold, the values of the Hennings
algorithm agree after division by `λ(v)^σ₊ λ(v⁻¹)^σ₋`.
-/

open scoped Manifold ContDiff TensorProduct

namespace Export

/-- Let `H` be a Hopf algebra over a field `k` with universal R-matrix `R = ∑ j, s j ⊗ t j` and
ribbon element `v`, and `λ` a right integral on `H` with `λ(v) λ(v⁻¹) ≠ 0`. The balancing element
`u v⁻¹` is a unit `G`. If the framed links `L` and `L'` both present the closed oriented
3-manifold `M` by surgery and `T`, `T'` are values of the algorithm on them, then
`λ(v)^(-σ₊) λ(v⁻¹)^(-σ₋) T` is the same for `L` as for `L'`, where `σ₊` and `σ₋` count the
positive and the negative eigenvalues of the linking matrix.

Catalogue: qt-thm-w-export-henningsalgorithm-eq -/
theorem henningsAlgorithm_eq (k : Type*) [Field k] (H : Type*) [Ring H] [HopfAlgebra k H]
    (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam)
    (hne : lam v * lam (Ring.inverse v) ≠ 0)
    (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
    [BoundarylessManifold (𝓡∂ 3) M] (o : Manifold.Orientation (𝓡∂ 3) M) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      ∀ (n n' : ℕ)
        (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n')
        (T T' : k), Kirby.IsSurgery L M o → Kirby.IsSurgery L' M o →
        IsHenningsAlgorithmValue lam G s t v L T → IsHenningsAlgorithmValue lam G s t v L' T' →
        lam v ^ (-(((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia : ℤ)) *
            lam (Ring.inverse v) ^
              (-(((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia : ℤ)) *
            T =
          lam v ^ (-(((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).posInertia : ℤ)) *
            lam (Ring.inverse v) ^
              (-(((L'.toLink.linkingMatrix L'.framing).map (Int.cast : ℤ → ℝ)).negInertia : ℤ)) *
            T' :=
  sorry

end Export
