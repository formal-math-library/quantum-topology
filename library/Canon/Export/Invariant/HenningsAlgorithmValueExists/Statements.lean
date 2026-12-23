/-
The Hennings algorithm gives a value on every framed link.
-/
import Canon.Export.Invariant.HenningsAlgorithm

/-!
# The algorithm applies to every framed link

For any right integral, every framed link in space has a value of the Hennings algorithm.
-/

open scoped Manifold ContDiff TensorProduct

namespace Export

/-- Let `H` be a finite-dimensional Hopf algebra over a field `k` with universal R-matrix
`R = ∑ j, s j ⊗ t j` and ribbon element `v`, and `λ` a right integral on `H`; it may vanish at `v`
or at `v⁻¹`. The balancing element `u v⁻¹` is a unit `G`, and every framed link in 3-space has a
value of the Hennings algorithm, the link being read in the 3-sphere by the inverse of the
stereographic projection.

Catalogue: qt-thm-w-export-isrightintegral-exists-ishenningsalgorithmvalue -/
theorem isRightIntegral_exists_isHenningsAlgorithmValue (k : Type*) [Field k] (H : Type*) [Ring H]
    [HopfAlgebra k H] [Module.Finite k H]
    (R : H ⊗[k] H) (v : H) (hv : Hopf.IsRibbonElement k R v)
    {ι : Type*} [Fintype ι] (s t : ι → H) (hR : R = ∑ j, s j ⊗ₜ[k] t j)
    (lam : H →ₗ[k] k) (hlam : Hopf.IsRightIntegralOn k lam) :
    ∃ G : Hˣ, (G : H) = Hopf.balancingElement k R v ∧
      ∀ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
        ∃ T, IsHenningsAlgorithmValue lam G s t v L.toSphere T :=
  sorry

end Export
