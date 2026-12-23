/-
The real fibred classes of an irreducible 3-manifold fill the open cones over faces of the Thurston
norm ball: the proof.
-/
import Canon.FurtherTheorems.FibredClass.Proofs

/-!
# Real fibred classes and the Thurston norm ball of irreducible manifolds: the proof

## Main results

* `FurtherTheorems.FibredClass.setOf_isFibred_eq_iUnion_of_isIrreducible_proved`
-/

open Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.FibredClass

/-- **The real fibred classes fill the open fibred cones**, for irreducible manifolds (Thurston).
Let `M` be a compact, connected, orientable, irreducible 3-manifold with empty or toroidal boundary
whose Thurston norm is not identically zero.  There are finitely many top-dimensional faces
`F₁, …, F_k` of the Thurston norm ball, possibly none, such that the set of the fibred classes in
`H¹(M; ℝ)`, those represented by closed one-forms without zeros, also when restricted to the
boundary, is the union of the open cones over them.

Route: `setOf_isFibred_eq_iUnion_proved`, which needs neither irreducibility nor a toroidal
boundary. -/
theorem setOf_isFibred_eq_iUnion_of_isIrreducible_proved
    {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (o : Manifold.Orientation (𝓡∂ 3) M) (_hM : IsIrreducible M) (_hb : HasToroidalBoundary M)
    (x₀ : M) :
    ∃ p : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm p ∧
      (∀ q : Seminorm ℝ (RealFirstCohomology M x₀), IsThurstonSeminorm q → q = p) ∧
      (p ≠ 0 → ∃ 𝓕 : Set (Set (RealFirstCohomology M x₀)), 𝓕.Finite ∧
        (∀ F ∈ 𝓕, p.IsTopDimensionalFace F) ∧
        {v | IsFibred v} = ⋃ F ∈ 𝓕, Seminorm.openConeOver F) :=
  setOf_isFibred_eq_iUnion_proved o x₀

end FurtherTheorems.FibredClass
