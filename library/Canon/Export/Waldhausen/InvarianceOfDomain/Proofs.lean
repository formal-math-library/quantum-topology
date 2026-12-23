/-
Invariance of domain into manifolds with boundary: proof.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.OpenImage
import Canon.Export.Waldhausen.InvarianceOfDomain.Statements

/-!
# Invariance of domain into manifolds with boundary

The proof of `Export.isOpenEmbedding_of_injective`.
-/

open Set Topology

namespace Export

/-- An injective continuous map of an open Euclidean set into a manifold is an open embedding
that misses the boundary.

Route: `Canon.IsTopologicalManifoldWithBoundary.isOpenEmbedding_of_injective` and
`Canon.IsTopologicalManifoldWithBoundary.isOpen_image`, which rest on Brouwer's invariance of
domain in `ℝⁿ`, through `Export.isOpenEmbedding_domRestrict_of_injOn` and
`Export.disjoint_image_boundary_of_injOn`. Departure: dimension `0`, which the older theorem
leaves out, is the discreteness of a manifold of dimension `0`. The order instances of `Disjoint`
are written out, as the imports of the proof make Lean pick other terms for them. -/
theorem isOpenEmbedding_of_injective_proved {n : ℕ} {M : Type*} [TopologicalSpace M]
    (hM : TopManifold.IsTopologicalManifold n M) {U : Set (EuclideanSpace ℝ (Fin n))}
    (hU : IsOpen U) {j : EuclideanSpace ℝ (Fin n) → M} (hj : ContinuousOn j U)
    (hji : InjOn j U) :
    IsOpenEmbedding (fun x : U => j x) ∧
      ∀ [NeZero n], @Disjoint (Set M)
        (@ChainCompletePartialOrder.toPartialOrder _
          (@ChainCompletePartialOrder.instOfCompleteLattice _
            (@CompleteBooleanAlgebra.toCompleteLattice _
              (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra _
                Set.instCompleteAtomicBooleanAlgebra))))
        (@HeytingAlgebra.toOrderBot _
          (@Order.Frame.toHeytingAlgebra _
            (@CompleteDistribLattice.toFrame _
              (@CompleteBooleanAlgebra.toCompleteDistribLattice _
                (@CompleteAtomicBooleanAlgebra.toCompleteBooleanAlgebra _
                  Set.instCompleteAtomicBooleanAlgebra)))))
        (j '' U) (TopManifold.boundary n M) :=
  ⟨isOpenEmbedding_domRestrict_of_injOn hM hU hj hji,
    fun {_} => disjoint_image_boundary_of_injOn hM hU hj hji⟩

end Export
