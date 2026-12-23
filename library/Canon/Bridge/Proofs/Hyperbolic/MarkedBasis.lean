/-
The basis of the cusps given by marked boundary tori.
-/
import Canon.Bridge.Proofs.Hyperbolic.CuspData
import Canon.Bridge.Proofs.Hyperbolic.Ends

/-!
# The marked basis of the cusps

The interior of a compact orientable manifold with boundary tori, with a complete hyperbolic
structure of finite volume, has a basis of its cusps in the numbering and with the markings of the
tori.

## Main results

* `Hyperbolic.CompleteStructure.exists_cuspBasis_boundaryTori`: the marked basis.
-/

noncomputable section

open Set Topology
open scoped Manifold ContDiff

namespace Hyperbolic

namespace CompleteStructure

variable {N : Type*} [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {k : ℕ}

/-- The interior of a compact orientable manifold with boundary tori, with a complete hyperbolic
structure of finite volume, has a basis of the cusps in which the curve with coefficients `(p, q)`
on each torus has slope `(p, q)` at the cusp of the same index. -/
theorem exists_cuspBasis_boundaryTori [CompactSpace N] (T : Manifold3.BoundaryTori N k)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) N) (S : CompleteStructure ((𝓡∂ 3).interior N))
    (hvol : S.volume < ⊤) :
    ∃ c : S.CuspBasis k, ∀ j p q,
      S.HasSlope Subtype.val (T.curve j p q) (c.meridian j) (c.longitude j) p q := by
  obtain ⟨-, n, ⟨c⟩⟩ := S.exists_cuspBasis_interior hor hvol
  obtain ⟨-, -, c', -, hc', -⟩ := c.exists_equiv_boundaryTori T IsEmbedding.subtypeVal
    Subtype.range_coe (Or.inl ‹_›)
  exact ⟨c', hc'⟩

end CompleteStructure

end Hyperbolic
