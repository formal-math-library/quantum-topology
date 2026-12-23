/-
The distance bound for atoroidal manifolds, as a hypothesis of the toroidal case.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Setting
import Canon.Manifold.Orientation
import Canon.Manifold3.Irreducible
import Canon.Manifold3.TorusDecomposition.Proofs.Setup

/-!
# The atoroidal case

The toroidal case of the cyclic surgery theorem reduces to the bound for geometrically atoroidal
manifolds, which is proved with the hyperbolic structure.

## Main definitions

* `Manifold3.CyclicSurgery.AtoroidalBound`
-/

open Set
open scoped Manifold ContDiff

namespace Manifold3.CyclicSurgery

/-- The distance bound for geometrically atoroidal irreducible manifolds bounded by one torus. -/
def AtoroidalBound : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M],
    Manifold.IsOrientableB (𝓡∂ 3) M → IsIrreducible M → IsEmpty (SeifertFibration M) →
    NormalSurfaces.TorusUniqueness.IsGeomAtoroidal M → ∀ TM : BoundaryTori M 1,
      BoundsCyclicSlopes M ⟨TM.torus 0, (TM.isEmbedding 0).continuous⟩

end Manifold3.CyclicSurgery
