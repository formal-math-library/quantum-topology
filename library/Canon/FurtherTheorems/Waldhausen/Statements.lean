/-
3-manifolds with incompressible boundary are determined by their fundamental group and its
peripheral structure: statement.
-/
import Canon.Manifold3.Incompressible
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation
import Canon.Topology.ThreeManifold.PeripheralStructure

/-!
# The peripheral structure determines the manifold

* `FurtherTheorems.nonempty_homeomorph_of_respectsPeripheralStructure`: Waldhausen's classification of
  the compact, orientable, irreducible 3-manifolds with non-empty incompressible boundary by the
  fundamental group with its peripheral structure.
-/

namespace FurtherTheorems

open Metric Manifold3

/-- **The fundamental group with its peripheral structure determines the manifold** (Waldhausen).
Let `N` and `N'` be compact, orientable, irreducible 3-manifolds with non-empty incompressible
boundary: the inclusion of the boundary is injective on fundamental groups at every base point, and
no boundary component is a 2-sphere.  If some isomorphism `φ : π₁(N, x) → π₁(N', x')` carries the
peripheral structure of `N`, the conjugacy classes of subgroups that its boundary components
determine, onto the peripheral structure of `N'`, then `N` and `N'` are homeomorphic.

Either manifold, or both, may be an `I`-bundle over a surface.

Catalogue: qt-thm-w-part-waldhausen-haken-1
Convention: manifolds are connected, as we read all spaces of the source to be; without this the claim, as we formalise it, fails in Lean. -/
theorem nonempty_homeomorph_of_respectsPeripheralStructure
    {N N' : Type*} [TopologicalSpace N] [TopologicalSpace N']
    [CompactSpace N] [ConnectedSpace N] [CompactSpace N'] [ConnectedSpace N']
    (hN : TopManifold.IsTopologicalManifold 3 N) (hN' : TopManifold.IsTopologicalManifold 3 N')
    (ho : Nonempty (TopManifold.Orientation 3 N)) (ho' : Nonempty (TopManifold.Orientation 3 N'))
    (hi : IsIrreducible N) (hi' : IsIrreducible N')
    (hb : (TopManifold.boundary 3 N).Nonempty) (hb' : (TopManifold.boundary 3 N').Nonempty)
    (hπ : IsPi1Injective (TopManifold.boundary 3 N))
    (hπ' : IsPi1Injective (TopManifold.boundary 3 N'))
    (hs : ∀ b : TopManifold.boundary 3 N,
      IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs' : ∀ b : TopManifold.boundary 3 N',
      IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {x : N} {x' : N'} (φ : FundamentalGroup N x ≃* FundamentalGroup N' x')
    (hφ : φ.RespectsPeripheralStructure) :
    Nonempty (N ≃ₜ N') := sorry

end FurtherTheorems
