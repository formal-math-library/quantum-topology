/-
Peripheral isomorphisms pair the boundaries: statement.
-/
import Canon.Export.Waldhausen.PathClassMatching
import Canon.Manifold3.Incompressible
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation
import Canon.Topology.ThreeManifold.PeripheralStructure

/-!
# Pairing the boundaries along an isomorphism of fundamental groups
-/

open Metric

namespace Export

/-- Let `M` and `N` be compact connected orientable 3-manifolds, `∂N` nonempty, both boundaries
injective on fundamental groups, no component of `∂N` a 2-sphere, and in each manifold boundary
points in different components having peripheral subgroups that no path conjugates one onto the
other. Let `φ : π₁(M, x) → π₁(N, y)` be an isomorphism that respects the peripheral structures.
Then there are a homeomorphism `h : ∂M → ∂N` and a matching `Θ` of path classes along
`h` (`Export.PathClassMatching`) such that every homeomorphism `H : M → N` that extends `h` and
realises `Θ` induces `φ`, up to a change of base point along a path.

Catalogue: qt-thm-w-export-preservesperipheralstructure-exists-boundary-pairing
Convention: `M` and `N` are assumed compact and connected; without compactness surfaces are not determined by their groups. -/
theorem exists_boundary_pairing {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [CompactSpace M] [ConnectedSpace M] [CompactSpace N] [ConnectedSpace N]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hN : TopManifold.IsTopologicalManifold 3 N)
    (hMo : Nonempty (TopManifold.Orientation 3 M))
    (hNo : Nonempty (TopManifold.Orientation 3 N))
    (hNb : (TopManifold.boundary 3 N).Nonempty)
    (hMi : Manifold3.IsPi1Injective (TopManifold.boundary 3 M))
    (hNi : Manifold3.IsPi1Injective (TopManifold.boundary 3 N))
    (hns : ∀ b : TopManifold.boundary 3 N,
      IsEmpty (connectedComponent b ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hsepM : ∀ (a c : TopManifold.boundary 3 M) (γ : Path (a : M) c),
      (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(TopManifold.boundary 3 M, M)) a).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
        (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(TopManifold.boundary 3 M, M)) c).range →
      c ∈ connectedComponent a)
    (hsepN : ∀ (a c : TopManifold.boundary 3 N) (γ : Path (a : N) c),
      (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(TopManifold.boundary 3 N, N)) a).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
        (FundamentalGroup.map
          (⟨Subtype.val, continuous_subtype_val⟩ : C(TopManifold.boundary 3 N, N)) c).range →
      c ∈ connectedComponent a)
    {x : M} {y : N} (φ : FundamentalGroup M x ≃* FundamentalGroup N y)
    (hφ : φ.RespectsPeripheralStructure) :
    ∃ (h : TopManifold.boundary 3 M ≃ₜ TopManifold.boundary 3 N) (Θ : PathClassMatching h),
      ∀ H : M ≃ₜ N, Θ.IsRealisedBy H →
        ∃ δ : Path (H x) y, ∀ g : FundamentalGroup M x,
          φ g = FundamentalGroup.fundamentalGroupMulEquivOfPath δ
            (FundamentalGroup.map (H : C(M, N)) x g) :=
  sorry

end Export
