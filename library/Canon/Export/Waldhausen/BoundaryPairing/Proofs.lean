/-
Peripheral isomorphisms pair the boundaries: proof.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.BoundaryGroups
import Canon.Export.Waldhausen.BoundaryPairing.Statements

/-!
# Pairing the boundaries along an isomorphism of fundamental groups
-/

open Metric

namespace Export

/-- An isomorphism that respects the peripheral structures gives a homeomorphism of the boundaries
and a matching of path classes along it, which a homeomorphism can only realise by inducing it.

Route: `Canon.PreservesPeripheralStructure.exists_boundary_pairing`, which
uses the theorem of Dehn, Nielsen and Baer on each component, through
`Export.exists_boundary_pairing_of_preserves`; the structures are carried over by
`Canon.preservesPeripheralStructure_iff`, orientability by
`Export.isOrientableManifold_three_of_orientation`, equality of subgroups by
`Export.map_range_map_eq_iff`.  The theorem asks that the source have boundary and no
boundary sphere; both are derived from the same properties of the target and the isomorphism
(`Export.isEmpty_component_sphere_of_preserves`). -/
theorem exists_boundary_pairing_proved {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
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
  let ⟨h, Θ, h_trans, h_sub, hind⟩ :=
    exists_boundary_pairing_of_preserves (isOrientableManifold_three_of_orientation hM hMo)
      (isOrientableManifold_three_of_orientation hN hNo) hM.boundary_eq_other hN.boundary_eq_other
      hNb hMi hNi hns hsepM hsepN φ
      ((Canon.preservesPeripheralStructure_iff hN hM φ).2 hφ.image_eq)
  ⟨h, ⟨Θ, h_trans, h_sub⟩, fun H ⟨hH, he⟩ => hind H hH he⟩

end Export
