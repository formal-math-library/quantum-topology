/-
Boundary components with one image group cobound a product: proof.
-/
import Canon.Bridge.Proofs.Export.Waldhausen.BoundaryGroups
import Canon.Export.Waldhausen.BoundaryProductRegion.Statements
import Canon.Export.Waldhausen.BoundedPiTwo.Proofs

/-!
# A product region between two boundary components
-/

open Metric
open scoped unitInterval

namespace Export

/-- Two boundary components with one image group along a path bound a product.

Route: `Canon.Chartwise.IsCompactSide.nonempty_homeomorph_prod_of_boundary_groups` of the older
part of the library, through `Export.nonempty_homeomorph_prod_of_groups_eq`.  Departures: the manifold is
irreducible as its interior is the open side (`Export.isIrreducible_of_open_side`), so it has a
smooth oriented side model (`Canon.IsIrreducible.exists_sideModel`), and the peripheral rigidity
that the older theorem assumes is proved for that model by
`Canon.Chartwise.isPeripherallyRigid_of_chains` and
`Canon.Chartwise.not_forall_isStageChain_univ`; the vanishing of `π₂(M)` that the older theorem
assumes is `Export.subsingleton_piTwo_of_manifoldBoundary_nonempty_proved`. -/
theorem nonempty_homeomorph_prod_of_boundary_groups_proved {P : Type*} [TopologicalSpace P]
    (h : C(P, ℝ)) (hh : IsCompact {x | 0 ≤ h x}) (hne : {x | 0 ≤ h x} ≠ Set.univ)
    (hb : Manifold3.IsIrreducible {x | 0 < h x})
    {M : Type} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M) (hor : Nonempty (TopManifold.Orientation 3 M))
    (e : M ≃ₜ {x // 0 ≤ h x}) (he : ∀ x : M, h (e x) = 0 ↔ x ∈ TopManifold.boundary 3 M)
    (hinj : Manifold3.IsPi1Injective (TopManifold.boundary 3 M))
    {a c : TopManifold.boundary 3 M}
    (hns : IsEmpty (connectedComponent a ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hac : c ∉ connectedComponent a) (γ : Path (a : M) c)
    (hγ : (FundamentalGroup.map (⟨fun z => (z.1 : M), by fun_prop⟩ : C(connectedComponent a, M))
        ⟨a, mem_connectedComponent⟩).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom =
      (FundamentalGroup.map (⟨fun z => (z.1 : M), by fun_prop⟩ : C(connectedComponent c, M))
        ⟨c, mem_connectedComponent⟩).range) :
    Nonempty (M ≃ₜ connectedComponent a × I) :=
  have hirr : Manifold3.IsIrreducible M := isIrreducible_of_open_side h.continuous e
    (fun x => hM.boundary_eq_other ▸ he x) hb
  nonempty_homeomorph_prod_of_groups_eq (isOrientableManifold_three_of_orientation hM hor)
    (hirr.toOther hM) hM.boundary_eq_other
    (subsingleton_piTwo_of_manifoldBoundary_nonempty_proved hM hor hirr ⟨a, a.2⟩)
    hinj hns hac γ hγ

end Export
