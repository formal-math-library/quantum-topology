import Canon.Bridge.Proofs.Export.Manifold.SurfaceOrientable
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnNielsenBaer

/-!
# Surface group isomorphisms

The other part of the library's realisation theorem for closed surfaces with orientations in local homology.

## Main result

* `Export.exists_homeomorph_inducing_of_orientation`
-/

noncomputable section

namespace Export

/-- An isomorphism of fundamental groups of closed connected surfaces, oriented in local homology
and not simply connected, is induced by a homeomorphism and a path of base points. -/
theorem exists_homeomorph_inducing_of_orientation {F S : Type} [TopologicalSpace F]
    [TopologicalSpace S] [ConnectedSpace F] [ConnectedSpace S]
    (hF : TopManifold.IsClosedManifold 2 F) (hFo : Nonempty (TopManifold.Orientation 2 F))
    (hS : TopManifold.IsClosedManifold 2 S) (hSo : Nonempty (TopManifold.Orientation 2 S))
    {x : F} [Nontrivial (FundamentalGroup F x)] {y : S}
    (ψ : FundamentalGroup F x ≃* FundamentalGroup S y) :
    ∃ (g : F ≃ₜ S) (q : Path (g x) y), ∀ a,
      FundamentalGroup.fundamentalGroupMulEquivOfPath q (FundamentalGroup.map (g : C(F, S)) x a) =
        ψ a :=
  Canon.exists_homeomorph_inducing hF.toOther hS.toOther
    (isOrientableManifold_two_of_orientation hF hFo)
    (isOrientableManifold_two_of_orientation hS hSo) ψ

end Export
