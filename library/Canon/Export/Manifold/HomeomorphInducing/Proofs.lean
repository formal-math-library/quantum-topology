/-
Realisation of isomorphisms of surface groups by homeomorphisms: proof.
-/
import Canon.Bridge.Proofs.Export.Manifold.DehnNielsenBaer
import Canon.Export.Manifold.HomeomorphInducing.Statements

/-!
# Homeomorphisms inducing a given isomorphism: proof

The theorem of the other part of the library, read in the group of loops multiplied by concatenation.
-/

namespace Export.Manifold

open FundamentalGroup

/-- Let `F` and `S` be connected closed orientable surfaces, the fundamental group of `F` at `x`
nontrivial, and `ψ` an isomorphism of fundamental groups: it is induced by a homeomorphism and
the change of base point along a path.

Route: `Canon.exists_homeomorph_inducing` of the other part of the library, applied to the opposite of `ψ`;
a homological orientation gives the smooth one through smoothing of surfaces and
`Manifold.isOrientableB_iff_nonempty_orientation`. -/
theorem exists_homeomorph_inducing_proved {F S : Type} [TopologicalSpace F] [TopologicalSpace S]
    [ConnectedSpace F] [ConnectedSpace S]
    (hF : TopManifold.IsClosedManifold 2 F) (hFo : Nonempty (TopManifold.Orientation 2 F))
    (hS : TopManifold.IsClosedManifold 2 S) (hSo : Nonempty (TopManifold.Orientation 2 S))
    {x : F} [Nontrivial (FundamentalGroup F x)] {y : S} (ψ : Concat F x ≃* Concat S y) :
    ∃ (g : F ≃ₜ S) (q : Path (g x) y), ∀ a : Concat F x,
      ψ a = Concat.basepointChange q (Concat.map (g : C(F, S)) rfl a) := by
  obtain ⟨g, q, hgq⟩ := Export.exists_homeomorph_inducing_of_orientation hF hFo hS hSo
    (MulEquiv.op.symm ψ)
  refine ⟨g, q, fun a => MulOpposite.unop_injective ?_⟩
  have hmap : FundamentalGroup.mapOfEq (g : C(F, S)) (rfl : g x = g x) a.unop =
      FundamentalGroup.map (g : C(F, S)) x a.unop := by
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  exact ((congrArg (fundamentalGroupMulEquivOfPath q) hmap).trans (hgq a.unop)).symm

end Export.Manifold
