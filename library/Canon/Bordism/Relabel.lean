/-
Relabelling the ends of a bordism along diffeomorphisms.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Bordism.CollarReparam

/-!
# Relabelling the ends of a bordism

A bordism `W` from `M` to `N` is a manifold together with parametrisations of its two ends by
`M` and `N`.  Changing the parametrisation of an end by an orientation-preserving
diffeomorphism gives a bordism with the same underlying manifold and a different source or
target.

## Main definitions

* `BordismB.relabelIn W f hf`: for an orientation-preserving diffeomorphism `f : M' ≃ M`, the
  bordism from `M'` to `N` with in-collar `(t, x) ↦ W.inCollar (t, f x)`.
* `BordismB.relabelOut W g hg`: for an orientation-preserving diffeomorphism `g : N ≃ N'`, the
  bordism from `M` to `N'` with out-collar `(t, y) ↦ W.outCollar (t, g⁻¹ y)`.

Both diffeomorphisms point in the direction of the bordism, so that relabelling the cylinder on
the outgoing side along `g : M ≃ N` gives the bordism from `M` to `N` attached to `g`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M M' N N' : ClosedOrientedManifold m}

/-- The bordism `W` from `M` to `N`, seen as a bordism from `M'` to `N` through an
orientation-preserving diffeomorphism `f : M' ≃ M`: the manifold, its orientation and its
out-collar are unchanged, and the in-collar becomes `(t, x) ↦ W.inCollar (t, f x)`. -/
def relabelIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier)
    (hf : M'.orientation.Preserves M.orientation f) : BordismB M' N where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.inCollar ∘ Prod.map id f
  outCollar := W.outCollar
  isLocalDiffeomorph_inCollar :=
    isLocalDiffeomorph_comp_prodMap_id f W.isLocalDiffeomorph_inCollar
  injective_inCollar := injective_comp_prodMap_id f W.injective_inCollar
  preserves_inCollar :=
    preserves_comp_prodMap_id f hf W.isLocalDiffeomorph_inCollar W.preserves_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  injective_outCollar := W.injective_outCollar
  reverses_outCollar := W.reverses_outCollar
  disjoint_range := (range_comp_prodMap_id f).symm ▸ W.disjoint_range
  boundary_eq := (image_comp_prodMap_id f).symm ▸ W.boundary_eq

/-- The bordism `W` from `M` to `N`, seen as a bordism from `M` to `N'` through an
orientation-preserving diffeomorphism `g : N ≃ N'`: the manifold, its orientation and its
in-collar are unchanged, and the out-collar becomes `(t, y) ↦ W.outCollar (t, g⁻¹ y)`. -/
def relabelOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier)
    (hg : N.orientation.Preserves N'.orientation g) : BordismB M N' where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.inCollar
  outCollar := W.outCollar ∘ Prod.map id g.symm
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  injective_inCollar := W.injective_inCollar
  preserves_inCollar := W.preserves_inCollar
  isLocalDiffeomorph_outCollar :=
    isLocalDiffeomorph_comp_prodMap_id g.symm W.isLocalDiffeomorph_outCollar
  injective_outCollar := injective_comp_prodMap_id g.symm W.injective_outCollar
  reverses_outCollar :=
    preserves_comp_prodMap_id g.symm (preserves_symm g hg) W.isLocalDiffeomorph_outCollar
      W.reverses_outCollar
  disjoint_range := (range_comp_prodMap_id g.symm).symm ▸ W.disjoint_range
  boundary_eq := (image_comp_prodMap_id g.symm).symm ▸ W.boundary_eq

end BordismB
