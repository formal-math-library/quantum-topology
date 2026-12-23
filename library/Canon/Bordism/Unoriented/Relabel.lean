/-
Relabelling the ends of a bordism along diffeomorphisms.
-/
import Canon.Bordism.Unoriented.Basic
import Canon.Lemmas.Bordism.Unoriented.CollarReparam

/-!
# Relabelling the ends of a bordism

A bordism `W` from `M` to `N` is a manifold together with parametrisations of its two ends by
`M` and `N`.  Changing the parametrisation of an end by a diffeomorphism gives a bordism with
the same underlying manifold and a different source or target.

## Main definitions

* `Unoriented.BordismB.relabelIn W f`: for a diffeomorphism `f : M' ≃ M`, the bordism from `M'` to
  `N` with in-collar `(t, x) ↦ W.inCollar (t, f x)`.
* `Unoriented.BordismB.relabelOut W g`: for a diffeomorphism `g : N ≃ N'`, the bordism from `M` to
  `N'` with out-collar `(t, y) ↦ W.outCollar (t, g⁻¹ y)`.

Both diffeomorphisms point in the direction of the bordism, so that relabelling the cylinder on
the outgoing side along `g : M ≃ N` gives the bordism from `M` to `N` attached to `g`.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M M' N N' : ClosedManifold m}

/-- The bordism `W` from `M` to `N`, seen as a bordism from `M'` to `N` through a
diffeomorphism `f : M' ≃ M`: the manifold and its out-collar are unchanged, and the in-collar
becomes `(t, x) ↦ W.inCollar (t, f x)`. -/
def relabelIn (W : BordismB M N) (f : M'.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ M.carrier) : BordismB M' N where
  carrier := W.carrier
  inCollar := W.inCollar ∘ Prod.map id f
  outCollar := W.outCollar
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      (isLocalDiffeomorph_comp_prodMap_id f W.isLocalDiffeomorph_inCollar)
      W.isLocalDiffeomorph_outCollar
  injective_collar := Manifold.injective_elimCollar
      (injective_comp_prodMap_id f W.injective_inCollar)
      W.injective_outCollar
      ((range_comp_prodMap_id f).symm ▸ W.disjoint_range)
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      ((image_comp_prodMap_id f).symm ▸ W.boundary_eq)

/-- The bordism `W` from `M` to `N`, seen as a bordism from `M` to `N'` through a
diffeomorphism `g : N ≃ N'`: the manifold and its in-collar are unchanged, and the out-collar
becomes `(t, y) ↦ W.outCollar (t, g⁻¹ y)`. -/
def relabelOut (W : BordismB M N) (g : N.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ N'.carrier) : BordismB M N' where
  carrier := W.carrier
  inCollar := W.inCollar
  outCollar := W.outCollar ∘ Prod.map id g.symm
  isLocalDiffeomorph_collar := Manifold.isLocalDiffeomorph_elimCollar
      W.isLocalDiffeomorph_inCollar
      (isLocalDiffeomorph_comp_prodMap_id g.symm W.isLocalDiffeomorph_outCollar)
  injective_collar := Manifold.injective_elimCollar
      W.injective_inCollar
      (injective_comp_prodMap_id g.symm W.injective_outCollar)
      ((range_comp_prodMap_id g.symm).symm ▸ W.disjoint_range)
  boundary_eq_image_collar := Unoriented.BordismB.boundary_eq_elimCollar
      ((image_comp_prodMap_id g.symm).symm ▸ W.boundary_eq)

end BordismB

end

end Unoriented
