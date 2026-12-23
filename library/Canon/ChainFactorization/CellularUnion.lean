import Canon.Lemmas.ChainFactorization.CellularUnion.Classes

/-!
# Disjoint union of chains of cells

Disjoint union of surfaces gives a bilinear map of the cellular chain complexes of open–closed
surfaces, additive in the degrees.

## Main definitions

* `ChainFactorization.CellList.unionChains`: the bilinear map induced by disjoint union.
-/

universe w u

noncomputable section

namespace ChainFactorization.CellList

variable (K : Type w) [CommRing K] {L : Type u} (d : ℤ) (α β α' β' : OpenClosedBoundary L)

/-- Disjoint union of chains: the bilinear extension of disjoint union of cells, the first
factor in front, so that no sign occurs. -/
def unionChains :
    SurfaceChains K d α β →ₗ[K] SurfaceChains K d α' β' →ₗ[K]
      SurfaceChains K d (α.union α') (β.union β') :=
  liftChains₂ (fun l r => chainClass K d (l.disjointUnion r))
    respectsRelations_disjointUnion_left respectsRelations_disjointUnion_right

variable {K d α β α' β'}

/-- The union of the chains of two lists is the chain of their union. -/
theorem unionChains_chainClass (l : CellList α β) (r : CellList α' β') :
    unionChains K d α β α' β' (chainClass K d l) (chainClass K d r) =
      chainClass K d (l.disjointUnion r) := by
  by_cases hl : l.IsNodal
  · by_cases hr : r.IsNodal
    · exact liftChains₂_chainClass _ _ hl hr
    · rw [chainClass_eq_zero hr, map_zero,
        chainClass_eq_zero fun h => hr h.of_disjointUnion_right]
  · rw [chainClass_eq_zero hl, map_zero, LinearMap.zero_apply,
      chainClass_eq_zero fun h => hl h.of_disjointUnion_left]

end ChainFactorization.CellList

end
