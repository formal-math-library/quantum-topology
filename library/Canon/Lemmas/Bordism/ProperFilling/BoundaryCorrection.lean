/-
Maps of manifolds that realise a chain up to a chain in the boundary.
-/
import Canon.Lemmas.Manifold.FundamentalChainSplit

/-!
# Realisations up to a chain in the boundary

A proper map of an oriented manifold realises a locally finite chain if it sends a fundamental chain
to the given one, up to a boundary.  If it does so up to the image of a chain of the boundary, then
it does so for another fundamental chain.

## Main results

* `BordismB.exists_realisation_of_boundary_eq_sub`: the other fundamental chain.
-/

open AlgebraicTopology Set
open scoped Manifold ContDiff

namespace BordismB

variable {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N] {X : Type} [TopologicalSpace X]

/-- **Chains in the boundary** may be moved into the fundamental chain: if the map `F` of `W`
realises the chain `b` up to the image of a chain `v` of the boundary `N`, then it realises `b` with
another fundamental chain. -/
theorem exists_realisation_of_boundary_eq_sub {o : Manifold.Orientation (𝓡 (m + 1)) N} {f : C(N, X)}
    (hf : IsProperMap f) {W : Type} [TopologicalSpace W] [T2Space W]
    [ChartedSpace (EuclideanHalfSpace (m + 2)) W] [IsManifold (𝓡∂ (m + 2)) ∞ W]
    {oW : Manifold.Orientation (𝓡∂ (m + 2)) W} {j : N → W} {F : C(W, X)} (hF : IsProperMap F)
    (hjW : o.IsBoundary j oW) (hFj : ∀ x, F (j x) = f x) {w : locallyFiniteChains W (m + 2)}
    (hw : Manifold.IsFundamentalChain oW 1 w) {b : locallyFiniteChains X (m + 2)}
    (v : locallyFiniteChains N (m + 2)) {e : locallyFiniteChains X (m + 3)}
    (he : locallyFiniteBoundary (m + 2) e =
      locallyFinitePush (m + 2) hF w - (b + locallyFinitePush (m + 2) hf v)) :
    ∃ w' : locallyFiniteChains W (m + 2), Manifold.IsFundamentalChain oW 1 w' ∧
      locallyFiniteBoundary (m + 2) e = locallyFinitePush (m + 2) hF w' - b := by
  have hj : IsProperMap (⟨j, hjW.1.continuous⟩ : C(N, W)) :=
    (Topology.IsClosedEmbedding.mk hjW.2.1
      (hjW.2.2.1 ▸ (𝓡∂ (m + 2)).isClosed_boundary (n := ∞) (by simp))).isProperMap
  refine ⟨_, hw.add_boundary_add 0 (e := -locallyFinitePush (m + 2) hj v)
    (neg_mem (locallyFinitePush_mem hj (S := univ)
      (fun x _ => hjW.2.2.1.le (mem_range_self x)) fun s _ t => mem_univ _)), ?_⟩
  rw [he, map_zero, add_zero, map_add, map_neg,
    ← locallyFinitePush_comp (m + 2) hj hF hf (ContinuousMap.ext hFj).symm]
  abel

end BordismB
