/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Bordism.ProperFilling.Exhaustion

/-!
# Chains with a proper manifold as boundary, over compact sets

Let `f` be a proper map of an oriented manifold, and let the image of its locally finite fundamental
cycle be the boundary of a locally finite chain `b`.  The part of `b` over the compact set `K n` is
a finite chain.  Its boundary is the image of the fundamental cycle of the `n`-th part of the
manifold, up to a chain off `K n`.

## Main results

* `BordismB.Exhaustion.exists_chains_of_boundary_eq`.
-/

open Set AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace BordismB.Exhaustion

variable {m : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin (m + 1))) N]
  [IsManifold (𝓡 (m + 1)) ∞ N] {o : Manifold.Orientation (𝓡 (m + 1)) N} {X : Type}
  [TopologicalSpace X] {K : CompactExhaustion X} {f : C(N, X)}

/-- **The finite parts of a locally finite chain** with the image of a manifold as boundary.  The
chain `q n`, which misses `K n`, has the image of the boundary of the `n`-th part as boundary. -/
theorem exists_chains_of_boundary_eq (D : Exhaustion o fun n => f ⁻¹' K n) (hf : IsProperMap f)
    {c : locallyFiniteChains N (m + 1)} (hc : ∀ n t, SimplexMeets t (f ⁻¹' K n) →
      singularChainPush (m + 1) (D.incl n) (D.partCycle n) t = c.1 t)
    {b : locallyFiniteChains X (m + 2)}
    (hb : locallyFiniteBoundary (m + 1) b = locallyFinitePush (m + 1) hf c) :
    ∃ (v : ℕ → singularChain X (m + 2)) (q : ℕ → singularChain X (m + 1)),
      (∀ n s, SimplexMeets s (K n) → v n s = b.1 s) ∧
      (∀ n, v (n + 1) - v n ∈ singularChainsIn X (K n)ᶜ (m + 2)) ∧
      (∀ n, q n ∈ singularChainsIn X (K n)ᶜ (m + 1)) ∧
      (∀ n, singularChainBoundary X (m + 2) (v n) =
        singularChainPush (m + 1) (f.comp (D.incl n)) (D.partCycle n) - q n) ∧
      (∀ n, singularChainBoundary X (m + 1) (q n) = singularChainPush m
        ((f.comp (D.incl n)).comp (D.part n).outEnd) (D.levelCycle n)) ∧
      ∀ n, singularChainBoundary X (m + 2) (v (n + 1) - v n) = q n + singularChainPush (m + 1)
        ((f.comp (D.incl (n + 1))).comp (D.right n)) (D.slabCycle n) - q (n + 1) := by
  let v (n : ℕ) : singularChain X (m + 2) := partOver b (K.isCompact n)
  let q (n : ℕ) : singularChain X (m + 1) := singularChainPush (m + 1) (f.comp (D.incl n))
    (D.partCycle n) - succBoundary X (m + 1) (v n)
  have hv : ∀ n s, SimplexMeets s (K n) → v n s = b.1 s := fun n s hs => partOver_apply b _ hs
  have hvq : ∀ n, singularChainBoundary X (m + 2) (v n) =
      singularChainPush (m + 1) (f.comp (D.incl n)) (D.partCycle n) - q n := fun n =>
    (sub_sub_cancel _ (succBoundary X (m + 1) (v n))).symm
  refine ⟨v, q, hv, fun n => sub_mem_singularChainsIn_compl fun s hs => ?_, fun n =>
    sub_mem_singularChainsIn_compl fun s hs => ?_, hvq, fun n => ?_, fun n => ?_⟩
  · rw [hv n s hs, hv (n + 1) s (hs.mono (K.subset_succ n))]
  · have h1 : (locallyFinitePush (m + 1) hf c).1 s = singularChainPush (m + 1) f
        (singularChainPush (m + 1) (D.incl n) (D.partCycle n)) s :=
      extendChainMap_apply_eq _ (K := K n) (K' := f ⁻¹' K n) (fun s t hst ht => ?_) (hc n) hs
    · rw [singularChainPush_comp, ← h1, ← hb]
      exact locallyFiniteBoundary_apply_eq (hv n) hs
    · obtain ⟨p, hp⟩ := ht
      obtain ⟨_, ⟨t, rfl⟩, ht⟩ := (mem_singularChainsIn_iff _).1
        (singularChainPush_mem_singularChainsIn (m + 1) f (fun _ h => mem_image_of_mem f h)
          (single_mem_singularChainsIn_of_forall_mem s (fun t => mem_range_self t) 1)) _
        (Finsupp.mem_support_iff.2 hst) p
      exact ⟨t, show f _ ∈ K n from ht.symm ▸ hp⟩
  · have h1 : singularChainBoundary X (m + 1) (singularChainPush (m + 1) (f.comp (D.incl n))
        (D.partCycle n)) = singularChainPush m ((f.comp (D.incl n)).comp (D.part n).outEnd)
          (D.levelCycle n) := by
      rw [singularChainPush_comp _ (f.comp _), ← D.boundary_part]
      exact singularChainBoundary_singularChainPush (m + 1) _ _
    rw [map_sub, h1]
    exact (sub_eq_self.2 (singularChainBoundary_singularChainBoundary m (v n)))
  · have h1 : singularChainPush (m + 1) (f.comp (D.incl (n + 1))) (D.partCycle (n + 1)) =
        singularChainPush (m + 1) (f.comp (D.incl n)) (D.partCycle n) + singularChainPush (m + 1)
          ((f.comp (D.incl (n + 1))).comp (D.right n)) (D.slabCycle n) := by
      rw [D.partCycle_succ, map_add, ← singularChainPush_comp, ← singularChainPush_comp]
      refine congrArg (fun g => singularChainPush (m + 1) g (D.partCycle n) + _)
        (ContinuousMap.ext fun w => congrArg f (D.incl_left n w))
    rw [map_sub, hvq, hvq, h1]
    abel

end BordismB.Exhaustion
