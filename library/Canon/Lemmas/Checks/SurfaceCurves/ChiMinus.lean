/-
The complexity of a compact orientable surface by the Euler characteristics of its components.
-/
import Canon.Lemmas.Bordism.CompactSurface
import Canon.Lemmas.Surface.TypeEuler
import Mathlib.Topology.Connected.Clopen

/-!
# The complexity `χ₋` by the Euler characteristics of the components

Friedl and Vidussi (Twisted Alexander polynomials detect fibered 3-manifolds, page 1) define the
complexity of a surface with connected components `S₁, …, S_k` as the sum of the numbers
`max (-χ(Sᵢ)) 0`.  The definition `Surface.HasChiMinus` uses the closed formula
`2 g + n - 2` for `-χ` instead.  This file proves that both numbers agree, with the connected
components and the Euler characteristic of singular homology.

## Main statements

* `Checks.hasChiMinus_iff_sum_components`: a compact oriented surface, with or without boundary,
  has the complexity of the page and no other.
-/

open scoped Manifold ContDiff
open Set Surface AlgebraicTopology

namespace Checks

/-- The complexity of a space, if it has one, is the sum of `max (-χ) 0` over its connected
components. -/
theorem HasChiMinus.eq_sum_components {S : Type} [TopologicalSpace S] {c : ℕ}
    (h : HasChiMinus S c) :
    (c : ℤ) = ∑ᶠ K : ConnectedComponents S,
      max (-eulerCharacteristic (ConnectedComponents.mk ⁻¹' {K} : Set S)) 0 := by
  obtain ⟨k, C, g, n, hopen, hdisj, hcover, htype, rfl⟩ := h
  -- the pieces are the connected components
  have hclosed : ∀ j, IsClosed (C j) := fun j => by
    have e : (C j)ᶜ = ⋃ i : {i // i ≠ j}, C i := by
      ext x
      obtain ⟨i, hi⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ x : x ∈ ⋃ j, C j)
      rw [mem_compl_iff, mem_iUnion]
      refine ⟨fun hx => ⟨⟨i, fun hij => hx (hij ▸ hi)⟩, hi⟩, ?_⟩
      rintro ⟨i', hi'⟩ hx
      exact disjoint_left.1 (hdisj i'.2) hi' hx
    rw [← isOpen_compl_iff, e]
    exact isOpen_iUnion fun i => hopen i
  have hconn : ∀ j, IsConnected (C j) := fun j =>
    isConnected_iff_connectedSpace.2 (htype j).connectedSpace
  have hcomp : ∀ j, ∀ x ∈ C j, connectedComponent x = C j := fun j x hx =>
    Subset.antisymm (IsClopen.connectedComponent_subset ⟨hclosed j, hopen j⟩ hx)
      ((hconn j).isPreconnected.subset_connectedComponent hx)
  choose x hx using fun j => (hconn j).nonempty
  have hpre : ∀ j, (ConnectedComponents.mk ⁻¹' {(x j : ConnectedComponents S)} : Set S) = C j :=
    fun j => connectedComponents_preimage_singleton.trans (hcomp j _ (hx j))
  have hbij : Function.Bijective fun j => (x j : ConnectedComponents S) := by
    refine ⟨fun i j hij => by_contra fun hne => ?_, fun K => ?_⟩
    · have e : C i = C j := by
        rw [← hpre i, ← hpre j]
        exact congrArg (fun K => (ConnectedComponents.mk ⁻¹' {K} : Set S)) hij
      exact disjoint_left.1 (hdisj hne) (hx i) (e ▸ hx i)
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover.symm ▸ mem_univ y : y ∈ ⋃ j, C j)
      exact ⟨j, ConnectedComponents.coe_eq_coe.2 ((hcomp j _ (hx j)).trans (hcomp j _ hj).symm)⟩
  rw [← finsum_eq_of_bijective (f := fun j => max (-eulerCharacteristic (C j)) 0) _ hbij
    fun j => by rw [hpre j], finsum_eq_sum_of_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [(htype j).eulerCharacteristic_eq_of_compact.2, chiMinusOfType]
  omega

/-- **The complexity of a surface is the number of the page.**  The complexity of a compact
oriented surface with connected components `S₁, …, S_k` is the sum of the `max (-χ(Sᵢ)) 0`. -/
theorem hasChiMinus_iff_sum_components {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (c : ℕ) :
    HasChiMinus S c ↔ (c : ℤ) = ∑ᶠ K : ConnectedComponents S,
      max (-eulerCharacteristic (ConnectedComponents.mk ⁻¹' {K} : Set S)) 0 := by
  refine ⟨HasChiMinus.eq_sum_components, fun h => ?_⟩
  obtain ⟨c', hc'⟩ := BordismB.exists_hasChiMinus_of_compact o
  rwa [Nat.cast_injective (h.trans (HasChiMinus.eq_sum_components hc').symm)]

end Checks
