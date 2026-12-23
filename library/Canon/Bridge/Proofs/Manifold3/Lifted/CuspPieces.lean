/-
Lifted cusps and lifted pieces preserved by a deck transformation.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.Marking

/-!
# Cusps at a preserved piece

When a deck transformation preserves a lifted piece and a connected set, and the set meets every
lifted surface that is preserved with it, the set reaches the closed region of the piece: otherwise
the first lifted surface towards it would be preserved.

## Main results

* `Canon.TreeSplitting.exists_fixed_adj`: a fixed vertex outside an invariant subtree has a fixed
  neighbour towards the subtree.
* `Canon.TwoSidedCut.inter_region_nonempty_of_fixed`: the set reaches the region.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology

namespace Canon

namespace TreeSplitting

universe u v

variable {H : Type u} [Group H] {V : Type v} [MulAction H V] {T : SimpleGraph V}

/-- A fixed vertex outside a connected set of vertices preserved by an element has a neighbour
towards the set that is fixed by it. -/
theorem exists_fixed_adj (hT : T.IsTree) (hadj : PreservesAdj H T) {S : Set V}
    (hS : (T.induce S).Preconnected) {g : H} (hgS : ∀ x ∈ S, g • x ∈ S) {s : V} (hs : s ∈ S)
    {v : V} (hv : g • v = v) (hvS : v ∉ S) :
    ∃ y, T.Adj v y ∧ g • y = y ∧ s ∈ half T y v := by
  obtain ⟨y, hvy, hy⟩ := exists_adj_mem_half hT (fun h : s = v => hvS (h ▸ hs))
  refine ⟨y, hvy, ?_, hy⟩
  have hgy : T.Adj v (g • y) := hv ▸ hadj g hvy
  have hgs : g • s ∈ half T (g • y) v := by simpa [hv] using smul_mem_half hadj g hy
  obtain ⟨q⟩ := hS ⟨s, hs⟩ ⟨g • s, hgS s hs⟩
  refine eq_of_mem_half hT hgy hvy hgs
    (walk_mem_half (q.map (SimpleGraph.Embedding.induce S).toHom) (fun h => hvS ?_) hy)
  obtain ⟨z, -, hz⟩ := List.mem_map.1 ((SimpleGraph.Walk.support_map _ q) ▸ h)
  exact hz ▸ z.2

end TreeSplitting

namespace TwoSidedCut

universe u v

variable {M : Type v} {W : Type u} [TopologicalSpace M] [TopologicalSpace W] {p : W → M}
  (C : TwoSidedCut M) (hp : IsUniversalCover p) (w₀ : W) [T2Space M] [PathConnectedSpace M]
  [LocallyPathConnectedSpace M] [LocallyPathConnectedSpace W]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))

include hloc

/-- **A preserved connected set reaches a preserved piece**, if it meets every lifted surface
that is preserved with it. -/
theorem inter_region_nonempty_of_fixed {P : Set W} (hP : IsPreconnected P) (hne : P.Nonempty)
    (δ : deckTransformations p) (hδP : (δ • ·) '' P = P) {v : Piece (p w₀) C.surfaceᶜ}
    (hv : hp.deckLoop w₀ δ • v = v)
    (hmeet : ∀ z, p z ∈ C.surface →
      (δ • ·) '' connectedComponentIn (p ⁻¹' C.surface) z =
        connectedComponentIn (p ⁻¹' C.surface) z →
      (connectedComponentIn (p ⁻¹' C.surface) z ∩ P).Nonempty) :
    (P ∩ C.region hp w₀ v).Nonempty := by
  by_contra hvP
  obtain ⟨a, ha⟩ : (C.vertexSet hp w₀ P).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨a, ha⟩ := C.exists_mem_region hp w₀ w
    exact ⟨a, w, hw, ha⟩
  have hS : ∀ x ∈ C.vertexSet hp w₀ P, hp.deckLoop w₀ δ • x ∈ C.vertexSet hp w₀ P := by
    intro x hx
    rw [← hδP, C.vertexSet_smul hp w₀ δ P]
    exact mem_image_of_mem _ hx
  obtain ⟨y, hvy, hy, -⟩ := TreeSplitting.exists_fixed_adj (C.isTree_graph hloc)
    (fun g x x' h => (C.graph_adj_iff hloc).2 (((C.graph_adj_iff hloc).1 h).imp
      (fun ⟨e, h₁, h₂⟩ => ⟨g • e, by rw [C.minus_smul, h₁], by rw [C.plus_smul, h₂]⟩)
      fun ⟨e, h₁, h₂⟩ => ⟨g • e, by rw [C.minus_smul, h₁], by rw [C.plus_smul, h₂]⟩))
    (C.preconnected_induce_vertexSet hp w₀ hloc hP) hS ha hv hvP
  obtain ⟨e, he, hev⟩ : ∃ e, hp.deckLoop w₀ δ • e = e ∧ (C.minus e = v ∨ C.plus e = v) := by
    rcases (C.graph_adj_iff hloc).1 hvy with ⟨e, h₁, h₂⟩ | ⟨e, h₁, h₂⟩
    · exact ⟨e, C.ends_injective hloc (by rw [C.minus_smul, h₁, hv])
        (by rw [C.plus_smul, h₂, hy]), .inl h₁⟩
    · exact ⟨e, C.ends_injective hloc (by rw [C.minus_smul, h₁, hy])
        (by rw [C.plus_smul, h₂, hv]), .inr h₂⟩
  obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ e
  have hδz : p (δ • z) ∈ C.surface := (show p (δ • z) = p z from δ.2 z).symm ▸ hz
  have himg : (δ • ·) '' connectedComponentIn (p ⁻¹' C.surface) z =
      connectedComponentIn (p ⁻¹' C.surface) z := by
    have h := δ.1.image_connectedComponentIn (show z ∈ p ⁻¹' C.surface from hz)
    have hpre : δ.1 '' (p ⁻¹' C.surface) = p ⁻¹' C.surface := by
      rw [δ.1.image_eq_preimage_symm]
      ext y
      simp only [mem_preimage]
      rw [← δ.2, δ.1.apply_symm_apply]
    rw [hpre] at h
    refine h.trans ?_
    show connectedComponentIn _ (δ • z) = _
    rw [C.connectedComponentIn_preimage_surface hp w₀ hδz,
      C.connectedComponentIn_preimage_surface hp w₀ hz, hp.pieceAt_deck w₀ δ z hz hδz, he]
  obtain ⟨w, hwz, hwP⟩ := hmeet z hz himg
  rw [C.connectedComponentIn_preimage_surface hp w₀ hz] at hwz
  exact hvP ⟨w, hwP, C.pieceSet_subset_region hp w₀ hev hwz⟩

end TwoSidedCut

end Canon

end
