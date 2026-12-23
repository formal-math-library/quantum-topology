/-
The groups of the edges of a cut stage are not virtually commutative.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Step.CrossingFree
import Canon.Lemmas.Manifold3.Pattern.EdgeNonElementary

/-!
# Hyperbolic surfaces of a cut stage

In the tree of a cut of a stage the stabiliser of an edge is that of a lifted surface, which is
hyperbolic: it is kept by two deck transformations without commuting powers, or it passes through
three vertices in the patterned part.  These are the places of three crossing faces, no two of
which are adjacent, so in both cases the group of the edge is not virtually commutative.

## Main results

* `Canon.TwoSidedCut.smul_ends_eq_iff`: what fixes both ends keeps the lifted surface.
* `Manifold3.Pattern.Cut.edgeGroup_not_virtually_commutative`: the condition for a cut stage.
-/

noncomputable section

open Set Topology TopManifold
open scoped Pointwise

universe u v

/-- **The stabiliser of a lifted surface** is that of the two ends of its edge. -/
theorem Canon.TwoSidedCut.smul_ends_eq_iff {M : Type v} {W : Type u} [TopologicalSpace M]
    [TopologicalSpace W] {p : W → M} (C : Canon.TwoSidedCut M) (hp : Canon.IsUniversalCover p)
    (w₀ : W) [LocallyPathConnectedSpace W] [T2Space M] [PathConnectedSpace M]
    [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (δ : Canon.deckTransformations p) {z : W} (hz : p z ∈ C.surface) :
    (hp.deckLoop w₀ δ • C.minus (hp.pieceAt w₀ C.surface z hz) =
        C.minus (hp.pieceAt w₀ C.surface z hz) ∧
      hp.deckLoop w₀ δ • C.plus (hp.pieceAt w₀ C.surface z hz) =
        C.plus (hp.pieceAt w₀ C.surface z hz)) ↔
      δ • connectedComponentIn (p ⁻¹' C.surface) z = connectedComponentIn (p ⁻¹' C.surface) z := by
  have hz' : p (δ • z) ∈ C.surface := (δ.2 z).symm ▸ hz
  rw [← C.minus_smul, ← C.plus_smul, ← hp.pieceAt_deck w₀ δ z hz hz']
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [Canon.deckTransformations.smul_connectedComponentIn (A := C.surface) _ hz,
      C.connectedComponentIn_preimage_surface hp w₀ hz,
      C.connectedComponentIn_preimage_surface hp w₀ hz', C.ends_injective hloc h₁ h₂]
  · intro h
    have hmem : δ • z ∈ hp.pieceSet w₀ (hp.pieceAt w₀ C.surface z hz) := by
      rw [← C.connectedComponentIn_preimage_surface hp w₀ hz, ← h]
      exact smul_mem_smul_set (mem_connectedComponentIn (F := p ⁻¹' C.surface) hz)
    obtain ⟨hδz, he⟩ := hmem
    exact ⟨congrArg C.minus he, congrArg C.plus he⟩

namespace Manifold3.Pattern.Cut

open Canon

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F} [T2Space X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  [LocallyPathConnectedSpace W] (c : Cut m m') (hX : IsTopologicalManifold 3 X)
  (hp : IsUniversalCover p) (w₀ : W) (st : Stage m p G D)
  [MulAction G (Piece (p w₀) c.C.surfaceᶜ)]
  (hsmul : ∀ g (v : Piece (p w₀) c.C.surfaceᶜ), g • v = hp.deckLoop w₀ (st.deck g) • v)
  {K N : Type} [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D st.sign (Piece (p w₀) c.C.surfaceᶜ) K N)

include hX hp hsmul in
/-- **The surfaces of a cut stage are hyperbolic**: no subgroup of finite index of the group of
an edge is commutative. -/
theorem edgeGroup_not_virtually_commutative (hT : 𝒯.T = c.C.graph (p w₀))
    (hfaces : ∀ x u, u ∈ 𝒯.parentFaces x ↔ x ∈ c.C.vertexSet hp w₀ (st.place u))
    (hD : CoxeterExtension.IsInvariant G D)
    {e : Piece (p w₀) c.C.surfaceᶜ × Piece (p w₀) c.C.surfaceᶜ} (he : 𝒯.T.Adj e.1 e.2)
    {A : Subgroup (CoxeterExtension.Ext hD)} (hA : A.relIndex (𝒯.edgeGroup hD e) ≠ 0) :
    ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a := by
  have hloc := IsSplitting.exists_nhds_loops_null hX
  obtain ⟨x, hx⟩ : ∃ x, (c.C.minus x = e.1 ∧ c.C.plus x = e.2) ∨
      (c.C.minus x = e.2 ∧ c.C.plus x = e.1) := by
    rw [hT] at he
    rcases (c.C.graph_adj_iff hloc).1 he with ⟨x, h₁, h₂⟩ | ⟨x, h₁, h₂⟩
    exacts [⟨x, .inl ⟨h₁, h₂⟩⟩, ⟨x, .inr ⟨h₁, h₂⟩⟩]
  obtain ⟨z, hz, rfl⟩ := hp.exists_pieceAt_eq w₀ x
  rcases c.hyperbolic W p hp z hz with ⟨a, b, ha, hb, hab⟩ | h3
  · have hfix : ∀ δ : deckTransformations p,
        δ • connectedComponentIn (p ⁻¹' c.C.surface) z =
            connectedComponentIn (p ⁻¹' c.C.surface) z →
          st.deck.symm δ • e.1 = e.1 ∧ st.deck.symm δ • e.2 = e.2 := by
      intro δ hδ
      obtain ⟨h₁, h₂⟩ := (c.C.smul_ends_eq_iff hp w₀ hloc δ hz).2 hδ
      rw [hsmul, hsmul, st.deck.apply_symm_apply]
      rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [← e₁, ← e₂]
      exacts [⟨h₁, h₂⟩, ⟨h₂, h₁⟩]
    exact 𝒯.exists_mul_ne_edgeGroup_of_stabilizer hD hA (hfix a ha) (hfix b hb) fun i j hi hj h =>
      hab i j hi hj (by simpa using h.map st.deck.toMonoidHom)
  · obtain ⟨t, ht, ht3⟩ := Set.exists_subset_encard_eq h3
    obtain ⟨y₁, y₂, y₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Set.encard_eq_three.1 ht3
    have hmem : ∀ y ∈ ({y₁, y₂, y₃} : Set W), ∃ u, y ∈ st.place u ∧
        u ∈ 𝒯.parentFaces e.1 ∩ 𝒯.parentFaces e.2 := fun y hy => by
      obtain ⟨hyS, hyV⟩ := ht hy
      obtain ⟨u, hu⟩ := mem_iUnion.1 (st.vertices_cover hyV)
      refine ⟨u, hu, ?_⟩
      have hne : (st.place u ∩ hp.pieceSet w₀ (hp.pieceAt w₀ c.C.surface z hz)).Nonempty :=
        ⟨y, hu, c.C.connectedComponentIn_preimage_surface hp w₀ hz ▸ hyS⟩
      obtain ⟨h₁, h₂⟩ :=
        (c.C.inter_pieceSet_nonempty_iff hp w₀ hloc (st.isPreconnected_place u) _).1 hne
      rw [mem_inter_iff, hfaces, hfaces]
      rcases hx with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [← e₁, ← e₂]
      exacts [⟨h₁, h₂⟩, ⟨h₂, h₁⟩]
    have hsep : ∀ {a b u v}, a ∈ ({y₁, y₂, y₃} : Set W) → b ∈ ({y₁, y₂, y₃} : Set W) → a ≠ b →
        a ∈ st.place u → b ∈ st.place v → u ≠ v ∧ ¬ D.Adj u v := fun {a b u v} ha hb hne hu hv => by
      refine ⟨fun h => hne (st.subsingleton_place_inter c hp v z ⟨h ▸ hu, (ht ha).1⟩
        ⟨hv, (ht hb).1⟩), fun h => ?_⟩
      rcases st.adj_vertices u v h with h' | h'
      · exact h'.notMem_of_mem_left hu (ht ha).2.1
      · exact h'.notMem_of_mem_left hv (ht hb).2.1
    obtain ⟨u₁, hu₁, hm₁⟩ := hmem y₁ (by simp)
    obtain ⟨u₂, hu₂, hm₂⟩ := hmem y₂ (by simp)
    obtain ⟨u₃, hu₃, hm₃⟩ := hmem y₃ (by simp)
    obtain ⟨n₁₂, a₁₂⟩ := hsep (by simp) (by simp) h₁₂ hu₁ hu₂
    obtain ⟨n₁₃, a₁₃⟩ := hsep (by simp) (by simp) h₁₃ hu₁ hu₃
    obtain ⟨n₂₃, -⟩ := hsep (by simp) (by simp) h₂₃ hu₂ hu₃
    exact 𝒯.exists_mul_ne_edgeGroup_of_not_adj hD hA hm₁ hm₂ hm₃ n₁₂ n₁₃ n₂₃ a₁₂ a₁₃

end Manifold3.Pattern.Cut

end
