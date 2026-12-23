/-
No piece of a cut stage is a product over a side.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.Stage
import Canon.Lemmas.Manifold3.Pattern.EdgeIndex
import Canon.Lemmas.TopManifold.Double

/-!
# No piece of a cut stage is a product over a side

In the tree of pieces of a cut of a stage an edge group has infinite index in its vertex group.
Either the stabiliser of the lifted surface has infinite index in that of the lifted piece, or the
piece keeps part of the pattern off the traces; this part has an ideal vertex, two opposite faces
of which lie in the piece alone, and their reflections generate an infinite dihedral group.

The tree enters through its regions: each vertex has its own lifted piece, moved with it, the
faces at it are those whose places meet the closure of the piece, and across each edge lies a
lifted surface which the common stabiliser of the ends keeps.

## Main results

* `Manifold3.Pattern.Cut.relIndex_edgeGroup_eq_zero`: the field `relIndex_eq_zero` of a cut stage.
-/

noncomputable section

open Set TopManifold MulAction
open scoped Pointwise

namespace Manifold3.Pattern

variable {X X' W : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace W]
  {m : Marking X} {m' : Marking X'} {p : W → X} {G F : Type} [Group G] [MulAction G F]
  {D : SimpleGraph F}

/-- A part of the pattern off the traces that reaches a lifted piece lies in it, and holds two
distinct faces that are not adjacent. -/
theorem Cut.exists_not_adj_of_mem_closure [T2Space X] [LocallyConnectedSpace W]
    (hX : IsTopologicalManifold 3 X) (c : Cut m m') (hp : Canon.IsUniversalCover p)
    (st : Stage m p G D) {v w : W}
    (hw : w ∈ p ⁻¹' (m.patterned \ m.traces))
    (hwv : w ∈ closure (connectedComponentIn (p ⁻¹' c.C.surfaceᶜ) v)) :
    ∃ a b, a ≠ b ∧ ¬ D.Adj a b ∧ st.place a ⊆ connectedComponentIn (p ⁻¹' c.C.surfaceᶜ) v ∧
      st.place b ⊆ connectedComponentIn (p ⁻¹' c.C.surfaceᶜ) v := by
  set O := p ⁻¹' c.C.surfaceᶜ
  have hO : IsOpen O :=
    c.C.isCompact.isClosed.isOpen_compl.preimage hp.isCoveringMap.continuous
  have hbd : m.patterned ⊆ boundary 3 X :=
    closure_minimal sdiff_subset
      (TopManifold.isClosed_boundary_of_forall_exists_chart hX.exists_halfSpace_chart)
  have hoff : p ⁻¹' (m.patterned \ m.traces) ⊆ O :=
    fun z hz hzS => hz.2 (c.rim_subset ⟨hzS, hbd hz.1⟩)
  obtain ⟨z, hzw, hzv⟩ := mem_closure_iff.1 hwv _ hO.connectedComponentIn
    (mem_connectedComponentIn (hoff hw))
  have heq : connectedComponentIn O w = connectedComponentIn O v :=
    (connectedComponentIn_eq hzw).trans (connectedComponentIn_eq hzv).symm
  have hsub : connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w ⊆ connectedComponentIn O v :=
    heq ▸ connectedComponentIn_mono w hoff
  obtain ⟨a, b, a', b', ⟨⟨-, -, -, -, hne, -, hadj, -⟩, -⟩, hpl⟩ := st.spare w hw
  exact ⟨a, a', hne, hadj, (hpl a (.inl rfl)).trans hsub,
    (hpl a' (.inr (.inr (.inl rfl)))).trans hsub⟩

/-- **No piece is a product over a side.**  In a tree of pieces along the regions of a cut of a
stage every edge group has infinite index in its vertex group. -/
theorem Cut.relIndex_edgeGroup_eq_zero [T2Space X] [LocallyConnectedSpace W]
    (hX : IsTopologicalManifold 3 X) (c : Cut m m') (hp : Canon.IsUniversalCover p)
    (st : Stage m p G D) {V K N : Type} [MulAction G V] [MulAction G K] [MulAction G N]
    (𝒯 : TreeOfPieces G D st.sign V K N) (hD : CoxeterExtension.IsInvariant G D)
    (R : V → Set W) (hR : ∀ x, ∃ v, p v ∉ c.C.surface ∧
      R x = connectedComponentIn (p ⁻¹' c.C.surfaceᶜ) v)
    (hinj : Function.Injective R) (hsmul : ∀ (g : G) x, R (g • x) = st.deck g • R x)
    (hfaces : ∀ x u, u ∈ 𝒯.parentFaces x ↔ (st.place u ∩ closure (R x)).Nonempty)
    (hwall : ∀ x y, 𝒯.T.Adj x y → ∃ e, p e ∈ c.C.surface ∧
      (closure (R x) ∩ connectedComponentIn (p ⁻¹' c.C.surface) e).Nonempty ∧
      ∀ g : G, g • x = x → g • y = y →
        st.deck g • connectedComponentIn (p ⁻¹' c.C.surface) e =
          connectedComponentIn (p ⁻¹' c.C.surface) e)
    (e : V × V) (he : 𝒯.T.Adj e.1 e.2) :
    (𝒯.edgeGroup hD e).relIndex (𝒯.vertexGroup hD e.1) = 0 := by
  obtain ⟨v, hv, hRv⟩ := hR e.1
  obtain ⟨s, hs, hmeet, hfix⟩ := hwall e.1 e.2 he
  rw [hRv] at hmeet
  rcases c.noProduct W p hp s v hs hv hmeet with h | ⟨w, hwv, hw⟩
  · refine 𝒯.relIndex_edgeGroup_eq_zero_of_stabilizer hD ?_
    set E := stabilizer (Canon.deckTransformations p)
      (connectedComponentIn (p ⁻¹' c.C.surface) s)
    set P := stabilizer (Canon.deckTransformations p) (connectedComponentIn (p ⁻¹' c.C.surfaceᶜ) v)
    have hx : stabilizer G e.1 = P.comap st.deck.toMonoidHom := by
      ext g
      rw [mem_stabilizer_iff, ← hinj.eq_iff, hsmul, hRv]
      rfl
    have hy : stabilizer G e.2 ⊓ stabilizer G e.1 ≤ E.comap st.deck.toMonoidHom :=
      fun g hg => hfix g hg.2 hg.1
    have h' : (E.comap st.deck.toMonoidHom).relIndex (stabilizer G e.1) = 0 := by
      rwa [Subgroup.relIndex_comap, hx, Subgroup.map_comap_eq_self_of_surjective st.deck.surjective]
    rw [← Subgroup.inf_relIndex_right]
    exact Subgroup.relIndex_eq_zero_of_le_left hy h'
  · obtain ⟨a, b, hab, hadj, ha, hb⟩ := c.exists_not_adj_of_mem_closure hX hp st hw hwv
    have hmem : ∀ u, st.place u ⊆ R e.1 → u ∈ 𝒯.parentFaces e.1 := fun u hu => by
      obtain ⟨z, hz⟩ := st.place_nonempty u
      exact (hfaces _ _).2 ⟨z, hz, subset_closure (hu hz)⟩
    rw [← hRv] at ha hb
    refine 𝒯.relIndex_edgeGroup_eq_zero_of_not_adj hD (hmem a ha) (hmem b hb) (fun hu => ?_) hab hadj
    obtain ⟨z, hza, hzy⟩ := (hfaces _ _).1 hu
    obtain ⟨v', -, hRv'⟩ := hR e.2
    have hO : IsOpen (p ⁻¹' c.C.surfaceᶜ) :=
      c.C.isCompact.isClosed.isOpen_compl.preimage hp.isCoveringMap.continuous
    obtain ⟨y, hy₁, hy₂⟩ := mem_closure_iff.1 hzy (R e.1) (hRv ▸ hO.connectedComponentIn) (ha hza)
    rw [hRv] at hy₁
    rw [hRv'] at hy₂
    exact he.ne (hinj (hRv.trans ((connectedComponentIn_eq hy₁).trans
      ((connectedComponentIn_eq hy₂).symm.trans hRv'.symm))))

end Manifold3.Pattern

end
