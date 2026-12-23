/-
The vertices and traces of a child are covered.
-/
import Canon.Bridge.Proofs.Manifold3.Lifted.StageSkeleton
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildRegion

/-!
# Cover of the vertices and traces of a child

A link that leaves the surface lies in the closed region of one vertex, with both its places
there.  So a vertex or trace of a child in its patterned part lies in a kept place or link, on a
new side, or inside the surface, where the new faces are.

## Main results

* `Manifold3.Pattern.Cut.link_subset_region`: a link off the surface is in one region.
* `Manifold3.Pattern.Cut.child_vertices_cases`: vertices of a child.
* `Manifold3.Pattern.Cut.child_traces_cases`: traces of a child.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold
open scoped unitInterval

namespace Manifold3.Pattern.Cut

variable {X X' : Type} [TopologicalSpace X] [TopologicalSpace X'] {m : Marking X}
  {m' : Marking X'} [T2Space X] (c : Cut m m') {W : Type} [TopologicalSpace W] {p : W → X}
  (hp : Canon.IsUniversalCover p) (w₀ : W) [LocallyPathConnectedSpace W]
  {G F : Type} [Group G] [MulAction G F] {D : SimpleGraph F} (st : Stage m p G D)

include hp in
/-- **A link off the surface is in one region**, with both its places there. -/
theorem link_subset_region (hb : IsClosed (boundary 3 X)) {u u' : F} (h : D.Adj u u') {z : W}
    (hz : z ∈ st.link u u' \ (st.place u ∪ st.place u')) (hzS : p z ∉ c.C.surface)
    {v : Canon.Piece (p w₀) c.C.surfaceᶜ} (hv : z ∈ c.C.region hp w₀ v) :
    st.link u u' ⊆ c.C.region hp w₀ v ∧ v ∈ c.C.vertexSet hp w₀ (st.place u) ∧
      v ∈ c.C.vertexSet hp w₀ (st.place u') := by
  have hd := (st.link_side c hp hb h).resolve_left fun hs => hzS (hs hz)
  obtain ⟨r, hr⟩ := c.C.exists_subset_pieceSet_compl hp w₀ (st.isPreconnected_link_diff u u' h)
    hd hz
  rcases hv with hv | ⟨hS, -⟩
  swap
  · exact absurd hS hzS
  obtain ⟨h₁, hrz⟩ := hr hz
  obtain ⟨h₂, hvz⟩ := hv
  obtain rfl := hrz.symm.trans hvz
  obtain ⟨f, hf, -, hrange, h0, h1⟩ := st.link_arc u u' h
  have hsub : st.link u u' ⊆ c.C.region hp w₀ r := by
    rw [← hrange, ← image_univ, ← show closure (({0, 1} : Set I)ᶜ) = univ from ?_]
    · refine (image_closure_subset_closure_image hf).trans (closure_minimal ?_
        (c.C.isClosed_region hp w₀ r))
      rintro _ ⟨t, ht, rfl⟩
      refine .inl (hr ⟨hrange ▸ mem_range_self t, fun hn => ht ?_⟩)
      exact hn.imp (fun hn => (Set.ext_iff.1 h0 t).1 hn) fun hn => (Set.ext_iff.1 h1 t).1 hn
    · exact (dense_compl_singleton (0 : I)).inter_of_isOpen_left (dense_compl_singleton 1)
        isOpen_compl_singleton |>.mono (by rintro x ⟨h₀, h₁⟩ (rfl | rfl) <;> simp at h₀ h₁)
        |>.closure_eq
  refine ⟨hsub, ⟨f 0, (Set.ext_iff.1 h0 0).2 rfl, hsub ?_⟩, f 1, (Set.ext_iff.1 h1 1).2 rfl,
    hsub ?_⟩
  · exact hrange ▸ mem_range_self 0
  · exact hrange ▸ mem_range_self 1

variable [CompactSpace X] [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ} {K : Set X'}
  {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥K} (hπq : ∀ y, (π y : X') = y.1.1.1)
  (hX : IsTopologicalManifold 3 X) (hK : IsOpen K)

include st hπq hX hK in
omit [CompactSpace X] in
/-- **The vertices of a child** in its patterned part are in kept places, on new sides, or inside
the surface. -/
theorem child_vertices_cases {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})}
    (hy : y ∈ π ⁻¹' ((m'.restrict K).vertices ∩ (m'.restrict K).patterned)) :
    (∃ u, y.1.1.2 ∈ st.place u ∧ v ∈ c.C.vertexSet hp w₀ (st.place u)) ∨
      p y.1.1.2 ∈ c.newSides ∨ p y.1.1.2 ∈ c.C.surface \ boundary 3 X := by
  have hpl : ∀ u, y.1.1.2 ∈ st.place u →
      ∃ u, y.1.1.2 ∈ st.place u ∧ v ∈ c.C.vertexSet hp w₀ (st.place u) :=
    fun u hu => ⟨u, hu, _, hu, c.mem_region hp w₀ hX y⟩
  rw [preimage_inter, c.preimage_restrict_patterned hX hp w₀ hπq hK] at hy
  obtain ⟨hyV, hyP⟩ := hy
  have hyV' : (π y : X') ∈ m'.vertices := hyV
  rw [hπq] at hyV'
  have hqy : c.q y.1.1.1 = p y.1.1.2 := y.1.2
  have hold : p y.1.1.2 ∈ m.vertices ∩ m.patterned →
      ∃ u, y.1.1.2 ∈ st.place u ∧ v ∈ c.C.vertexSet hp w₀ (st.place u) := fun h => by
    obtain ⟨u, hu⟩ := mem_iUnion.1 (st.vertices_cover h)
    exact hpl u hu
  by_cases hS : p y.1.1.2 ∈ c.C.surface
  · by_cases hb : p y.1.1.2 ∈ boundary 3 X
    · rcases c.vertices_old_rim ⟨hyV', show c.q y.1.1.1 ∈ c.C.surface ∩ boundary 3 X from hqy.symm ▸ ⟨hS, hb⟩⟩ with h | h
      · exact .inl (hold (hqy ▸ h))
      · have h' : c.q y.1.1.1 ∈ m.sides ∪ c.newSides := c.sides_eq.le h
        rw [hqy] at h'
        refine h'.elim (fun h'' => ?_) fun h'' => .inr (.inl h'')
        obtain ⟨u, hu⟩ := st.exists_side _ h''
        exact .inl (hpl u (hu ▸ mem_connectedComponentIn h''))
    · exact .inr (.inr ⟨hS, hb⟩)
  · have hV := c.vertices_subset hyV'
    rw [mem_preimage, hqy] at hV
    exact .inl (hold ⟨hV.resolve_right hS, hyP.resolve_right hS⟩)

include st hπq hX hK in
omit [CompactSpace X] in
/-- **The traces of a child** in its patterned part are in kept places or links, on new sides, or
inside the surface. -/
theorem child_traces_cases {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})}
    (hy : y ∈ π ⁻¹' ((m'.restrict K).traces ∩ (m'.restrict K).patterned)) :
    (∃ u, y.1.1.2 ∈ st.place u ∧ v ∈ c.C.vertexSet hp w₀ (st.place u)) ∨
      (∃ u u', D.Adj u u' ∧ st.link u u' ⊆ p ⁻¹' m.traces ∧ y.1.1.2 ∈ st.link u u' ∧
        st.link u u' ⊆ c.C.region hp w₀ v ∧ v ∈ c.C.vertexSet hp w₀ (st.place u) ∧
          v ∈ c.C.vertexSet hp w₀ (st.place u')) ∨
      p y.1.1.2 ∈ c.newSides ∨ p y.1.1.2 ∈ c.C.surface \ boundary 3 X := by
  have hqy : c.q y.1.1.1 = p y.1.1.2 := y.1.2
  have hyT : (π y : X') ∈ m'.traces := hy.1
  rw [hπq] at hyT
  by_cases hS : p y.1.1.2 ∈ c.C.surface
  · by_cases hb : p y.1.1.2 ∈ boundary 3 X
    · have hyV : (π y : X') ∈ m'.vertices := by
        rw [hπq]
        exact c.vertices_rim ⟨hyT, show c.q y.1.1.1 ∈ c.C.surface ∩ boundary 3 X from hqy.symm ▸ ⟨hS, hb⟩⟩
      exact (c.child_vertices_cases hp w₀ st hπq hX hK ⟨hyV, hy.2⟩).imp_right .inr
    · exact .inr (.inr (.inr ⟨hS, hb⟩))
  · have hP := hy.2
    rw [← mem_preimage, c.preimage_restrict_patterned hX hp w₀ hπq hK] at hP
    have hT := (c.mem_traces_iff (x := y.1.1.1) (by rwa [hqy])).1 hyT
    rw [hqy] at hT
    rcases st.trace_cover _ ⟨hT, hP.resolve_right hS⟩ with ⟨u, hu⟩ | ⟨u, u', h, htr, hu⟩
    · exact .inl ⟨u, hu, _, hu, c.mem_region hp w₀ hX y⟩
    by_cases hu₁ : y.1.1.2 ∈ st.place u
    · exact .inl ⟨u, hu₁, _, hu₁, c.mem_region hp w₀ hX y⟩
    by_cases hu₂ : y.1.1.2 ∈ st.place u'
    · exact .inl ⟨u', hu₂, _, hu₂, c.mem_region hp w₀ hX y⟩
    exact .inr (.inl ⟨u, u', h, htr, hu, c.link_subset_region hp w₀ st
      (isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x) h
      ⟨hu, fun hn => hn.elim hu₁ hu₂⟩ hS (c.mem_region hp w₀ hX y)⟩)

end Manifold3.Pattern.Cut

end
