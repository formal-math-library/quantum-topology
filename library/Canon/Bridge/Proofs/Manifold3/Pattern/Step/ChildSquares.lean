/-
Ideal vertices of parent faces in a child.
-/
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildCusp
import Canon.Bridge.Proofs.Manifold3.Pattern.ChildRegion

/-!
# Ideal vertices of kept faces

A link at a face off the traces stays off them up to the other place, so every neighbour of a face
in a part off the traces is at the vertex in whose region the part lies.  Hence an ideal vertex of
such a part is one of the child there, still sharing no side with another; and a square of kept
faces lies in one part off the traces of the child, or has two opposite faces on the sides of one
of its lifted cusp components, as it does in the parent.

## Main results

* `Manifold3.Pattern.Stage.mem_vertexSet_of_adj`: the neighbours of a face off the traces.
* `Manifold3.Pattern.Cut.child_square_cases`: squares of kept faces.
* `Manifold3.Pattern.Cut.child_spare`: ideal vertices off the traces of a child, given those of
  the parts lying on the surface.

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Topology TopManifold

namespace Manifold3.Pattern

/-- An induced square of a full subgraph is one of the graph, and conversely. -/
theorem isSquare_map_iff {F F' : Type} {D : SimpleGraph F} {D' : SimpleGraph F'} (f : D ↪g D')
    {a b c d : F} : IsSquare D' (f a) (f b) (f c) (f d) ↔ IsSquare D a b c d := by
  simp only [IsSquare, SimpleGraph.Embedding.map_adj_iff, ne_eq, f.injective.eq_iff]

/-- An isolated square of a full subgraph is isolated in the graph. -/
theorem IsIsolated.map {F F' : Type} {D : SimpleGraph F} {D' : SimpleGraph F'} (f : D ↪g D')
    {a b c d : F} (h : IsIsolated D a b c d) : IsIsolated D' (f a) (f b) (f c) (f d) := by
  have side : ∀ {x y}, (∃ w, D.Adj x w ∧ D.Adj y w) → ∃ w, D'.Adj (f x) w ∧ D'.Adj (f y) w :=
    fun ⟨w, hx, hy⟩ => ⟨f w, f.map_adj_iff.2 hx, f.map_adj_iff.2 hy⟩
  exact ⟨(isSquare_map_iff f).2 h.1, side h.2.1, side h.2.2.1, side h.2.2.2.1, side h.2.2.2.2⟩

variable {X W : Type} [TopologicalSpace X] [TopologicalSpace W] {p : W → X} {G : Type} [Group G]
  {F : Type} [MulAction G F] {D : SimpleGraph F} {m : Marking X} {X' : Type} [TopologicalSpace X']
  {m' : Marking X'} [T2Space X] (c : Cut m m') (hp : Canon.IsUniversalCover p) (w₀ : W)
  [LocallyPathConnectedSpace W] (hb : IsClosed (boundary 3 X)) (st : Stage m p G D)
  {v : Canon.Piece (p w₀) c.C.surfaceᶜ}

include hb in
/-- **The neighbours of a face off the traces** are at the vertex of its part. -/
theorem Stage.mem_vertexSet_of_adj {w : W} (hw : w ∈ p ⁻¹' (m.patterned \ m.traces))
    (hwv : w ∈ c.C.region hp w₀ v) {u u' : F} (h : D.Adj u u')
    (hu : st.place u ⊆ connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w) :
    v ∈ c.C.vertexSet hp w₀ (st.place u') := by
  set P := connectedComponentIn (p ⁻¹' (m.patterned \ m.traces)) w
  obtain ⟨z, hz, hzu⟩ := st.link_meets u u' h
  have hoff : ∀ {y}, y ∈ st.place u → p y ∉ m.traces := fun hy =>
    (connectedComponentIn_subset (p ⁻¹' (m.patterned \ m.traces)) w (hu hy)).2
  have htr : st.link u u' ∩ p ⁻¹' m.traces ⊆ st.place u ∪ st.place u' :=
    (st.link_trace u u' h).resolve_left fun htr => hoff hzu (htr hz)
  have hsub : st.link u u' \ st.place u' ⊆ P := by
    show _ ⊆ connectedComponentIn _ w
    rw [connectedComponentIn_eq (hu hzu)]
    refine (st.isPreconnected_link_diff_right h).subset_connectedComponentIn
      ⟨hz, (st.disjoint_place u u' h.ne).notMem_of_mem_left hzu⟩ fun y hy => ?_
    exact ⟨st.link_subset u u' h hy.1, fun hyt =>
      (htr ⟨hy.1, hyt⟩).elim (fun hyu => hoff hyu hyt) hy.2⟩
  have hreg : st.link u u' ⊆ c.C.region hp w₀ v :=
    (st.link_subset_closure_diff h).trans (closure_minimal
      (((sdiff_subset_sdiff_right subset_union_right).trans hsub).trans
        (c.connectedComponentIn_subset_region hp w₀ hb hw hwv))
      (c.C.isClosed_region hp w₀ v))
  obtain ⟨y, hy, hyu⟩ := st.link_meets u' u h.symm
  exact ⟨y, hyu, hreg (st.link_comm u' u ▸ hy)⟩

variable [CompactSpace X'] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
  (hX : IsTopologicalManifold 3 X) {K : Set X'}
  {π : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}) → ↥K} (hπq : ∀ y, (π y : X') = y.1.1.1)
  {F' : Type} {D' : SimpleGraph F'}
  {place' : F' → Set ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})}
  (f : D.induce {u | v ∈ c.C.vertexSet hp w₀ (st.place u)} ↪g D')
  (hf : ∀ u, place' (f u) = {y | y.1.1.2 ∈ st.place u.1})

include hb hX hπq hf in
/-- **A square of kept faces** is in one part off the traces of the child or has two opposite
faces on the sides of one of its lifted cusp components. -/
theorem Cut.child_square_cases (hK : IsOpen K)
    (a b c' d : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)})
    (hsq : IsSquare D' (f a) (f b) (f c') (f d)) :
    (∃ y, ∀ u, u = f a ∨ u = f b ∨ u = f c' ∨ u = f d →
      place' u ⊆
        connectedComponentIn (π ⁻¹' ((m'.restrict K).patterned \ (m'.restrict K).traces)) y) ∨
    ∃ y, (place' (f a) ∪ place' (f c') ⊆ π ⁻¹' (m'.restrict K).sides ∩
          connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y ∧
        Disjoint (place' (f b) ∪ place' (f d)) (π ⁻¹' (m'.restrict K).traces)) ∨
      (place' (f b) ∪ place' (f d) ⊆ π ⁻¹' (m'.restrict K).sides ∩
          connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y ∧
        Disjoint (place' (f a) ∪ place' (f c')) (π ⁻¹' (m'.restrict K).traces)) := by
  have hD : IsSquare D a b c' d :=
    (isSquare_map_iff (SimpleGraph.Embedding.induce _)).2 ((isSquare_map_iff f).1 hsq)
  have hloc := IsSplitting.exists_nhds_loops_null hX
  have key : ∀ u : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)},
      ∃ y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v}), y.1.1.2 ∈ st.place u.1 := by
    rintro ⟨u, z, hz, hzv⟩
    refine ⟨(c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v).symm ⟨z, hzv⟩, ?_⟩
    have e := congrArg Subtype.val
      ((c.splitting.regionHomeomorph hp w₀ c.isManifold hloc v).apply_symm_apply ⟨z, hzv⟩)
    exact Set.mem_of_eq_of_mem e hz
  rcases st.square_cases a b c' d hD with ⟨w, hw⟩ | ⟨w, hw⟩
  · obtain ⟨y, hy⟩ := key a
    have hwy := hw a (.inl rfl) hy
    refine .inl ⟨y, fun u hu => ?_⟩
    obtain ⟨u, rfl, hu'⟩ : ∃ u', f u' = u ∧
        (u'.1 = a.1 ∨ u'.1 = b.1 ∨ u'.1 = c'.1 ∨ u'.1 = d.1) := by
      rcases hu with rfl | rfl | rfl | rfl
      exacts [⟨a, rfl, .inl rfl⟩, ⟨b, rfl, .inr (.inl rfl)⟩, ⟨c', rfl, .inr (.inr (.inl rfl))⟩,
        ⟨d, rfl, .inr (.inr (.inr rfl))⟩]
    rw [hf]
    refine Subset.trans ?_ (c.subset_connectedComponentIn_child hp w₀ hπq hX hK hb
      (connectedComponentIn_subset (p ⁻¹' (m.patterned \ m.traces)) w hwy))
    intro z hz
    show z.1.1.2 ∈ connectedComponentIn _ y.1.1.2
    rw [← connectedComponentIn_eq hwy]
    exact hw u.1 hu' hz
  · have side : ∀ {a c₁ : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}},
        st.place a.1 ∪ st.place c₁.1 ⊆ p ⁻¹' m.sides ∩ connectedComponentIn (p ⁻¹' m.cusp) w →
        ∃ y, place' (f a) ∪ place' (f c₁) ⊆ π ⁻¹' (m'.restrict K).sides ∩
          connectedComponentIn (π ⁻¹' (m'.restrict K).cusp) y := by
      intro a c₁ h
      obtain ⟨y, hy⟩ := key a
      have hyw := (h (.inl hy)).2
      refine ⟨y, ?_⟩
      rw [hf, hf, c.preimage_restrict_sides hp w₀ hπq,
        c.connectedComponentIn_child_cusp hp w₀ hX hπq
          (connectedComponentIn_subset (p ⁻¹' m.cusp) w hyw),
        ← connectedComponentIn_eq hyw]
      exact fun z hz => ⟨.inl (h hz).1, (h hz).2⟩
    have off : ∀ {b d : {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}},
        Disjoint (st.place b.1 ∪ st.place d.1) (p ⁻¹' m.traces) →
        Disjoint (place' (f b) ∪ place' (f d)) (π ⁻¹' (m'.restrict K).traces) := by
      intro b d h
      rw [hf, hf]
      refine disjoint_left.2 fun z hz hzt => h.notMem_of_mem_left hz ?_
      have hzt' : (π z : X') ∈ m'.traces := hzt
      rw [hπq] at hzt'
      show p z.1.1.2 ∈ m.traces
      rw [← z.1.2]
      exact c.mem_traces_of_patterned hb
        (z.1.2.symm ▸ hz.elim (st.place_subset _ ·) (st.place_subset _ ·)) hzt'
    rcases hw with ⟨h, ho⟩ | ⟨h, ho⟩
    · obtain ⟨y, hy⟩ := side h
      exact .inr ⟨y, .inl ⟨hy, off ho⟩⟩
    · obtain ⟨y, hy⟩ := side h
      exact .inr ⟨y, .inr ⟨hy, off ho⟩⟩

include hb hX hπq hf in
/-- **Ideal vertices off the traces of a child**: a part that reaches over an old part off the
traces has an isolated square of kept faces, so only the parts lying on the surface need one. -/
theorem Cut.child_spare (hK : IsOpen K)
    (hnew : ∀ y ∈ π ⁻¹' ((m'.restrict K).patterned \ (m'.restrict K).traces),
      (∀ z ∈ connectedComponentIn (π ⁻¹' ((m'.restrict K).patterned \ (m'.restrict K).traces)) y,
        p z.1.1.2 ∈ c.C.surface) →
      ∃ a b c' d, IsIsolated D' a b c' d ∧ ∀ u, u = a ∨ u = b ∨ u = c' ∨ u = d → place' u ⊆
        connectedComponentIn (π ⁻¹' ((m'.restrict K).patterned \ (m'.restrict K).traces)) y)
    {y : ↥(c.splitting.vertex hp w₀ c.isManifold ⁻¹' {v})}
    (hy : y ∈ π ⁻¹' ((m'.restrict K).patterned \ (m'.restrict K).traces)) :
    ∃ a b c' d, IsIsolated D' a b c' d ∧ ∀ u, u = a ∨ u = b ∨ u = c' ∨ u = d → place' u ⊆
      connectedComponentIn (π ⁻¹' ((m'.restrict K).patterned \ (m'.restrict K).traces)) y := by
  by_cases hS : ∀ z ∈ connectedComponentIn
      (π ⁻¹' ((m'.restrict K).patterned \ (m'.restrict K).traces)) y, p z.1.1.2 ∈ c.C.surface
  · exact hnew y hy hS
  push Not at hS
  obtain ⟨z, hz, hzS⟩ := hS
  obtain ⟨hz₁, hz₂⟩ := connectedComponentIn_subset _ _ hz
  have hzw : p z.1.1.2 ∈ m.patterned \ m.traces := by
    have h₁ : z ∈ π ⁻¹' (m'.restrict K).patterned := hz₁
    rw [c.preimage_restrict_patterned hX hp w₀ hπq hK] at h₁
    refine ⟨h₁.resolve_right hzS, fun h => hz₂ ?_⟩
    show (π z : X') ∈ m'.traces
    rw [hπq, c.mem_traces_iff (by rwa [z.1.2]), z.1.2]
    exact h
  have hzv := c.mem_region hp w₀ hX z
  obtain ⟨a, b, c', d, hiso, hpl⟩ := st.spare _ hzw
  have hmem : ∀ u, u = a ∨ u = b ∨ u = c' ∨ u = d → v ∈ c.C.vertexSet hp w₀ (st.place u) :=
    fun u hu => (st.place_nonempty u).elim fun x hx =>
      ⟨x, hx, c.connectedComponentIn_subset_region hp w₀ hb hzw hzv (hpl u hu hx)⟩
  let S := {u | v ∈ c.C.vertexSet hp w₀ (st.place u)}
  let a₁ : S := ⟨a, hmem a (.inl rfl)⟩
  let b₁ : S := ⟨b, hmem b (.inr (.inl rfl))⟩
  let c₁ : S := ⟨c', hmem c' (.inr (.inr (.inl rfl)))⟩
  let d₁ : S := ⟨d, hmem d (.inr (.inr (.inr rfl)))⟩
  have hiso' : IsIsolated (D.induce S) a₁ b₁ c₁ d₁ := by
    have tri : ∀ {x y : S}, (x.1 = a ∨ x.1 = b ∨ x.1 = c' ∨ x.1 = d) →
        (∃ w, D.Adj x.1 w ∧ D.Adj y.1 w) → ∃ w, (D.induce S).Adj x w ∧ (D.induce S).Adj y w :=
      fun {x y} hx ⟨w, hxw, hyw⟩ =>
        ⟨⟨w, st.mem_vertexSet_of_adj c hp w₀ hb hzw hzv hxw (hpl _ hx)⟩, hxw, hyw⟩
    exact ⟨(isSquare_map_iff (SimpleGraph.Embedding.induce _)).1 hiso.1, tri (.inl rfl) hiso.2.1,
      tri (.inr (.inl rfl)) hiso.2.2.1, tri (.inr (.inr (.inl rfl))) hiso.2.2.2.1,
      tri (.inr (.inr (.inr rfl))) hiso.2.2.2.2⟩
  refine ⟨f a₁, f b₁, f c₁, f d₁, hiso'.map f, fun u hu => ?_⟩
  rw [connectedComponentIn_eq hz]
  refine Subset.trans ?_ (c.subset_connectedComponentIn_child hp w₀ hπq hX hK hb hzw)
  rcases hu with rfl | rfl | rfl | rfl <;> rw [hf] <;> intro x hx
  exacts [hpl a (.inl rfl) hx, hpl b (.inr (.inl rfl)) hx, hpl c' (.inr (.inr (.inl rfl))) hx,
    hpl d (.inr (.inr (.inr rfl))) hx]

end Manifold3.Pattern

end
