/-
Complexes that fall into two closed pieces.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.SubdivisionExtension
import Canon.Topology.PiecewiseLinear.Collapse
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Singular
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.EulerChar

/-!
# Complexes in two pieces

When two disjoint closed sets cover the polyhedron of a complex, each face lies in one of them,
so the complex is the union of two subcomplexes with the same links, boundaries and orientations,
and a collapse of it is one of each piece.

## Main definitions

* `Canon.ShadowRow.IsSplit`: two disjoint closed sets covering a set.
* `Canon.ShadowRow.restrictOrientation`: the orientation of a subcomplex.

## Main results

* `Canon.ShadowRow.exists_isSplit`: a disconnected polyhedron is split.
* `Canon.ShadowRow.IsSplit.isManifold`, `Canon.ShadowRow.IsSplit.faces_boundary`: the pieces.
* `Canon.ShadowRow.IsSplit.eulerChar_add`: the Euler characteristic is additive.
* `Canon.ShadowRow.IsSplit.polyhedronCollapses`: collapses of the pieces.
-/

open Set Geometry Geometry.SimplicialComplex Canon.GluingSpines

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed sets `A` and `B` are disjoint and cover `P`. -/
structure IsSplit (P A B : Set E) : Prop where
  /-- The first piece is closed. -/
  isClosed_left : IsClosed A
  /-- The second piece is closed. -/
  isClosed_right : IsClosed B
  /-- The pieces are disjoint. -/
  disjoint : Disjoint A B
  /-- The pieces cover. -/
  subset_union : P ⊆ A ∪ B

variable {P Q A B : Set E}

omit [NormedSpace ℝ E] in
/-- The pieces may be exchanged. -/
theorem IsSplit.symm (h : IsSplit P A B) : IsSplit P B A :=
  ⟨h.isClosed_right, h.isClosed_left, h.disjoint.symm, union_comm A B ▸ h.subset_union⟩

omit [NormedSpace ℝ E] in
/-- A smaller set is split by the same sets. -/
theorem IsSplit.mono (h : IsSplit P A B) (hQ : Q ⊆ P) : IsSplit Q A B :=
  ⟨h.isClosed_left, h.isClosed_right, h.disjoint, hQ.trans h.subset_union⟩

omit [NormedSpace ℝ E] in
/-- A connected part of the set that meets a piece is in it. -/
theorem IsSplit.subset_left (h : IsSplit P A B) (hQ : IsPreconnected Q) (hQP : Q ⊆ P)
    {x : E} (hxQ : x ∈ Q) (hxA : x ∈ A) : Q ⊆ A :=
  (isPreconnected_iff_subset_of_disjoint_closed.1 hQ A B h.isClosed_left h.isClosed_right
    (hQP.trans h.subset_union) (by simp [h.disjoint.inter_eq])).resolve_right fun hB =>
      h.disjoint.notMem_of_mem_left hxA (hB hxQ)

/-- The polyhedron of a finite complex that is not connected is split, both pieces meeting it. -/
theorem exists_isSplit {K : SimplicialComplex ℝ E} (hK : K.faces.Finite) (hne : K.space.Nonempty)
    (h : ¬IsConnected K.space) :
    ∃ A B, IsSplit K.space A B ∧ (K.space ∩ A).Nonempty ∧ (K.space ∩ B).Nonempty := by
  have hc : IsClosed K.space := (hK.isCompact_biUnion fun s _ =>
    s.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have h' : ¬IsPreconnected K.space := fun hp => h ⟨hne, hp⟩
  rw [isPreconnected_closed_iff] at h'
  push Not at h'
  obtain ⟨t, t', ht, ht', hcov, ⟨x, hx⟩, ⟨y, hy⟩, hdisj⟩ := h'
  refine ⟨K.space ∩ t, K.space ∩ t', ⟨hc.inter ht, hc.inter ht', ?_, ?_⟩, ⟨x, hx.1, hx⟩,
    ⟨y, hy.1, hy⟩⟩
  · exact Set.disjoint_left.2 fun z hz hz' =>
      Set.eq_empty_iff_forall_notMem.1 hdisj z ⟨hz.1, hz.2, hz'.2⟩
  · exact fun z hz => (hcov hz).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩

variable {K : SimplicialComplex ℝ E} {s : Finset E}

/-- A face with a point in a piece is in it. -/
theorem IsSplit.convexHull_subset_left (h : IsSplit K.space A B) (hs : s ∈ K.faces) {v : E}
    (hv : v ∈ convexHull ℝ (s : Set E)) (hvA : v ∈ A) : convexHull ℝ (s : Set E) ⊆ A :=
  h.subset_left (convex_convexHull ℝ _).isPreconnected (K.convexHull_subset_space hs) hv hvA

/-- A face is in one of the pieces. -/
theorem IsSplit.mem_or_mem (h : IsSplit K.space A B) (hs : s ∈ K.faces) :
    s ∈ (restrict K A).faces ∨ s ∈ (restrict K B).faces := by
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  have hv' : v ∈ convexHull ℝ (s : Set E) := subset_convexHull ℝ _ hv
  exact (h.subset_union (K.convexHull_subset_space hs hv')).imp
    (fun hA => ⟨hs, (subset_convexHull ℝ _).trans (h.convexHull_subset_left hs hv' hA)⟩)
    fun hB => ⟨hs, (subset_convexHull ℝ _).trans (h.symm.convexHull_subset_left hs hv' hB)⟩

/-- No face is in both pieces. -/
theorem IsSplit.disjoint_faces (h : IsSplit P A B) :
    Disjoint (restrict K A).faces (restrict K B).faces :=
  Set.disjoint_left.2 fun s hA hB => by
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hA.1
    exact h.disjoint.notMem_of_mem_left (hA.2 hv) (hB.2 hv)

/-- The subcomplex in a piece covers it. -/
theorem IsSplit.space_restrict (h : IsSplit K.space A B) :
    (restrict K A).space = K.space ∩ A := by
  ext x
  simp only [mem_inter_iff, SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs.1
    exact ⟨⟨s, hs.1, hx⟩,
      h.convexHull_subset_left hs.1 (subset_convexHull ℝ _ hv) (hs.2 hv) hx⟩
  · rintro ⟨⟨s, hs, hx⟩, hxA⟩
    exact ⟨s, ⟨hs, (subset_convexHull ℝ _).trans (h.convexHull_subset_left hs hx hxA)⟩, hx⟩

/-- A face of the complex meeting the vertices of a piece is a face of the piece. -/
theorem IsSplit.mem_left (h : IsSplit K.space A B) (hs : s ∈ K.faces) {v : E} (hv : v ∈ s)
    (hvA : v ∈ A) : s ∈ (restrict K A).faces :=
  ⟨hs, (subset_convexHull ℝ _).trans
    (h.convexHull_subset_left hs (subset_convexHull ℝ _ hv) hvA)⟩

/-- Fewer faces are in a piece when the other meets the complex. -/
theorem IsSplit.ncard_lt (h : IsSplit K.space A B) (hK : K.faces.Finite)
    (hB : (K.space ∩ B).Nonempty) : (restrict K A).faces.ncard < K.faces.ncard := by
  obtain ⟨y, hy, hyB⟩ := hB
  obtain ⟨s, hs, hys⟩ := SimplicialComplex.mem_space_iff.1 hy
  refine ncard_lt_ncard ⟨fun t ht => ht.1, fun hsub => ?_⟩ hK
  obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hs
  exact h.disjoint.notMem_of_mem_left
    (h.convexHull_subset_left hs (subset_convexHull ℝ _ hv) ((hsub hs).2 hv) hys) hyB

/-- The Euler characteristic is additive over the pieces. -/
theorem IsSplit.eulerChar_add (h : IsSplit K.space A B) (hK : K.faces.Finite) :
    K.eulerChar = (restrict K A).eulerChar + (restrict K B).eulerChar := by
  classical
  have hA : (restrict K A).faces.Finite := hK.subset fun _ hs => hs.1
  have hB : (restrict K B).faces.Finite := hK.subset fun _ hs => hs.1
  rw [eulerChar_eq_sum K hK, eulerChar_eq_sum _ hA, eulerChar_eq_sum _ hB,
    ← Finset.sum_union (Finite.disjoint_toFinset.2 h.disjoint_faces)]
  refine Finset.sum_congr (Finset.ext fun s => ?_) fun _ _ => rfl
  simp only [Finite.mem_toFinset, Finset.mem_union]
  exact ⟨h.mem_or_mem, fun hs => hs.elim (·.1) (·.1)⟩

section Manifold

variable [DecidableEq E] {n : ℕ}

/-- The orientation of a subcomplex that an orientation gives. -/
def restrictOrientation (oK : K.Orientation n) (A : Set E) : (restrict K A).Orientation n where
  toFun v := open Classical in if (restrict K A).IsOrderedFace v then oK.toFun v else 0
  toFun_eq_zero v hv := if_neg hv
  toFun_eq_one_or v hv := by rw [if_pos hv]; exact oK.toFun_eq_one_or v ⟨hv.1, hv.2.1⟩
  toFun_comp_perm v π := by
    have hface : (restrict K A).IsOrderedFace (v ∘ π) ↔ (restrict K A).IsOrderedFace v :=
      and_congr ⟨fun h => (π.injective_comp v).1 h, fun h => h.comp π.injective⟩ (by
        rw [← Finset.image_image, Finset.image_univ_equiv])
    by_cases hv : (restrict K A).IsOrderedFace v
    · rw [if_pos hv, if_pos (hface.2 hv), oK.toFun_comp_perm]
    · rw [if_neg hv, if_neg (hface.not.2 hv), mul_zero]
  opposite a b g hab hg ha hb := by
    rw [if_pos ha, if_pos hb]
    exact oK.opposite a b g hab hg.1 ⟨ha.1, ha.2.1⟩ ⟨hb.1, hb.2.1⟩

/-- The orientation of a subcomplex on its simplices. -/
theorem restrictOrientation_apply (oK : K.Orientation n) {v : Fin (n + 1) → E}
    (hv : (restrict K A).IsOrderedFace v) : (restrictOrientation oK A).toFun v = oK.toFun v :=
  if_pos hv

/-- The piece of a manifold is a manifold. -/
theorem IsSplit.isManifold (h : IsSplit K.space A B)
    (hK : K.IsCombinatorialManifoldWithBoundary n) :
    (restrict K A).IsCombinatorialManifoldWithBoundary n := by
  refine ⟨hK.1.subset fun _ hs => hs.1, fun v hv => ?_⟩
  have hvA : v ∈ A := hv.2 (by simp)
  have hlink : (restrict K A).link {v} = K.link {v} := by
    refine SimplicialComplex.ext (Set.ext fun t => ⟨fun ht => ⟨ht.1.1, ht.2.1, ht.2.2.1⟩,
      fun ht => ?_⟩)
    have hu := h.mem_left ht.2.2 (Finset.mem_union_left t (Finset.mem_singleton_self v)) hvA
    exact ⟨⟨ht.1, (Finset.coe_subset.2 Finset.subset_union_right).trans hu.2⟩, ht.2.1, hu⟩
  rw [hlink]
  exact hK.2 v hv.1

omit [DecidableEq E] in
/-- The boundary of a piece is the piece of the boundary. -/
theorem IsSplit.faces_boundary (h : IsSplit K.space A B) :
    ((restrict K A).boundary n).faces = (restrict (K.boundary n) A).faces := by
  ext t
  constructor
  · rintro ⟨⟨ht, htA⟩, u, hu, htu, huc, w, hw, huniq⟩
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces hu.1
    exact ⟨⟨ht, u, hu.1, htu, huc, w, ⟨hw.1.1, hw.2⟩, fun z hz => huniq z
      ⟨h.mem_left hz.1 (hz.2.1 hv) (hu.2 hv), hz.2⟩⟩, htA⟩
  · rintro ⟨⟨ht, u, hu, htu, huc, w, hw, huniq⟩, htA⟩
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces ht
    exact ⟨⟨ht, htA⟩, u, h.mem_left hu (htu hv) (htA hv), htu, huc, w,
      ⟨h.mem_left hw.1 (hw.2.1 (htu hv)) (htA hv), hw.2⟩, fun z hz => huniq z ⟨hz.1.1, hz.2⟩⟩

omit [DecidableEq E] in
/-- The boundary polyhedron of a piece. -/
theorem IsSplit.space_boundary (h : IsSplit K.space A B) :
    ((restrict K A).boundary n).space = (K.boundary n).space ∩ A := by
  rw [SimplicialComplex.ext h.faces_boundary,
    (h.mono (iUnion₂_subset fun s hs => K.convexHull_subset_space hs.1) :
      IsSplit (K.boundary n).space A B).space_restrict]

end Manifold

/-- A collapse of a split set is one of each piece, and leaves no piece empty. -/
theorem IsSplit.polyhedronCollapses (h : IsSplit P A B) (hc : PolyhedronCollapses P Q) :
    PolyhedronCollapses (P ∩ A) (Q ∩ A) ∧ ((P ∩ A).Nonempty → (Q ∩ A).Nonempty) := by
  classical
  obtain ⟨S, L, hS, rfl, rfl, hSL⟩ := hc
  suffices H : L.faces ⊆ S.faces ∧
      Relation.ReflTransGen IsElementaryCollapse (restrict S A) (restrict L A) ∧
        ((restrict S A).faces.Nonempty → (restrict L A).faces.Nonempty) by
    obtain ⟨hLS, hcol, hne⟩ := H
    have hL : IsSplit L.space A B := h.mono (iUnion₂_subset fun s hs =>
      S.convexHull_subset_space (hLS hs))
    refine ⟨⟨restrict S A, restrict L A, hS.subset fun _ hs => hs.1, h.space_restrict,
      hL.space_restrict, hcol⟩, fun ⟨x, hx⟩ => ?_⟩
    rw [← h.space_restrict] at hx
    obtain ⟨s, hs, -⟩ := SimplicialComplex.mem_space_iff.1 hx
    obtain ⟨t, ht⟩ := hne ⟨s, hs⟩
    obtain ⟨v, hv⟩ := L.nonempty_of_mem_faces ht.1
    exact ⟨v, L.convexHull_subset_space ht.1 (subset_convexHull ℝ _ hv), ht.2 hv⟩
  induction hSL with
  | refl => exact ⟨subset_rfl, Relation.ReflTransGen.refl, id⟩
  | @tail M N _ hstep ih =>
    obtain ⟨hMS, hcol, hne⟩ := ih
    obtain ⟨σ, τ, hσ, hτ, hτσ, hcard, hfree, hN⟩ := hstep
    have hM : IsSplit M.space A B := h.mono (iUnion₂_subset fun s hs =>
      S.convexHull_subset_space (hMS hs))
    refine ⟨hN ▸ sdiff_subset.trans hMS, ?_, fun hnS => ?_⟩
    · obtain ⟨v, hv⟩ := M.nonempty_of_mem_faces hτ
      by_cases hvA : v ∈ A
      · refine hcol.tail ⟨σ, τ, hM.mem_left hσ (hτσ hv) hvA, hM.mem_left hτ hv hvA, hτσ, hcard,
          fun s hs => hfree s hs.1, Set.ext fun s => ?_⟩
        exact ⟨fun hs => ⟨⟨(hN.subset hs.1).1, hs.2⟩, (hN.subset hs.1).2⟩,
          fun hs => ⟨hN.superset ⟨hs.1.1, hs.2⟩, hs.1.2⟩⟩
      · have : GluingSpines.restrict N A = GluingSpines.restrict M A := by
          refine SimplicialComplex.ext (Set.ext fun s => ?_)
          refine ⟨fun hs => ⟨(hN.subset hs.1).1, hs.2⟩, fun hs => ⟨hN.superset ⟨hs.1, ?_⟩, hs.2⟩⟩
          rintro (rfl | rfl)
          exacts [hvA (hs.2 (hτσ hv)), hvA (hs.2 hv)]
        rwa [this]
    · obtain ⟨t, ht⟩ := hne hnS
      -- a vertex of the piece that is not the free face stays
      obtain ⟨u, hu, hu'⟩ : ∃ u : E, {u} ∈ N.faces ∧ u ∈ A := by
        obtain ⟨v, hv⟩ := M.nonempty_of_mem_faces ht.1
        have hone : ∀ {r}, r ∈ M.faces → ∀ {u}, u ∈ r → ({u} : Finset E) ∈ M.faces :=
          fun hr u hu => M.down_closed hr (Finset.singleton_subset_iff.2 hu)
            (Finset.singleton_nonempty u)
        have hσ1 : σ.card ≠ 1 := by
          have := (M.nonempty_of_mem_faces hτ).card_pos
          omega
        by_cases hvτ : {v} = τ
        · subst hvτ
          obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (a := v)
            (by simp at hcard; omega : 1 < σ.card)
          refine ⟨u, hN ▸ ⟨hone hσ hu, ?_⟩,
            (hM.mem_left hσ (hτσ (Finset.mem_singleton_self v)) (ht.2 hv)).2 hu⟩
          rintro (e | e)
          · exact hσ1 (e ▸ Finset.card_singleton u)
          · exact huv (Finset.singleton_inj.1 e)
        · refine ⟨v, hN ▸ ⟨hone ht.1 hv, ?_⟩, ht.2 hv⟩
          rintro (e | e)
          · exact hσ1 (e ▸ Finset.card_singleton v)
          · exact hvτ e
      exact ⟨{u}, hu, by simpa using hu'⟩

end Canon.ShadowRow

end
