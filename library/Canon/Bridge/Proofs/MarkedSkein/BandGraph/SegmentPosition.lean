/-
Parallel curves of all boundary segments beside given curves.
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.SegmentCurves
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents

/-!
# Position of the curves parallel to the segments

The boundary segments do not depend on the triangulation. In a triangulated model the lens arcs
along the boundary edges, drawn near enough to the boundary, are parallel to the segments, meet
one another and the edges in marked points only and miss a given compact set of the interior.

## Main results

* `MarkedSurface.Realisation.exists_segment_edgeSet_eq`: one set of segments;
* `MarkedSurface.TriangulatedModel.exists_segmentCurves`: the parallel curves.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} {T : ι → Arc (𝓡∂ 2) M}

namespace TriangulatedModel

variable {R : Realisation o T} (m : TriangulatedModel R)

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- A point of the model is on the boundary exactly when its image is. -/
theorem mem_boundary_iff (x : m.X.carrier) : x ∈ m.X.boundary ↔ m.h x ∈ (𝓡∂ 2).boundary S := by
  refine Iff.symm ?_
  rw [← Canon.manifoldBoundary_eq_boundary, ← Canon.image_manifoldBoundary m.h,
    m.h.injective.mem_set_image, Canon.manifoldBoundary_eq_boundary]
  rfl

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] in
/-- The closed edge over an edge of the realisation lies over it. -/
theorem image_edge_inner_subset (e : ι ⊕ Fin R.segmentCount) {x : m.X.carrier}
    (hx : x ∈ (m.U.edge (m.edgeEquiv e)).inner) :
    ∃ hM : m.h x ∉ M, (⟨m.h x, hM⟩ : {y : S // y ∉ M}) ∈ R.triangulation.edgeSet e := by
  obtain ⟨y, hy, hye⟩ := (m.image_inner e).subset (mem_image_of_mem _ hx)
  refine ⟨hye ▸ y.2, ?_⟩
  convert hy using 1
  exact Subtype.ext hye.symm

end TriangulatedModel

namespace Realisation

variable [Finite ι] (R : Realisation o T)

/-- The boundary off the marked points is the union of the segments. -/
theorem mem_boundary_iff_exists_segment (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {y : S}
    (hy : y ∉ M) : y ∈ (𝓡∂ 2).boundary S ↔
      ∃ s, (⟨y, hy⟩ : {x : S // x ∉ M}) ∈ R.triangulation.edgeSet (Sum.inr s) := by
  obtain ⟨m, -, -, -, -⟩ := exists_triangulatedModel_of_groups R hb (k := 0) (n := Fin.elim0)
    (fun a => a.elim0) (fun a => a.elim0) fun a => a.elim0
  obtain ⟨x, rfl⟩ := m.h.surjective y
  rw [← m.mem_boundary_iff]
  constructor
  · intro hx
    have hint : x ∉ m.X.interior := fun h =>
      (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left h hx
    rcases m.U.cover x with h | ⟨i, hi⟩ | ⟨f, z, hz, rfl⟩
    · exact absurd (Finset.mem_coe.1 (m.image_marked.subset (mem_image_of_mem m.h h))) hy
    · obtain ⟨e, rfl⟩ := m.edgeEquiv.surjective i
      rcases (m.U.edge (m.edgeEquiv e)).isInterior_or_isBoundary with h | h
      · exact absurd (h hi) hint
      · obtain ⟨s, rfl⟩ := Sum.isRight_iff.1 ((m.isBoundary_edge_iff e).1 h)
        exact ⟨s, (m.image_edge_inner_subset _ hi).2⟩
    · exact absurd (m.U.face_mem_interior f hz) hint
  · rintro ⟨s, hs⟩
    have h := (m.image_inner (Sum.inr s)).ge ⟨_, hs, rfl⟩
    rw [m.h.injective.mem_set_image] at h
    exact (m.isBoundary_edge_iff (Sum.inr s)).2 rfl h

/-- A segment of one realisation is inside a segment of the other. -/
theorem exists_segment_edgeSet_subset (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {κ : Type*}
    [Finite κ] {T' : κ → Arc (𝓡∂ 2) M} (R' : Realisation o T') (s : Fin R.segmentCount) :
    ∃ b, R.triangulation.edgeSet (Sum.inr s) ⊆ R'.triangulation.edgeSet (Sum.inr b) := by
  obtain ⟨f, k, hfk⟩ := R.triangulation.side_surjective (Sum.inr s)
  have hconn : IsConnected (R.triangulation.edgeSet (Sum.inr s)) := by
    rw [← hfk, Surface.IdealTriangulation.edgeSet_side]
    exact (Surface.isConnected_side k).image _ (R.triangulation.continuous_faceMap f).continuousOn
  obtain ⟨⟨y, hy⟩, hya⟩ := hconn.nonempty
  have hsub : R.triangulation.edgeSet (Sum.inr s) ⊆
      ⋃ b, R'.triangulation.edgeSet (Sum.inr b) := fun x hx =>
    mem_iUnion.2 ((R'.mem_boundary_iff_exists_segment hb x.2).1
      ((R.mem_boundary_iff_exists_segment hb x.2).2 ⟨s, hx⟩))
  obtain ⟨b, hb'⟩ := mem_iUnion.1 (hsub hya)
  refine ⟨b, ?_⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hconn.isPreconnected
    (R'.triangulation.edgeSet (Sum.inr b))
    (⋃ c : {c // c ≠ b}, R'.triangulation.edgeSet (Sum.inr c.1))
    (R'.triangulation.isClosed_edgeSet _)
    (isClosed_iUnion_of_finite fun c => R'.triangulation.isClosed_edgeSet _)
    (fun x hx => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 (hsub hx)
      by_cases hcb : c = b
      · exact Or.inl (hcb ▸ hc)
      · exact Or.inr (mem_iUnion.2 ⟨⟨c, hcb⟩, hc⟩))
    (eq_empty_of_forall_notMem fun x ⟨_, hxb, hxc⟩ => by
      obtain ⟨c, hc⟩ := mem_iUnion.1 hxc
      exact disjoint_left.1 (R'.triangulation.edgeSet_disjoint
        fun h => c.2 (Sum.inr_injective h).symm) hxb hc) with h | h
  · exact h
  · obtain ⟨c, hc⟩ := mem_iUnion.1 (h hya)
    exact absurd hb' (disjoint_left.1 (R'.triangulation.edgeSet_disjoint
      fun h => c.2 (Sum.inr_injective h)) hc)

/-- Two realisations have the same boundary segments. -/
theorem exists_segment_edgeSet_eq (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {κ : Type*} [Finite κ]
    {T' : κ → Arc (𝓡∂ 2) M} (R' : Realisation o T') (s : Fin R.segmentCount) :
    ∃ s', R'.triangulation.edgeSet (Sum.inr s') = R.triangulation.edgeSet (Sum.inr s) := by
  obtain ⟨s', hs⟩ := R.exists_segment_edgeSet_subset hb R' s
  obtain ⟨s'', hs'⟩ := R'.exists_segment_edgeSet_subset hb R s'
  obtain ⟨f, k, hfk⟩ := R.triangulation.side_surjective (Sum.inr s)
  have hne : (R.triangulation.edgeSet (Sum.inr s)).Nonempty := by
    rw [← hfk, Surface.IdealTriangulation.edgeSet_side]
    exact (Surface.isConnected_side k).nonempty.image _
  have : s'' = s := by
    by_contra h
    obtain ⟨x, hx⟩ := hne
    exact disjoint_left.1 (R.triangulation.edgeSet_disjoint fun e => h (Sum.inr_injective e))
      (hs' (hs hx)) hx
  exact ⟨s', Subset.antisymm (this ▸ hs') hs⟩

omit [T2Space S] [CompactSpace S] [ConnectedSpace S] [Finite ι] in
/-- A curve parallel to a segment of one realisation is parallel to the same segment of every
other. -/
theorem IsSegmentCurve.congr {R : Realisation o T} {κ : Type*} {T' : κ → Arc (𝓡∂ 2) M}
    {R' : Realisation o T'} {s : Fin R.segmentCount} {s' : Fin R'.segmentCount} {C : Set S}
    (h : R.IsSegmentCurve s C)
    (he : R'.triangulation.edgeSet (Sum.inr s') = R.triangulation.edgeSet (Sum.inr s)) :
    R'.IsSegmentCurve s' C := by
  unfold Realisation.IsSegmentCurve at h ⊢
  rwa [he]

end Realisation

namespace TriangulatedModel

variable {R : Realisation o T} (m : TriangulatedModel R)

omit [CompactSpace S] [ConnectedSpace S] in
open Canon in
/-- **Parallel curves of all segments.** -/
theorem exists_segmentCurves {R : Realisation o T} (m : TriangulatedModel R) (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) {K : Set S}
    (hK : IsCompact K) (hKb : Disjoint K ((𝓡∂ 2).boundary S)) :
    ∃ C : Fin R.segmentCount → Set S, (∀ s, R.IsSegmentCurve s (C s)) ∧
      (Pairwise fun s s' => C s ∩ C s' ⊆ (↑M : Set S)) ∧ ∀ s, Disjoint (C s) K ∧
        ∀ i, C s ∩ closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl i)) ⊆ (↑M : Set S) := by
  classical
  have hmem : ∀ x : m.X.carrier, x ∈ m.X.marked ↔ m.h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← m.image_marked, m.h.injective.mem_set_image]
  choose P hP using fun s : Fin R.segmentCount =>
    m.U.gluing.exists_side_eq (m.edgeEquiv (Sum.inr s))
  let Φ : Fin R.segmentCount → ℝ × ℝ → S := fun s q =>
    m.h (m.U.face (P s).1 (lensPath (P s).2 q.1 q.2))
  have htri : ∀ k, ∀ c ∈ Icc (0 : ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      lensPath k c t ∈ stdTriangle := fun k c hc t ht => by
    obtain ⟨h, e⟩ := lensPath_eq_diamondPoint k hc ht
    rw [e]
    exact (diamondPoint_mem_closedSector k (bijOn_id _) h
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four hc.1) ht.1) (sub_nonneg.2 ht.2))).1
  have hΦc : ∀ s, ContinuousOn (Φ s) (Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1) := fun s =>
    m.h.continuous.comp_continuousOn ((m.U.face_continuousOn _).comp
      (by unfold lensPath sidePath; fun_prop) fun q hq => htri _ _ hq.1 _ hq.2)
  have hend : ∀ s c, Φ s (c, 0) ∈ M ∧ Φ s (c, 1) ∈ M := fun s c => by
    simp only [Φ, lensPath_zero_one, ← hmem]
    exact ⟨m.U.face_vertex_mem_marked _ _, m.U.face_vertex_mem_marked _ _⟩
  have hside : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1,
      m.U.face (P s).1 (lensPath (P s).2 0 t) ∈ (m.U.edge (m.edgeEquiv (Sum.inr s))).inner :=
    fun s t ht => by
    rw [← hP s, show lensPath (P s).2 0 t = sidePath (P s).2 t by simp [lensPath]]
    exact (m.U.face_side (P s).1 (P s).2).image_eq ▸
      mem_image_of_mem _ (sidePath_image (P s).2 ▸ mem_image_of_mem _ ht)
  have hbd0 : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, Φ s (0, t) ∈ (𝓡∂ 2).boundary S := fun s t ht => by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact hb _ (hend s 0).1
    · exact hb _ (hend s 0).2
    · exact (m.mem_boundary_iff _).1 ((m.isBoundary_edge_iff (Sum.inr s)).2 rfl (hside s t h))
  -- a depth at which no lens meets the compact set
  let bad : Set ℝ :=
    ⋃ s, Prod.fst '' ((Icc (0 : ℝ) (1 / 2) ×ˢ Icc (0 : ℝ) 1) ∩ Φ s ⁻¹' K)
  have hbad : IsCompact bad := isCompact_iUnion fun s =>
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      ((hΦc s).preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) hK.isClosed)
      inter_subset_left).image continuous_fst
  have h0bad : (0 : ℝ) ∉ bad := by
    rintro h
    obtain ⟨s, ⟨_, t⟩, ⟨⟨-, ht⟩, hq⟩, rfl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 hKb hq (hbd0 s t ht)
  obtain ⟨δ, hδ, hδbad⟩ := Metric.mem_nhds_iff.1 (hbad.isClosed.isOpen_compl.mem_nhds h0bad)
  set c := min (1 / 2 : ℝ) (δ / 2) with hc
  have hcI : c ∈ Ioc (0 : ℝ) (1 / 2) := ⟨lt_min (by norm_num) (by linarith), min_le_left _ _⟩
  have hcK : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, Φ s (c, t) ∉ K := fun s t ht hmem' => by
    refine hδbad (a := c) ?_ (mem_iUnion.2 ⟨s, (c, t), ⟨⟨Ioc_subset_Icc_self hcI, ht⟩, hmem'⟩, rfl⟩)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hcI.1]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hface : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1,
      lensPath (P s).2 c t ∈ stdTriangleInterior := fun s t ht =>
    (lensPath_mem_sector _ hcI ht).1.1
  refine ⟨fun s => (fun t => Φ s (c, t)) '' Icc 0 1, fun s => ?_, fun s s' hne => ?_,
    fun s => ⟨?_, fun i => ?_⟩⟩
  · -- the homotopy to the side
    let G : ℝ × ℝ → m.X.carrier := fun q =>
      m.U.face (P s).1 (lensPath (P s).2 (c * (1 - q.1)) q.2)
    have hGmem : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        c * (1 - q.1) ∈ Icc (0 : ℝ) (1 / 2) := fun q hq =>
      ⟨mul_nonneg hcI.1.le (sub_nonneg.2 hq.1.2),
        (mul_le_of_le_one_right hcI.1.le (by linarith [hq.1.1])).trans hcI.2⟩
    have hGc : ContinuousOn G (Icc 0 1 ×ˢ Icc 0 1) :=
      (m.U.face_continuousOn _).comp (by unfold lensPath sidePath; fun_prop)
        fun q hq => htri _ _ (hGmem q hq) _ hq.2
    have hG0 : ∀ u, G (u, 0) = m.U.face (P s).1 (stdTriangleVertex (P s).2) ∧
        G (u, 1) = m.U.face (P s).1 (stdTriangleVertex ((P s).2 + 1)) := fun u => by
      constructor <;> simp [G, lensPath_zero_one]
    have hGm : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, G (u, t) ∉ m.X.marked := by
      intro u hu t ht
      rcases hu.2.eq_or_lt with rfl | hu1
      · intro hM
        simp only [G, sub_self, mul_zero] at hM
        exact (m.image_edge_inner_subset _ (hside s t ht)).1 ((hmem _).1 hM)
      · exact m.U.notMem_marked _ _ (lensPath_mem_sector (P s).2
          ⟨mul_pos hcI.1 (sub_pos.2 hu1), (mul_le_of_le_one_right hcI.1.le
            (by linarith [hu.1])).trans hcI.2⟩ ht).1.1
    have hσc : ContinuousOn (fun t => G (1, t)) (Icc 0 1) :=
      hGc.comp (by fun_prop) fun t ht => ⟨right_mem_Icc.2 zero_le_one, ht⟩
    have hσI : (fun t => G (1, t)) '' Ioo 0 1 = (m.U.edge (m.edgeEquiv (Sum.inr s))).inner := by
      rw [← hP s]
      show (fun t => m.U.face _ (lensPath _ (c * (1 - 1)) t)) '' _ = _
      simp only [sub_self, mul_zero, lensPath, zero_mul, zero_smul, add_zero]
      rw [← image_image (m.U.face (P s).1) (sidePath (P s).2), sidePath_image]
      exact (m.U.face_side _ _).image_eq
    have hσi : InjOn (fun t => G (1, t)) (Ioo 0 1) := fun a ha b hb e => by
      simp only [G, sub_self, mul_zero, lensPath, zero_mul, zero_smul, add_zero] at e
      exact sidePath_injective (P s).2 ((m.U.face_side _ _).injOn
        (sidePath_image (P s).2 ▸ mem_image_of_mem _ ha)
        (sidePath_image (P s).2 ▸ mem_image_of_mem _ hb) e)
    have hli : InjOn (fun t => Φ s (c, t)) (Ioo 0 1) := fun a ha b hb e =>
      lensPath_injective (P s).2 c ((m.U.face_injOn _) (hface s a ha) (hface s b hb)
        (m.h.injective e))
    have hint : ∀ t ∈ Ioo (0 : ℝ) 1,
        Φ s (c, t) ∉ M ∧ Φ s (c, t) ∉ (𝓡∂ 2).boundary S := fun t ht =>
      ⟨fun hM => m.U.notMem_marked _ _ (hface s t ht) ((hmem _).2 hM), fun hB =>
        (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
          (m.U.face_mem_interior _ (hface s t ht)) ((m.mem_boundary_iff _).2 hB)⟩
    let γ : unitInterval → S := fun t => Φ s (c, t)
    have hγ : Continuous γ := by
      refine continuousOn_iff_continuous_domRestrict.1 ((hΦc s).comp (f := fun t : ℝ => (c, t))
        (by fun_prop) fun t ht => ⟨Ioc_subset_Icc_self hcI, ht⟩)
    have hIoo : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t h0 h1 =>
      ⟨unitInterval.pos_iff_ne_zero.2 h0, unitInterval.lt_one_iff_ne_one.2 h1⟩
    have hrange : range γ = (fun t => Φ s (c, t)) '' Icc 0 1 := by
      rw [show γ = (fun t => Φ s (c, t)) ∘ Subtype.val from rfl, range_comp, Subtype.range_coe]
    obtain ⟨h₁, h₂, -⟩ := isIrreducible_range_of_forall_disc (M := M) hγ (hend s c).1 (hend s c).2
      (fun a b e => by
        by_cases ha : a = 0 ∨ a = 1
        · by_cases hb' : b = 0 ∨ b = 1
          · rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
            exacts [Or.inl rfl, Or.inr (Or.inl ⟨rfl, rfl⟩), Or.inr (Or.inr ⟨rfl, rfl⟩), Or.inl rfl]
          · push Not at hb'
            refine absurd ?_ (hint b (hIoo b hb'.1 hb'.2)).1
            rw [show Φ s (c, (b : ℝ)) = γ b from rfl, ← e]
            rcases ha with rfl | rfl
            exacts [(hend s c).1, (hend s c).2]
        · push Not at ha
          by_cases hb' : b = 0 ∨ b = 1
          · refine absurd ?_ (hint a (hIoo a ha.1 ha.2)).1
            rw [show Φ s (c, (a : ℝ)) = γ a from rfl, e]
            rcases hb' with rfl | rfl
            exacts [(hend s c).1, (hend s c).2]
          · push Not at hb'
            exact Or.inl (Subtype.ext (hli (hIoo a ha.1 ha.2) (hIoo b hb'.1 hb'.2) e)))
      (fun t h0 h1 => hint t (hIoo t h0 h1))
      (fun f hf h01 hfC hfM => by
        obtain ⟨b, hb'⟩ := (m.U.edge (m.edgeEquiv (Sum.inr s))).exists_isArcHomotopic hσc hσi hσI
        have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
        have hac : ContinuousOn (fun t => G (0, t)) (Icc 0 1) :=
          hGc.comp (by fun_prop) fun t ht => ⟨h0I, ht⟩
        have hg0 : G (0, 0) ∈ m.X.marked := by
          rw [(hG0 0).1]; exact m.U.face_vertex_mem_marked _ _
        have hΦG : ∀ t, Φ s (c, t) = m.h (G (0, t)) := fun t => by simp [Φ, G]
        obtain ⟨γ', hγ', hhom⟩ := Canon.IdealTriangulation.exists_isArcHomotopic_mapsTo_of_disc
          (m.U.isOpen_cuspNhd m.U.depth (G (0, 0))) hac
          (m.U.mem_cuspNhd m.U.isSmallDepth_depth.1 hg0)
          (m.h.injective (by rw [← hΦG, ← hΦG]; exact h01)) (hGm 0 h0I) hg0
          (f := m.h.symm ∘ f) (m.h.symm.isEmbedding.comp hf) (by
            refine m.h.injective.image_injective ?_
            rw [image_comp, image_image, image_image]
            simp only [Homeomorph.apply_symm_apply]
            refine (Eq.trans ?_ hfC).trans (hrange.trans ?_)
            · simp
            · rw [image_image]; exact image_congr fun t _ => hΦG t) (fun z hz hM => by
            have hfz : f z ∈ M := by simpa using (hmem _).1 hM
            obtain ⟨w, hw, hwe⟩ : γ 0 ∈ f '' {z | (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1} :=
              hfC ▸ mem_range_self _
            have := hf.injective ((hfM.subset ⟨mem_range_self z, hfz⟩).trans hwe.symm)
            rw [this] at hz
            exact hz.ne (mem_sphere_zero_iff_norm.1 hw))
        exact m.U.not_isArcHomotopic_of_mapsTo_cuspNhd hγ' b
            (hhom.trans ((show Canon.MarkedSurface.IsArcHomotopic (fun t => G (0, t))
              (fun t => G (1, t)) from ⟨G, hGc, fun _ _ => rfl, fun _ _ => rfl,
                fun u _ => ⟨(hG0 u).1.trans (hG0 0).1.symm, (hG0 u).2.trans (hG0 0).2.symm⟩,
                hGm⟩).trans hb')))
    rw [hrange] at h₁ h₂
    refine ⟨h₁, h₂, fun q => m.h (G q), m.h.continuous.comp_continuousOn hGc,
      ?_, ?_, fun u _ => ⟨?_, ?_⟩, fun u hu t ht hM => hGm u hu t ht ((hmem _).2 hM), ?_, ?_,
      fun a ha b hb e => hσi ha hb (m.h.injective e), ?_⟩
    · simp only [← hmem, (hG0 0).1]; exact m.U.face_vertex_mem_marked _ _
    · simp only [← hmem, (hG0 0).2]; exact m.U.face_vertex_mem_marked _ _
    · simp only [(hG0 u).1, (hG0 0).1]
    · simp only [(hG0 u).2, (hG0 0).2]
    · intro a ha b hb e
      exact hli ha hb (by simpa [Φ, G] using e)
    · exact image_congr fun t _ => by simp [Φ, G]
    · rw [← image_image m.h]
      refine (congrArg (m.h '' ·) ?_).trans
        (Canon.IdealTriangulation.image_edge_eq_closure (m.image_inner (Sum.inr s)))
      obtain ⟨b, hb'⟩ := (m.U.edge (m.edgeEquiv (Sum.inr s))).exists_isArcHomotopic hσc hσi hσI
      have he := hb'.apply_zero_one
      show (fun t => G (1, t)) '' Icc 0 1 = _ '' Icc 0 1
      rw [← Ioo_union_both zero_le_one, image_union, image_union, hσI]
      congr 1
      rw [image_pair, image_pair]
      cases b <;> simp only [cond_true, cond_false, sub_zero, sub_self] at he <;>
        simp [← he.1, ← he.2, pair_comm]
  · rintro _ ⟨⟨t, ht, rfl⟩, t', ht', e⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact (hend s c).1
    · exact (hend s c).2
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht' with rfl | rfl | h'
    · exact e ▸ (hend s' c).1
    · exact e ▸ (hend s' c).2
    refine absurd (m.h.injective e.symm) fun e' => disjoint_left.1
      (m.U.disjoint_lensArc_inner (f := (P s).1) (k := (P s).2) (g := (P s').1) (l := (P s').2)
        hcI hcI (Or.inl fun h => hne ?_)) ⟨t, h, rfl⟩ ⟨t', h', e'.symm⟩
    refine Sum.inr_injective (m.edgeEquiv.injective ?_)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [← hP s, ← hP s', h1, h2]
  · refine disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩
    exact hcK s t ht
  · rintro _ ⟨⟨t, ht, rfl⟩, hx⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h
    · exact (hend s c).1
    · exact (hend s c).2
    by_contra hM
    have he := closure_subtype.2 (show (((⟨_, hM⟩ : {y : S // y ∉ M})) : S) ∈ _ from hx)
    rw [(R.triangulation.isClosed_edgeSet _).closure_eq] at he
    have := (m.image_inner (Sum.inl i)).ge ⟨_, he, rfl⟩
    rw [m.h.injective.mem_set_image] at this
    exact disjoint_left.1 (m.U.edge_face_disjoint _ _) this (mem_image_of_mem _ (hface s t h))

end TriangulatedModel

end MarkedSurface

end
