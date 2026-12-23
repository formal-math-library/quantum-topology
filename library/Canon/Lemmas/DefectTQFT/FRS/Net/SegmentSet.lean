/-
The segments of a net as a whole.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence

/-!
# The set of segments

Let a net be a straight line of some chart off finitely many points on it, every component of the
net having one of these points. Then every segment has its ends among the points, it is on the
boundary or inside, and there are finitely many segments.

## Main results

* `DefectTQFT.Net.closure_segment_inter_nonempty`: every segment has an end.
* `DefectTQFT.Net.segment_subset_interior`: segments do not leave the interior.
* `DefectTQFT.Net.finite_segments`: there are finitely many.
-/

open Set Metric Topology Filter Real
open scoped Manifold ContDiff

namespace DefectTQFT.Net

noncomputable section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {G : Set X} {D : Disc X} {t : ℝ}

/-- A straight line through a boundary point runs along the boundary. -/
theorem line_subset_boundary (h : IsStar G D ![fun _ => t, fun _ => t + π])
    (hD : D.centrePt ∈ (𝓡∂ 2).boundary X) :
    G ∩ D.openPart ⊆ (𝓡∂ 2).boundary X := by
  have h0 : D.centre 0 = 0 := by
    have := (isBoundaryPoint_iff_zero D.chart D.centrePt_mem_source).1 hD
    rwa [show D.chart.extend (𝓡∂ 2) D.centrePt = D.centre from D.coord_centrePt] at this
  have hup : ∀ s ∈ Icc (-D.radius) D.radius, 0 ≤ s * cos t := fun s hs => by
    have := h.rays_subset_upper ((show polar D.centre s t ∈ _ by rw [rays_straight D.radius_pos.le]; exact ⟨s, hs, rfl⟩))
    simpa [upper, polar, h0] using this
  have hcos : cos t = 0 := by
    have h₁ := hup D.radius ⟨by linarith [D.radius_pos], le_rfl⟩
    have h₂ := hup (-D.radius) ⟨le_rfl, by linarith [D.radius_pos]⟩
    nlinarith [D.radius_pos]
  rintro x ⟨hxG, hx⟩
  have hm := (h.mem_iff (D.openPart_subset_carrier hx)).1 hxG
  rw [rays_straight D.radius_pos.le] at hm
  obtain ⟨s, -, hsx⟩ := hm
  refine (isBoundaryPoint_iff_zero D.chart hx.1).2 ?_
  rw [show D.chart.extend (𝓡∂ 2) x = polar D.centre s t from hsx.symm]
  simp [polar, h0, hcos]

variable {V : Set X}

/-- At a point off the chosen ones a straight disc may avoid them. -/
theorem exists_line_avoiding [T2Space X] (hV : V.Finite)
    (hstraight : ∀ x ∈ G \ V, ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
      IsStar G W ![fun _ => t, fun _ => t + π]) {x : X} (hx : x ∈ G \ V) :
    ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧ IsStar G W ![fun _ => t, fun _ => t + π] ∧
      Disjoint W.carrier V := by
  obtain ⟨W, t, rfl, hW⟩ := hstraight x hx
  obtain ⟨r, hr, hle, hsub⟩ := W.exists_shrink_subset
    (hV.isClosed.isOpen_compl.mem_nhds hx.2)
  replace hsub := hsub r hr hle le_rfl
  exact ⟨W.shrink r hr hle, t, rfl, hW.shrink hr hle, disjoint_left.2 fun _ hy => hsub hy⟩

/-- Every segment has an end among the chosen points. -/
theorem closure_segment_inter_nonempty [T2Space X] (hG : IsClosed G) (hV : V.Finite)
    (hstraight : ∀ x ∈ G \ V, ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
      IsStar G W ![fun _ => t, fun _ => t + π])
    (hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ V).Nonempty) {x : X} (hx : x ∈ G \ V) :
    (closure (connectedComponentIn (G \ V) x) ∩ V).Nonempty := by
  set C := connectedComponentIn (G \ V) x with hC
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hclG : closure C ⊆ G \ V := fun y hy =>
    ⟨hG.closure_subset (closure_mono ((connectedComponentIn_subset _ _).trans sdiff_subset) hy),
      fun hyV => (hne ▸ (⟨hy, hyV⟩ : y ∈ closure C ∩ V) : y ∈ (∅ : Set X))⟩
  have hclC : closure C ⊆ C := (isPreconnected_connectedComponentIn.closure).subset_connectedComponentIn
    (subset_closure (mem_connectedComponentIn hx)) hclG
  choose W τ hc hW hd using fun y (hy : y ∈ G \ V) => exists_line_avoiding hV hstraight hy
  set U : Set X := ⋃ (y) (hy : y ∈ C), (W y (connectedComponentIn_subset _ _ hy)).openPart
  have hCU : C ⊆ U := fun y hy => mem_iUnion₂.2 ⟨y, hy, by
    simpa [hc] using (W y (connectedComponentIn_subset _ _ hy)).centrePt_mem_openPart⟩
  obtain ⟨v, hv, hvV⟩ := hmeet x hx.1
  have hvC : v ∉ closure C := fun h => (hclG h).2 hvV
  obtain ⟨z, hz, hzU, hzC⟩ := isPreconnected_connectedComponentIn U (closure C)ᶜ
    (isOpen_iUnion fun y => isOpen_iUnion fun _ => Disc.isOpen_openPart _)
    isClosed_closure.isOpen_compl
    (fun z _ => (em (z ∈ closure C)).elim (fun h => Or.inl (hCU (hclC h))) Or.inr)
    ⟨x, mem_connectedComponentIn hx.1, hCU (mem_connectedComponentIn hx)⟩ ⟨v, hv, hvC⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzU
  have hyL := connectedComponentIn_subset (G \ V) x hy
  refine hzC (subset_closure ?_)
  rw [hC, connectedComponentIn_eq hy]
  exact (hW y hyL).isConnected_inter_carrier.isPreconnected.subset_connectedComponentIn (F := G \ V)
    (show y ∈ G ∩ (W y hyL).carrier from ⟨hyL.1,
      by simpa [hc] using (W y hyL).openPart_subset_carrier (W y hyL).centrePt_mem_openPart⟩)
    (fun w hw => ⟨hw.1, disjoint_left.1 (hd y hyL) hw.2⟩)
    ⟨connectedComponentIn_subset _ _ hz, (W y hyL).openPart_subset_carrier hzy⟩

/-- A segment is inside or on the boundary. -/
theorem segment_subset_interior [T2Space X] [IsManifold (𝓡∂ 2) ∞ X]
    (hstraight : ∀ x ∈ G \ V, ∃ (W : Disc X) (t : ℝ), W.centrePt = x ∧
      IsStar G W ![fun _ => t, fun _ => t + π]) {x : X}
    (hxi : x ∈ (𝓡∂ 2).interior X) :
    connectedComponentIn (G \ V) x ⊆ (𝓡∂ 2).interior X := by
  by_cases hx : x ∈ G \ V
  swap
  · rw [connectedComponentIn_eq_empty hx]
    exact empty_subset _
  choose W τ hc hW using hstraight
  set U : Set X := ⋃ (y) (hy : y ∈ (G \ V) ∩ (𝓡∂ 2).boundary X), (W y hy.1).openPart
  refine fun y hy => ?_
  rw [← (𝓡∂ 2).compl_boundary]
  intro hyb
  have hUG : U ∩ (G \ V) ⊆ (𝓡∂ 2).boundary X := by
    rintro z ⟨hz, hzG, -⟩
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz
    exact line_subset_boundary (hW w hw.1) (by rw [hc w hw.1]; exact hw.2) ⟨hzG, hzw⟩
  have hcl : IsClosed ((𝓡∂ 2).boundary X) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (n := ∞) (by simp)
  have hsub : connectedComponentIn (G \ V) x ⊆ (𝓡∂ 2).interior X ∪ U := fun z hz => by
    rw [← (𝓡∂ 2).compl_boundary]
    by_cases hzb : z ∈ (𝓡∂ 2).boundary X
    · have hzL := connectedComponentIn_subset _ _ hz
      exact Or.inr (mem_iUnion₂.2 ⟨z, ⟨hzL, hzb⟩,
        by simpa [hc z hzL] using (W z hzL).centrePt_mem_openPart⟩)
    · exact Or.inl hzb
  obtain ⟨z, hz, hzi, hzU⟩ := isPreconnected_connectedComponentIn _ _
    (by rw [← (𝓡∂ 2).compl_boundary]; exact hcl.isOpen_compl)
    (isOpen_iUnion fun w => isOpen_iUnion fun hw => (W w hw.1).isOpen_openPart) hsub
    ⟨x, mem_connectedComponentIn hx, hxi⟩
    (by
      have hyL := connectedComponentIn_subset _ _ hy
      exact ⟨y, hy, mem_iUnion₂.2 ⟨y, ⟨hyL, hyb⟩,
        by simpa [hc y hyL] using (W y hyL).centrePt_mem_openPart⟩⟩)
  rw [← (𝓡∂ 2).compl_boundary] at hzi
  exact hzi (hUG ⟨hzU, connectedComponentIn_subset _ _ hz⟩)

/-- **There are finitely many segments.** -/
theorem finite_segments [T2Space X] [CompactSpace X] (hG : IsNet G) (hV : V.Finite)
    (hVG : V ⊆ G) (hstraight : ∀ x ∈ G \ V, ∃ (W : Disc X) (t : ℝ),
      W.centrePt = x ∧ IsStar G W ![fun _ => t, fun _ => t + π])
    (hmeet : ∀ x ∈ G, (connectedComponentIn G x ∩ V).Nonempty) :
    (connectedComponentIn (G \ V) '' (G \ V)).Finite := by
  choose D n θ hc hθ using fun v (hv : v ∈ V) => hG.hasStar v (hVG hv)
  -- discs at the chosen points without others
  have hsmall : ∀ v, ∀ hv : v ∈ V, ∃ r, ∃ hr : 0 < r, ∃ hle : r ≤ (D v hv).radius,
      ((D v hv).shrink r hr hle).carrier ⊆ (V \ {v})ᶜ := fun v hv => by
    obtain ⟨r, hr, hle, hsub⟩ := (D v hv).exists_shrink_subset
      ((hV.subset (sdiff_subset (t := {v}))).isClosed.isOpen_compl.mem_nhds
        (fun h => h.2 (hc v hv)))
    exact ⟨r, hr, hle, hsub r hr hle le_rfl⟩
  choose r hr hle hsub using hsmall
  set piece : ∀ v, ∀ hv : v ∈ V, Fin (n v hv) → X := fun v hv j =>
    (D v hv).coord.symm (polar (D v hv).centre (r v hv) (θ v hv j (r v hv))) with hpiece
  refine (hV.biUnion' fun v hv => (finite_range fun j =>
    connectedComponentIn (G \ V) (piece v hv j))).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk, ha, -, hkr⟩ := hG.exists_segment hV hstraight hx
    (closure_segment_inter_nonempty hG.isClosed hV hstraight hmeet hx)
  set a := k 0 with hka
  set E := (D a ha).shrink (r a ha) (hr a ha) (hle a ha) with hE
  have hst : IsStar G E (θ a ha) := (hθ a ha).shrink (hr a ha) (hle a ha)
  have hEc : E.centrePt = a := hc a ha
  have h0 : ContinuousWithinAt k (Ioo 0 1) 0 :=
    (hk.smooth.continuousOn 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self
  have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo zero_ne_one]
    exact left_mem_Icc.2 zero_le_one
  have hopen : E.openPart ∈ 𝓝 (k 0) := E.isOpen_openPart.mem_nhds (by
    rw [← hka, ← hEc]; exact E.centrePt_mem_openPart)
  obtain ⟨u, hu, hu01⟩ := ((h0.eventually hopen).and self_mem_nhdsWithin).exists
  have huC : k u ∈ connectedComponentIn (G \ V) x := hkr.le (mem_image_of_mem k hu01)
  have huL := connectedComponentIn_subset (G \ V) x huC
  have hrays := (hst.mem_iff (E.openPart_subset_carrier hu)).1 huL.1
  simp only [rays, mem_insert_iff, mem_iUnion, mem_image] at hrays
  rcases hrays with h | ⟨j, ρ, hρ, h⟩
  · refine absurd ?_ huL.2
    have : k u = E.centrePt := by
      rw [Disc.centrePt, ← h]
      exact (E.coord.left_inv (by rw [E.coord_source]; exact hu.1)).symm
    rw [this, hEc]
    exact ha
  refine mem_iUnion₂.2 ⟨a, ha, j, ?_⟩
  have hρ0 : 0 < ρ := hρ.1.lt_of_ne fun h0 => huL.2 (by
    have : k u = E.centrePt := by
      rw [Disc.centrePt, ← polar_zero E.centre (θ a ha j ρ), h0, h]
      exact (E.coord.left_inv (by rw [E.coord_source]; exact hu.1)).symm
    rw [this, hEc]
    exact ha)
  have hRp : E.radius = r a ha := rfl
  -- the ray without its apex is in the segment
  set ray : ℝ → X := fun s => E.coord.symm (polar E.centre s (θ a ha j s))
  have hray : ∀ s ∈ Icc ρ E.radius, polar E.centre s (θ a ha j s) ∈ rays E.centre (θ a ha) E.radius :=
    fun s hs => mem_insert_of_mem _ (mem_iUnion.2 ⟨j, s, ⟨hρ.1.trans hs.1, hs.2⟩, rfl⟩)
  have hsubR : ray '' Icc ρ E.radius ⊆ G \ V := by
    rintro _ ⟨s, hs, rfl⟩
    have hs0 : 0 < s := hρ0.trans_le hs.1
    have hball : polar E.centre s (θ a ha j s) ∈ closedBall E.centre E.radius := by
      rw [Metric.mem_closedBall, dist_polar, abs_of_pos hs0]
      exact hs.2
    have ht := E.mem_target hball (hst.rays_subset_upper (hray s hs))
    have hmc : ray s ∈ E.carrier := ⟨E.coord_source ▸ E.coord.map_target ht,
      by rw [mem_preimage, E.coord.right_inv ht]; exact hball⟩
    refine ⟨(hst.mem_iff hmc).2 (by rw [E.coord.right_inv ht]; exact hray s hs), fun hsV => ?_⟩
    have hne : ray s ≠ a := fun he => by
      have : E.coord (ray s) = E.coord E.centrePt := by rw [he, hEc]
      rw [E.coord_centrePt, E.coord.right_inv ht] at this
      have := dist_polar E.centre s (θ a ha j s)
      simp_all [abs_of_pos hs0]
    exact hsub a ha hmc ⟨hsV, hne⟩
  have hconn : IsPreconnected (ray '' Icc ρ E.radius) := isPreconnected_Icc.image _
    (E.continuousOn_coord_symm.comp (continuous_polar _ continuous_id (hst.continuous j)).continuousOn
      fun s hs => ⟨rays_subset_closedBall _ _ E.radius_pos.le (hray s hs),
        hst.rays_subset_upper (hray s hs)⟩)
  have hstart : ray ρ = k u := by
    show E.coord.symm _ = _
    rw [h]
    exact E.coord.left_inv (by rw [E.coord_source]; exact hu.1)
  have hend : piece a ha j = ray E.radius := rfl
  show connectedComponentIn (G \ V) (piece a ha j) = connectedComponentIn (G \ V) x
  rw [connectedComponentIn_eq huC,
    hend, ← hstart]
  exact (connectedComponentIn_eq (hconn.subset_connectedComponentIn
    ⟨ρ, ⟨le_rfl, hρ.2⟩, rfl⟩ hsubR ⟨E.radius, ⟨hρ.2, le_rfl⟩, rfl⟩)).symm

end

end DefectTQFT.Net
