/-
The frontier of the realisation.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Existence.Realisation.Shape

/-!
# The frontier of the realisation

In a slab the realisation is the section times the closed slab, in a ball it is the blocks.  A
block is a neighbourhood in its ball of each of its points off the middles of the walls, and past
these middles no block goes on.  So the frontier is made of the middles of the walls and of the
chords of the gaps times the closed slabs.  It is the closure of its interior.

## Main results

* `SkeinStructure.Guts.DiscSystem.isClosed_realisation`,
  `SkeinStructure.Guts.DiscSystem.closure_interior_realisation`
* `SkeinStructure.Guts.DiscSystem.frontier_realisation`
-/

open Set Metric Topology Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}
  {M : Mating D} {W : WallFamily M}

/-- A height of the closed slab outside the open one is the height of a side. -/
private theorem exists_eq_height {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (h : t ∉ Ioo (-1 : ℝ) 1) :
    ∃ b, t = height b := by
  rcases ht.1.lt_or_eq with h1 | rfl
  · exact ⟨true, ht.2.antisymm (not_lt.1 fun h2 => h ⟨h1, h2⟩)⟩
  · exact ⟨false, rfl⟩

/-- The realisation is closed. -/
theorem isClosed_realisation [T2Space X] (B : Blocks W) : IsClosed (D.realisation B.block) :=
  (isClosed_iUnion_of_finite fun i => ((isClosed_sectionSet.isCompact.prod isCompact_Icc).image
      (D.isOpenEmbedding_slab i).continuous).isClosed).union
    (finite_regions.isClosed_biUnion fun _ hΦ => (B.isCompact_block hΦ).isClosed)

/-- A point of a side is in the realisation just over the section. -/
theorem side_mem_realisation_iff (B : Blocks W) {i : Fin m} {b : Bool}
    {z : closedBall (0 : ℂ) 1} :
    D.side i b z ∈ D.realisation B.block ↔ z ∈ D.sectionSet 0 i := by
  refine ⟨?_, fun hz => Or.inl (mem_iUnion.2 ⟨i, (z, height b),
    ⟨hz, by cases b <;> norm_num [height]⟩, rfl⟩)⟩
  rintro (h | h)
  · obtain ⟨j, ⟨y, t⟩, ⟨hy, -⟩, he⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by
      by_contra hji
      exact disjoint_left.1 (D.disjoint_range hji) ⟨_, he⟩ ⟨_, rfl⟩
    obtain rfl : y = z := (Prod.mk.inj ((D.isOpenEmbedding_slab j).injective he)).1
    exact hy
  · obtain ⟨Φ, hΦ, h⟩ := mem_iUnion₂.1 h
    obtain ⟨w, V, y, hV, -, hy, he⟩ := (B.side_mem_block_iff hΦ i b z).1 h
    obtain ⟨hw, rfl⟩ := side_inj he
    obtain rfl : w.1 = i := congrArg Prod.fst hw
    exact mem_iUnion₂.2 ⟨V, hV, hy⟩

/-- The section of a disc is the closure of its interior. -/
theorem subset_closure_interior_sectionSet (hD : D.IsPrime) {t : ℝ} (ht : |t| ≤ 1) {i : Fin m} :
    D.sectionSet t i ⊆ closure (interior (D.sectionSet t i)) := by
  intro z hz
  obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.1 hz
  obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (s := V)
    (by have := two_le_ncard_of_mem_cells hD hV.1; omega)
  obtain rfl := hV.2 x hx
  obtain ⟨w₁, -⟩ := cellWidth_bounds (D := D) (t := t) x.1 x.2.pos ht
  set p : ℂ := D.rimAt x.1 (2 * (x.2 : ℕ) + D.cellPos V x + 0) with hpdef
  have hp : ∀ s ∈ V,
      0 < chordMap (D.rimAt x.1 (D.gapStart V t s)) (D.rimAt x.1 (D.gapStop V t s)) p := by
    intro s hs
    have hsi := hV.2 s hs
    have h := (chordMap_edge hD hV.1 hs hx ht (d := 0)
      (by rw [abs_zero, hsi]; exact w₁.le)).2
    rw [hsi] at h
    exact h (by rintro (⟨-, h⟩ | ⟨-, h⟩) <;> linarith)
  let γ : ℝ → closedBall (0 : ℂ) 1 := fun r =>
    ⟨AffineMap.lineMap (z : ℂ) p (projIcc 0 1 zero_le_one r : ℝ),
      (convex_closedBall (0 : ℂ) 1).lineMap_mem z.2
        (mem_closedBall_zero_iff.2 (norm_rimAt _ _).le) (projIcc 0 1 zero_le_one r).2⟩
  have hγ : Continuous γ := Continuous.subtype_mk (AffineMap.lineMap_continuous.comp
    (continuous_subtype_val.comp continuous_projIcc)) _
  have h0 : γ 0 = z := Subtype.ext (by simp [γ])
  rw [← h0]
  refine map_mem_closure hγ (show (0 : ℝ) ∈ closure (Ioo 0 1) by simp [closure_Ioo]) fun r hr => ?_
  have hall := ((toFinite {s ∈ V | ¬ D.HoldsGap V s}).eventually_all (l := 𝓝 (γ r))
    (p := fun s y => 0 ≤ chordMap (D.rimAt x.1 (D.gapStart V t s)) (D.rimAt x.1 (D.gapStop V t s))
      ((y : closedBall (0 : ℂ) 1) : ℂ))).2 fun s hs => by
    refine (((continuous_chordMap _ _).comp continuous_subtype_val).continuousAt.eventually
      (eventually_gt_nhds ?_)).mono fun y hy => le_of_lt hy
    simp only [Function.comp_apply, γ, projIcc_of_mem _ (Ioo_subset_Icc_self hr), chordMap_lineMap]
    nlinarith [hp s hs.1, hzV.2 s hs.1 hs.2, hr.1, hr.2]
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [hall] with y hy
  exact mem_iUnion₂.2 ⟨V, hV, y.2, fun s hs hsh => hy s ⟨hs, hsh⟩⟩

/-- The realisation is the closure of its interior. -/
theorem closure_interior_realisation [T2Space X] (hD : D.IsPrime) (B : Blocks W) :
    closure (interior (D.realisation B.block)) = D.realisation B.block := by
  refine (closure_minimal interior_subset (isClosed_realisation B)).antisymm ?_
  refine union_subset (iUnion_subset fun i => ?_) (iUnion₂_subset fun Φ hΦ =>
    (B.subset_closure_interior hΦ).trans
      (closure_mono (interior_mono (subset_union_of_subset_right (subset_biUnion_of_mem hΦ) _))))
  rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
  refine map_mem_closure (D.isOpenEmbedding_slab i).continuous
    (show (z, t) ∈ closure (interior (D.sectionSet 0 i) ×ˢ Ioo (-1 : ℝ) 1) by
      rw [closure_prod_eq, closure_Ioo (by norm_num)]
      exact ⟨subset_closure_interior_sectionSet hD (by simp) hz, ht⟩) fun p hp => ?_
  exact interior_maximal
    ((image_mono (Set.prod_mono interior_subset Ioo_subset_Icc_self)).trans fun y hy =>
      Or.inl (mem_iUnion.2 ⟨i, hy⟩))
    ((D.isOpenEmbedding_slab i).isOpenMap _ (isOpen_interior.prod isOpen_Ioo))
    (mem_image_of_mem _ hp)

/-- **The frontier of the realisation.**  It is made of the middles of the walls and of the chords
of the gaps times the closed slabs. -/
theorem frontier_realisation (hX : IsPared P) (hD : D.IsPrime) (B : Blocks W) :
    frontier (D.realisation B.block) = (⋃ q : D.gaps, range fun a => W.wall q (a, 0)) ∪
      ⋃ q : D.gaps, D.slab q.1.1.1 '' (range (D.gapPoint q 0) ×ˢ Icc (-1) 1) := by
  have := hX.t2Space
  set R := D.realisation B.block
  have hRc : IsClosed R := isClosed_realisation B
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  -- the frontier of a section is made of the chords of the gaps on each side
  have hfr : ∀ (i : Fin m) (b : Bool), ∀ z ∈ frontier (D.sectionSet 0 i),
      ∃ q : D.gaps, q.1.1 = (i, b) ∧ z ∈ range (D.gapPoint q 0) := by
    intro i b z hz
    rw [frontier_sectionSet hX hD h0] at hz
    simp only [mem_preimage, mem_iUnion] at hz
    obtain ⟨V, hV, s, ⟨hs, hsh⟩, hz⟩ := hz
    obtain ⟨u, hu⟩ := (range_gapPoint ⟨((i, b), V, s), hV, hs, hsh⟩ 0).superset hz
    exact ⟨⟨((i, b), V, s), hV, hs, hsh⟩, rfl, Subtype.val_injective hu.2 ▸ hu.1⟩
  have hsec : ∀ (q : D.gaps) u, D.gapPoint q 0 u ∈ frontier (D.sectionSet 0 q.1.1.1) := fun q u => by
    rw [frontier_sectionSet hX hD h0]
    exact mem_iUnion₂.2 ⟨q.1.2.1, q.2.1, mem_iUnion₂.2 ⟨q.1.2.2, q.2.2,
      (range_gapPoint q 0).subset ⟨_, mem_range_self u, rfl⟩⟩⟩
  -- the open slabs
  have hopen : ∀ {i : Fin m} {z : closedBall (0 : ℂ) 1} {t : ℝ}, t ∈ Ioo (-1 : ℝ) 1 →
      (D.slab i (z, t) ∈ R ↔ z ∈ D.sectionSet 0 i) := by
    intro i z t ht
    refine ⟨?_, fun hz => Or.inl (mem_iUnion.2 ⟨i, (z, t), ⟨hz, Ioo_subset_Icc_self ht⟩, rfl⟩)⟩
    rintro (h | h)
    · obtain ⟨j, ⟨y, s⟩, ⟨hy, -⟩, he⟩ := mem_iUnion.1 h
      obtain rfl : j = i := by
        by_contra hji
        exact disjoint_left.1 (D.disjoint_range hji) ⟨_, he⟩ ⟨_, rfl⟩
      obtain rfl : y = z := (Prod.mk.inj ((D.isOpenEmbedding_slab j).injective he)).1
      exact hy
    · obtain ⟨Φ, hΦ, h⟩ := mem_iUnion₂.1 h
      exact absurd ⟨_, ht, rfl⟩ (B.block_subset hΦ h i)
  refine Subset.antisymm (fun x hx => ?_) (union_subset ?_ ?_)
  · have hxR : x ∈ R := hRc.frontier_subset hx
    have hint : x ∉ interior R := hx.2
    by_contra hno
    simp only [mem_union, mem_iUnion, mem_range, mem_image, not_or, not_exists, not_and] at hno
    obtain ⟨hwall, hchord⟩ := hno
    refine hint (mem_interior_iff_mem_nhds.2 ?_)
    by_cases hside : ∃ i z t, t ∈ Icc (-1 : ℝ) 1 ∧ D.slab i (z, t) = x
    · obtain ⟨i, z, t, ht, rfl⟩ := hside
      have hz : z ∈ D.sectionSet 0 i := by
        rcases ht.1.lt_or_eq with h1 | rfl
        · rcases ht.2.lt_or_eq with h2 | rfl
          · exact (hopen ⟨h1, h2⟩).1 hxR
          · exact (side_mem_realisation_iff (b := true) B).1 (by simpa [side, height] using hxR)
        · exact (side_mem_realisation_iff (b := false) B).1 (by simpa [side, height] using hxR)
      have hzi : z ∈ interior (D.sectionSet 0 i) := by
        by_contra hzi
        obtain ⟨q, hq, hzq⟩ := hfr i true z ⟨subset_closure hz, hzi⟩
        exact hchord q (z, t) ⟨hzq, ht⟩ (by rw [congrArg Prod.fst hq])
      -- the slab over the inside of the section
      have hO : D.slab i '' (interior (D.sectionSet 0 i) ×ˢ univ) ∈ 𝓝 (D.slab i (z, t)) :=
        ((D.isOpenEmbedding_slab i).isOpenMap _ (isOpen_interior.prod isOpen_univ)).mem_nhds
          (mem_image_of_mem _ ⟨hzi, mem_univ t⟩)
      have hball : ∀ᶠ y in 𝓝 (D.slab i (z, t)), y ∈ D.cut → y ∈ R := by
        by_cases hc : D.slab i (z, t) ∈ D.cut
        · obtain ⟨b, rfl⟩ := exists_eq_height ht ((slab_mem_cut_iff i _).1 hc)
          obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.1 hz
          have hΦ : D.cellFaces b V ∈ D.regions := ⟨(i, b), V, hV, rfl⟩
          have hxB : D.slab i (z, height b) ∈ B.block (D.cellFaces b V) :=
            (B.side_mem_block_iff hΦ i b z).2 ⟨(i, b), V, z, hV, rfl, hzV, rfl⟩
          have := mem_nhdsWithin_iff_eventually.1
            (B.block_mem_nhdsWithin hΦ _ hxB fun q a h => hwall q a h.symm)
          filter_upwards [this] with y hy hyc using Or.inr (mem_iUnion₂.2 ⟨_, hΦ, hy hyc⟩)
        · filter_upwards [isClosed_cut.isOpen_compl.mem_nhds hc] with y hy hyc
          exact absurd hyc hy
      filter_upwards [hO, hball] with y hyO hy
      obtain ⟨⟨z', s⟩, ⟨hz', -⟩, rfl⟩ := hyO
      by_cases hs : s ∈ Ioo (-1 : ℝ) 1
      · exact (hopen hs).2 (interior_subset hz')
      · exact hy ((slab_mem_cut_iff i _).2 hs)
    · push Not at hside
      rcases hxR with h | h
      · obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := mem_iUnion.1 h
        exact absurd rfl (hside i z t ht)
      obtain ⟨Φ, hΦ, h⟩ := mem_iUnion₂.1 h
      have hnot : x ∈ (⋃ i, D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1))ᶜ := fun h' => by
        obtain ⟨i, ⟨z, t⟩, ⟨-, ht⟩, he⟩ := mem_iUnion.1 h'
        exact hside i z t ht he
      have hcl : IsClosed (⋃ i, D.slab i '' (univ ×ˢ Icc (-1 : ℝ) 1)) :=
        isClosed_iUnion_of_finite fun i =>
          ((isCompact_univ.prod isCompact_Icc).image (D.isOpenEmbedding_slab i).continuous).isClosed
      have hcut : D.cut ∈ 𝓝 x := by
        refine mem_of_superset (hcl.isOpen_compl.mem_nhds hnot) fun y hy i ⟨p, hp, he⟩ => hy ?_
        exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, Ioo_subset_Icc_self hp⟩, he⟩
      have := B.block_mem_nhdsWithin hΦ x h fun q a he => hwall q a he.symm
      rw [nhdsWithin_eq_nhds.2 hcut] at this
      exact mem_of_superset this (subset_union_of_subset_right (subset_biUnion_of_mem hΦ) _)
  · refine iUnion_subset fun q => ?_
    rintro _ ⟨a, rfl⟩
    have hΦ : D.gapRegion q ∈ D.regions := ⟨q.1.1, q.1.2.1, q.2.1, rfl⟩
    refine ⟨subset_closure (Or.inr (mem_iUnion₂.2
      ⟨_, hΦ, (B.wall_mem_block_iff hΦ q _).2 ⟨rfl, le_rfl⟩⟩)), fun hint => ?_⟩
    have hc : Continuous fun t : ℝ => W.wall q (a, t) :=
      (W.isEmbedding_wall q).continuous.comp (continuous_const.prodMk continuous_id)
    obtain ⟨ε, hε, hR⟩ := Metric.mem_nhds_iff.1
      (hc.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hint))
    have hmem : W.wall q (a, ε / 2) ∈ R := hR (by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos (half_pos hε)]
      exact half_lt_self hε)
    have hblock : ∀ Φ ∈ D.regions, W.wall q (a, ε / 2) ∉ B.block Φ := fun Φ hΦ h =>
      (half_pos hε).not_ge ((B.wall_mem_block_iff hΦ q _).1 h).2
    rcases hmem with h | h
    · obtain ⟨i, ⟨z, t⟩, ⟨hz, ht⟩, he⟩ := mem_iUnion.1 h
      have hcut : D.slab i (z, t) ∈ D.cut :=
        he ▸ connectedComponentIn_subset _ _ (W.range_wall_subset q (mem_range_self _))
      obtain ⟨b, rfl⟩ := exists_eq_height ht ((slab_mem_cut_iff i _).1 hcut)
      obtain ⟨V, hV, hzV⟩ := mem_iUnion₂.1 hz
      have hΦ' : D.cellFaces b V ∈ D.regions := ⟨(i, b), V, hV, rfl⟩
      exact hblock _ hΦ' (he ▸ (B.side_mem_block_iff hΦ' i b z).2 ⟨(i, b), V, z, hV, rfl, hzV, rfl⟩)
    · obtain ⟨Φ, hΦ, h⟩ := mem_iUnion₂.1 h
      exact hblock Φ hΦ h
  · refine iUnion_subset fun q => ?_
    rintro _ ⟨⟨z, t⟩, ⟨⟨u, rfl⟩, ht⟩, rfl⟩
    have hf : Continuous fun t : ℝ => D.slab q.1.1.1 (D.gapPoint q 0 u, t) :=
      (D.isOpenEmbedding_slab _).continuous.comp (continuous_const.prodMk continuous_id)
    refine (isClosed_frontier.preimage hf).closure_subset_iff.2 (fun s hs => ?_)
      (show t ∈ closure (Ioo (-1 : ℝ) 1) by rwa [closure_Ioo (by norm_num)])
    refine ⟨subset_closure ((hopen hs).2 (isClosed_sectionSet.frontier_subset (hsec q u))),
      fun hint => (hsec q u).2 (mem_interior_iff_mem_nhds.2 ?_)⟩
    have hg : Continuous fun z => D.slab q.1.1.1 (z, s) :=
      (D.isOpenEmbedding_slab _).continuous.comp (continuous_id.prodMk continuous_const)
    filter_upwards [hg.continuousAt.preimage_mem_nhds (mem_interior_iff_mem_nhds.1 hint)]
      with z hz using (hopen hs).1 hz

end SkeinStructure.Guts.DiscSystem

end
