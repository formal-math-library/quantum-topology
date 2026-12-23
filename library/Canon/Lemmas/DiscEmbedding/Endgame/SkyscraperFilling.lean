/-
A skyscraper tree fills the design of the handle.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.SkyscraperGaps

/-!
# A skyscraper tree fills the design of the handle

The regions and gaps of the stages of a skyscraper tree have their frontiers on the rims of the
holes and enter a region only next to its piece. So they are the finite stages of the endgame,
and the design of the handle is filled.

## Main definitions

* `DiscEmbedding.SkyscraperTree.fillingStages`: the stages of a tree.

## Main results

* `DiscEmbedding.SkyscraperTree.exists_designFilling`: a tree fills the design.
-/

open Set Metric Filter Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus)

attribute [local instance] LevelTori.finite

theorem levelAt_first {y : List Bool} (h : y = List.replicate y.length false) (u : List Bool) :
    levelAt (y ++ u) 0 = levelAt u 0 := by
  rw [h]
  exact sheetRadius_strictMono.injective (bottomRadius_replicate_false u _)

theorem levelAt_last {y : List Bool} (h : y = List.replicate y.length true) (u : List Bool) :
    levelAt (y ++ u) 1 = levelAt u 1 := by
  rw [h]
  exact sheetRadius_strictMono.injective (topRadius_replicate_true u _)

theorem levelAt_false_one (v : List Bool) : levelAt (false :: v) 1 = levelAt v (1 / 3) := by
  simp [levelAt]

theorem levelAt_true_zero (v : List Bool) : levelAt (true :: v) 0 = levelAt v (2 / 3) := by
  simp [levelAt]

theorem topRadius_false_eq (v : List Bool) :
    topRadius (false :: v) = sheetRadius (levelAt v (1 / 3)) := by
  rw [topRadius, levelAt_false_one]

theorem bottomRadius_true_eq (v : List Bool) :
    bottomRadius (true :: v) = sheetRadius (levelAt v (2 / 3)) := by
  rw [bottomRadius, levelAt_true_zero]

theorem bottomRadius_replicate_false_nil (n : ℕ) :
    bottomRadius (List.replicate n false) = 1 / 4 := by
  have h := bottomRadius_replicate_false [] n
  rw [List.append_nil] at h
  rw [h]
  simp [bottomRadius, sheetRadius, levelAt]

variable {T : LevelTori ℂ (SolidTorus ℂ)}

/-- A level over a torus at the middle third of its word is in the hole. -/
theorem mem_levelHole_of_torus {v : List Bool} {i : T.Index v} {x : SolidTorus ℂ × unitInterval}
    (hx : x.1 ∈ T.torus v i)
    (hs : (x.2 : ℝ) ∈ Icc (levelAt v (1 / 3)) (levelAt v (2 / 3))) :
    x ∈ T.levelHole ⟨v, i⟩ := by
  obtain ⟨q, hq, hqe⟩ := hx
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
    (continuous_levelAt v).continuousOn hs
  exact ⟨(q, t), Or.inl ⟨hq, ht⟩, Prod.ext hqe hts⟩

/-- A piece meets the holes over its torus at an end of an interval of levels inside its own. -/
theorem piece_inter_worldHole {w v : List Bool} {j : T.Index w} {i : T.Index v} {y : SolidTorus ℂ}
    (hy : y ∈ T.openTorus w j) (hy' : y ∈ T.torus v i) {e : List Bool} {t : ℝ}
    (ht : t = 0 ∨ t = 1) (hs : levelAt e t ∈ levelInterval w)
    (hs' : levelAt e t ∈ Icc (levelAt v (1 / 3)) (levelAt v (2 / 3))) :
    (polar '' T.piece w j ∩ worldHole T (some (some ⟨v, i⟩))).Nonempty := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  let s : unitInterval := ⟨levelAt e t, levelAt_mem_Icc e htI⟩
  exact ⟨polar (y, s), ⟨_, ⟨T.endpoint_mem_design y e ht rfl, hy, hs⟩, rfl⟩,
    _, mem_levelHole_of_torus (x := (y, s)) hy' hs', rfl⟩

namespace SkyscraperTree

variable (S : SkyscraperTree T)

/-- A point over a cell at the middle third of its word is in the hole. -/
theorem mem_worldHole_of_cell {v : List Bool} {i : T.Index v} {z : ℂ × ℂ} (hz : z ∈ S.cell v i)
    (h1 : sheetRadius (levelAt v (1 / 3)) ≤ ‖z.2‖) (h2 : ‖z.2‖ ≤ sheetRadius (levelAt v (2 / 3))) :
    z ∈ worldHole T (some (some ⟨v, i⟩)) := by
  have hl := levelAt_mem_Icc v (t := 1 / 3) (by norm_num)
  have hu := levelAt_mem_Icc v (t := 2 / 3) (by norm_num)
  obtain ⟨x, rfl⟩ := mem_range_polar ((S.norm_fst_lt hz).le.trans (by norm_num))
    (by rw [sheetRadius] at h1; linarith [hl.1]) (by rw [sheetRadius] at h2; linarith [hu.2])
  rw [norm_polar_snd_eq] at h1 h2
  have hs : (x.2 : ℝ) ∈ Icc (levelAt v (1 / 3)) (levelAt v (2 / 3)) :=
    ⟨sheetRadius_strictMono.le_iff_le.1 h1, sheetRadius_strictMono.le_iff_le.1 h2⟩
  have hsI : (x.2 : ℝ) ∈ levelInterval v :=
    ⟨((levelAt_strictMono v).monotone (by norm_num)).trans hs.1,
      hs.2.trans ((levelAt_strictMono v).monotone (by norm_num))⟩
  exact ⟨x, mem_levelHole_of_torus ((S.cell_level v i x hsI).1 hz) hs, rfl⟩

/-- A cell inside another gives a torus inside another. -/
theorem openTorus_subset_torus_of_cell {w v : List Bool} {j : T.Index w} {i : T.Index v}
    (hwv : levelInterval w ⊆ levelInterval v) (hc : S.cell w j ⊆ S.cell v i) :
    T.openTorus w j ⊆ T.torus v i := by
  intro y hy
  let s : unitInterval := ⟨levelAt w 0, levelAt_mem_Icc w (by norm_num)⟩
  have hs : (s : ℝ) ∈ levelInterval w := mem_levelInterval (by norm_num)
  exact (S.cell_level v i (y, s) (hwv hs)).1
    (hc (S.openCell_subset w j ((S.openCell_level w j (y, s) hs).2 hy)))

theorem exists_region_branch {v y u : List Bool} {x : Bool} (hv : v = y ++ x :: u)
    (i : T.Index v) : ∃ i' : T.Index (x :: u), S.region v i ⊆ S.region (x :: u) i' := by
  subst hv
  obtain ⟨i', -, h⟩ := S.exists_region_append y (x :: u) i
  exact ⟨i', h⟩

/-- The pieces of a stage go to its regions. -/
theorem mapsTo_handlePiece (n : ℕ) (k : T.StageIndex n) :
    MapsTo S.toFun (handlePiece T k \ handleEnds T) (S.region k.1.1 k.2) := by
  obtain ⟨⟨w, hw⟩, i⟩ := k
  rintro _ ⟨⟨x, ⟨hxd, hxi, hxs⟩, rfl⟩, hne⟩
  have hzc : polar x ∈ S.openCell w i := (S.openCell_level w i x hxs).2 hxi
  rcases S.design_cases ⟨polar_mem_handleDesign hxd, hne⟩ with ⟨v, hv⟩ | ⟨hl, -, -⟩ | ⟨hb, -⟩
  · rw [S.toFun_eq hv]
    rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, z, b, rfl, rfl⟩
    · exact absurd hzc (S.notMem_openCell hv.1 i)
    · exact S.emb_mem_append y w hy i ⟨S.openCell_subset _ _ hzc, hv.1⟩
    · obtain ⟨j, hj, -⟩ := S.exists_cell_append y hy v i
      exact absurd (hj (S.openCell_subset _ _ hzc)) (S.notMem_openCell hv.1 j)
    · have h1 := S.norm_snd_le_of_mem_dom hv.1
      have h2 : bottomRadius _ ≤ ‖(polar x).2‖ := hv.2
      rw [norm_polar_snd_eq] at h1 h2
      exact absurd hxs (disjoint_left.1 (disjoint_levelInterval_branch u y z b)
        ⟨sheetRadius_strictMono.le_iff_le.1 h2, sheetRadius_strictMono.le_iff_le.1 h1⟩)
  · have h := mem_ball_zero_iff.1 hl.1.2
    rw [norm_polar_snd] at h
    simp [bottomRadius, sheetRadius, levelAt] at h
    linarith [x.2.2.1]
  · rw [norm_polar_snd] at hb
    linarith [x.2.2.2]

/-- A point of the design off the ends leaves the regions at some stage. -/
theorem exists_notMem_stageRegion {z : ℂ × ℂ} (hz : z ∈ handleDesign T \ handleEnds T) :
    ∃ n, ∀ k : T.StageIndex (n + 1), S.toFun z ∉ S.region k.1.1 k.2 := by
  rcases S.design_cases hz with ⟨w, hw⟩ | ⟨hl, -, he⟩ | ⟨hb, he⟩
  · refine ⟨w.length, fun ⟨⟨W, hW⟩, j⟩ hmem => ?_⟩
    rw [S.toFun_eq hw] at hmem
    rcases word_cases w W with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, a, b, x, rfl, rfl⟩
    · omega
    · simp only [List.length_append] at hW
      omega
    · exact disjoint_left.1 (S.disjoint_region_append hy j) hmem ⟨z, hw.1, rfl⟩
    · obtain ⟨j', hj'⟩ := S.exists_region_branch
        (v := b ++ [!x] ++ u) (y := b) (x := !x) (u := u) (List.append_assoc _ _ _) j
      have hm := hj' hmem
      rw [List.append_assoc, List.singleton_append] at hw hm
      cases x
      · rcases S.emb_mem_sheet_or_region a _ hw.1 with h | ⟨i, h⟩
        · exact disjoint_left.1 ((S.disjoint_above u j').mono_right subset_union_right) hm h
        · exact disjoint_left.1 (S.disjoint_sibling u i j') h hm
      · obtain ⟨i, -, hi⟩ := S.region_below u j'
        obtain ⟨q, hq, hqe⟩ := hi hm
        have h := S.below_subset_below_append a _ ⟨q, hq.1, hqe⟩
        exact S.notMem_below_of_band hw 0 (by simpa using h)
  · refine ⟨0, fun ⟨⟨W, hW⟩, j⟩ hmem => ?_⟩
    have hne : W ≠ [] := fun h => by simp [h] at hW
    have key : ∀ W' : List Bool, W' = W ++ [] → ∀ j : T.Index W', S.toFun z ∉ S.region W' j := by
      rintro _ rfl j h
      refine disjoint_left.1 (S.disjoint_region_append hne j) h
        ⟨z, S.lowDom_subset_dom _ hl, ?_⟩
      rw [he]
      exact S.emb_nil (S.lowDom_subset_dom _ hl)
    exact key W (List.append_nil W).symm j hmem
  · refine ⟨0, fun ⟨⟨W, hW⟩, j⟩ hmem => ?_⟩
    have hne : W ≠ [] := fun h => by simp [h] at hW
    rw [he] at hmem
    linarith [mem_closedBall_zero_iff.1 (S.region_subset_handle hne j hmem).2]

/-- A limit of a gap outside the gap and the regions is on the rim of its hole. -/
theorem frontier_stageGap (n : ℕ) (k : HoleIndex T) :
    frontier (S.stageGap n k) ⊆
      S.toFun '' ((worldHole T k ∩ handleDesign T) \ handleEnds T) ∪ S.stageRegions n := by
  intro p hp
  rw [(S.isOpen_stageGap n k).frontier_eq] at hp
  obtain ⟨hcl, hnk⟩ := hp
  by_cases hr : p ∈ S.stageRegions n
  · exact Or.inr hr
  rcases S.stageGap_cover n hr with ⟨z, hz, rfl⟩ | ⟨l, hl⟩
  swap
  · rcases eq_or_ne l k with rfl | hne
    · exact absurd hl hnk
    · exact absurd hcl (disjoint_left.1
        ((S.disjoint_stageGap n hne).closure_right (S.isOpen_stageGap n l)) hl)
  refine Or.inl ⟨z, ⟨⟨?_, hz.1⟩, hz.2⟩, rfl⟩
  have heq : ∀ {w : List Bool} {q : ℂ × ℂ}, q ∈ S.band w → S.emb w q = S.toFun z → q = z :=
    fun {w q} hq he => S.injOn_toFun (S.band_subset w hq) hz ((S.toFun_eq hq).trans he)
  rcases k with _ | _ | ⟨v, i⟩
  · have hH : S.toFun z ∈ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 1 :=
      by_contra fun h => hnk ⟨h, hr⟩
    have hcl' : S.toFun z ∈ (bigHandle)ᶜ := (isOpen_ball.prod isOpen_ball).isClosed_compl
      |>.closure_subset_iff.2 (sdiff_subset.trans (compl_subset_compl.2
        (prod_mono ball_subset_closedBall ball_subset_closedBall))) hcl
    have h : 1 / 2 ≤ ‖(S.toFun z).1‖ ∨ 3 / 4 ≤ ‖(S.toFun z).2‖ := by
      by_contra h
      push Not at h
      exact hcl' ⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 (by linarith)⟩
    obtain ⟨hd, he⟩ := S.mem_design_of_outer (mem_closedBall_zero_iff.1 hH.1)
      (mem_closedBall_zero_iff.1 hH.2) h
    rw [S.injOn_toFun hd hz he] at hcl'
    exact hcl'
  · set u := List.replicate (n + 1) false with hu
    set C : Set (ℂ × ℂ) :=
      (closedBall 0 (1 / 2) ×ˢ closedBall 0 (1 / 4)) \ ⋃ j, S.openCell u j with hC
    have hb : bottomRadius u = 1 / 4 := bottomRadius_replicate_false_nil _
    have hCd : C ⊆ S.dom u := sdiff_subset_sdiff_left (prod_mono
      (closedBall_subset_closedBall (by norm_num))
      (closedBall_subset_closedBall (by linarith [bottomRadius_lt_topRadius u])))
    have hCc : IsCompact C := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff
      (isOpen_iUnion (S.isOpen_openCell u))
    have hsub : S.stageGap n (some none) ⊆ S.emb u '' C := by
      refine sdiff_subset.trans (image_mono ?_)
      rintro q ⟨hq, hqa⟩
      refine ⟨⟨ball_subset_closedBall hqa.1, ?_⟩, fun h => hq.2 ?_⟩
      · rw [← hb]
        exact ball_subset_closedBall hq.1.2
      · exact iUnion_mono (S.openCell_subset u) h
    obtain ⟨q, hq, he⟩ := (hCc.image_of_continuousOn ((S.continuousOn_emb u).mono hCd))
      |>.isClosed.closure_subset_iff.2 hsub hcl
    have hq1 := mem_closedBall_zero_iff.1 hq.1.1
    have hq2 := mem_closedBall_zero_iff.1 hq.1.2
    rcases hq2.eq_or_lt with hq2' | hq2'
    · rw [← heq ⟨hCd hq, (hb.trans hq2'.symm).le⟩ he]
      exact hq.1
    by_cases hc : ∃ j, q ∈ S.cell u j
    · obtain ⟨j, hj⟩ := hc
      exact absurd (S.mem_stageRegions (by simp [hu]) (S.emb_mem_region (hCd hq) hj))
        (he ▸ hr)
    rcases hq1.eq_or_lt with hq1' | hq1'
    · obtain ⟨hd, hd'⟩ := S.mem_design_of_outer (z := q) (by linarith) (by linarith)
        (Or.inl hq1'.ge)
      have : q = z := S.injOn_toFun hd hz
        (by rw [hd', ← he, S.emb_eq_self (hCd hq) (Or.inl hq1'.ge)])
      rw [← this]
      exact hq.1
    · refine absurd ⟨⟨q, ⟨⟨⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 ?_⟩,
        fun h => hc (mem_iUnion.1 h)⟩, ⟨mem_ball_zero_iff.2 hq1', mem_univ _⟩⟩, he⟩, hr⟩ hnk
      linarith
  · obtain ⟨p, hp⟩ := closure_nonempty_iff.1 ⟨_, hcl⟩
    have hv := (S.mem_stageGap hp).1
    set u := upperEdge n v with hu
    set l := lowerEdge n v with hl
    have hub : bottomRadius u = sheetRadius (levelAt v (2 / 3)) :=
      (bottomRadius_upperEdge n v).trans (bottomRadius_true_eq v)
    have hlt : topRadius l = sheetRadius (levelAt v (1 / 3)) :=
      (topRadius_lowerEdge n v).trans (topRadius_false_eq v)
    have hlu : topRadius l < bottomRadius u := by
      rw [hu, hl, topRadius_lowerEdge, bottomRadius_upperEdge]
      exact topRadius_false_lt_bottomRadius_true v
    have hmid : sheetRadius (levelAt v (1 / 3)) ≤ sheetRadius (levelAt v (2 / 3)) :=
      (hlt ▸ hub ▸ hlu).le
    set C : Set (ℂ × ℂ) :=
      ((closedBall 0 2 ×ˢ closedBall 0 (bottomRadius u)) \ ⋃ j, S.openCell u j) ∩ S.cell v i
      with hC
    have hCd : C ⊆ S.dom u := inter_subset_left.trans (sdiff_subset_sdiff_left
      (prod_mono subset_rfl (closedBall_subset_closedBall (bottomRadius_lt_topRadius u).le)))
    have hCc : IsCompact C := (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).diff
      (isOpen_iUnion (S.isOpen_openCell u))).inter_right (S.isClosed_cell v i)
    have hsub : S.stageGap n (some (some ⟨v, i⟩)) ⊆
        S.emb u '' C ∩ (interior (S.sheet l))ᶜ := fun p hp => by
      obtain ⟨-, ⟨q, ⟨hq, hqi⟩, rfl⟩, hs, -⟩ := S.mem_stageGap hp
      exact ⟨⟨q, ⟨⟨⟨ball_subset_closedBall hq.1.1, ball_subset_closedBall hq.1.2⟩,
        fun h => hq.2 (iUnion_mono (S.openCell_subset u) h)⟩, S.openCell_subset v i hqi⟩, rfl⟩,
        fun h => hs (interior_subset h)⟩
    obtain ⟨⟨q, hq, he⟩, hint⟩ := ((hCc.image_of_continuousOn
      ((S.continuousOn_emb u).mono hCd)).isClosed.inter isOpen_interior.isClosed_compl)
      |>.closure_subset_iff.2 hsub hcl
    have hqd := hCd hq
    rcases (mem_closedBall_zero_iff.1 hq.1.1.2).eq_or_lt with hq2 | hq2
    · rw [← heq ⟨hqd, hq2.ge⟩ he]
      exact S.mem_worldHole_of_cell hq.2 (by rw [hq2, hub]; exact hmid) (hq2.trans hub).le
    by_cases hc : ∃ j, q ∈ S.cell u j
    · obtain ⟨j, hj⟩ := hc
      exact absurd (S.mem_stageRegions (length_upperEdge hv) (S.emb_mem_region hqd hj))
        (he ▸ hr)
    have hq1 : ‖q.1‖ < 1 / 2 := S.norm_fst_lt hq.2
    have hqo : q ∈ S.openLow u :=
      ⟨⟨mem_ball_zero_iff.2 (by linarith), mem_ball_zero_iff.2 hq2⟩,
        fun h => hc (mem_iUnion.1 h)⟩
    have hqR : S.toFun z ∈ S.region v i := by
      rw [← he]
      have h := S.emb_mem_append (List.replicate (n - v.length) false ++ [true]) v (by simp) i
        ⟨hq.2, by simpa [hu, upperEdge] using hqd⟩
      simpa [hu, upperEdge] using h
    by_cases hs : S.toFun z ∈ S.sheet l
    · obtain ⟨q₀, hq₀, he₀⟩ := hs
      have hq₀2 : ‖q₀.2‖ = topRadius l := by
        by_contra hne
        have hlt' := lt_of_le_of_ne (S.norm_snd_le_of_mem_dom hq₀) hne
        by_cases hc₀ : ∃ j, q₀ ∈ S.cell l j
        · obtain ⟨j, hj⟩ := hc₀
          exact absurd (S.mem_stageRegions (length_lowerEdge hv) (S.emb_mem_region hq₀ hj))
            (he₀ ▸ hr)
        rcases (mem_closedBall_zero_iff.1 hq₀.1.1).eq_or_lt with h2 | h2
        · have hd : q₀ ∈ S.dom u := by
            refine ⟨⟨hq₀.1.1, mem_closedBall_zero_iff.2 ?_⟩, fun h => ?_⟩
            · linarith [bottomRadius_lt_topRadius u]
            · obtain ⟨j, hj⟩ := mem_iUnion.1 h
              linarith [S.norm_fst_lt (S.openCell_subset u j hj)]
          have : q₀ = q := S.injOn_emb u hd hqd (by
            rw [he, ← he₀, S.emb_eq_self hd (Or.inl (by linarith)),
              S.emb_eq_self hq₀ (Or.inl (by linarith))])
          rw [this] at h2
          linarith
        · set O : Set (ℂ × ℂ) := (ball 0 2 ×ˢ ball 0 (topRadius l)) \ ⋃ j, S.cell l j
          have hO : O ⊆ S.dom l := fun a ha => ⟨⟨ball_subset_closedBall ha.1.1,
            ball_subset_closedBall ha.1.2⟩, fun h => ha.2 (iUnion_mono (S.openCell_subset l) h)⟩
          have hopen : IsOpen (S.emb l '' O) := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
            ((isOpen_ball.prod isOpen_ball).sdiff (isClosed_iUnion_of_finite (S.isClosed_cell l)))
            ((S.continuousOn_emb l).mono hO) ((S.injOn_emb l).mono hO)
          refine hint (interior_maximal (image_mono hO) hopen ⟨q₀, ?_, he₀⟩)
          exact ⟨⟨mem_ball_zero_iff.2 h2, mem_ball_zero_iff.2 hlt'⟩,
            fun h => hc₀ (mem_iUnion.1 h)⟩
      rw [← heq ⟨hq₀, (bottomRadius_lt_topRadius l).le.trans_eq hq₀2.symm⟩ he₀]
      refine S.mem_worldHole_of_cell ?_ (hq₀2.trans hlt).ge ((hq₀2.trans hlt).le.trans hmid)
      by_cases hd : q₀ ∈ S.dom v
      · have h1 : ‖q₀.2‖ ≤ topRadius u := by linarith [bottomRadius_lt_topRadius u]
        have hdu : q₀ ∈ S.dom u := by
          have := S.mem_dom_append (y := List.replicate (n - v.length) false ++ [true]) hd
            (by simpa [hu, upperEdge] using h1)
          simpa [hu, upperEdge] using this
        have e1 := S.emb_append (List.replicate (n - v.length) false ++ [true]) v hd
          (by simpa [hu, upperEdge] using h1)
        have e2 := S.emb_append (List.replicate (n - v.length) true ++ [false]) v hd
          (by simpa [hl, lowerEdge] using hq₀2.le)
        simp only [List.append_assoc, List.singleton_append] at e1 e2
        have : q₀ = q := S.injOn_emb u hdu hqd
          (by rw [he, ← he₀, hu, hl, upperEdge, lowerEdge, e1, e2])
        exact this ▸ hq.2
      · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 fun h => hd ⟨⟨hq₀.1.1,
          mem_closedBall_zero_iff.2 ((S.norm_snd_le_of_mem_dom hq₀).trans
            ((topRadius_lowerEdge n v).trans_le (topRadius_cons_le false v)))⟩, h⟩)
        have hj' : S.toFun z ∈ S.region v j := by
          rw [← he₀]
          have h := S.emb_mem_append (List.replicate (n - v.length) true ++ [false]) v (by simp) j
            ⟨S.openCell_subset _ _ hj, by simpa [hl, lowerEdge] using hq₀⟩
          simpa [hl, lowerEdge] using h
        obtain rfl : j = i := by_contra fun h =>
          disjoint_left.1 (S.disjoint_region v h) hj' hqR
        exact S.openCell_subset _ _ hj
    · by_cases hqi : q ∈ S.openCell v i
      · exact absurd (he ▸ S.mem_stageGap_of hv hqo hqi (by rwa [he]) (by rwa [he])) hnk
      have hqv : q ∈ S.dom v := by
        refine ⟨⟨hq.1.1.1, mem_closedBall_zero_iff.2 ?_⟩, fun h => ?_⟩
        · rw [bottomRadius_upperEdge] at hq2
          linarith [bottomRadius_lt_topRadius (true :: v), topRadius_cons_true v]
        · obtain ⟨j, hj⟩ := mem_iUnion.1 h
          obtain rfl : j = i := by_contra fun h' =>
            disjoint_left.1 (S.disjoint_cell v h') (S.openCell_subset _ _ hj) hq.2
          exact hqi hj
      have e1 := S.emb_append (List.replicate (n - v.length) false ++ [true]) v hqv
        (by simpa [hu, upperEdge] using S.norm_snd_le_of_mem_dom hqd)
      simp only [List.append_assoc, List.singleton_append] at e1
      have he' : S.emb v q = S.toFun z := by rw [← he, hu, upperEdge, e1]
      rcases le_or_gt ‖q.2‖ (topRadius l) with hle | hgt
      · have hd := S.mem_dom_append (y := List.replicate (n - v.length) true ++ [false]) hqv
          (by simpa [hl, lowerEdge] using hle)
        have e2 := S.emb_append (List.replicate (n - v.length) true ++ [false]) v hqv
          (by simpa [hl, lowerEdge] using hle)
        simp only [List.append_assoc, List.singleton_append] at e2 hd
        exact absurd ⟨q, hd, e2.trans he'⟩ hs
      · have hbv : bottomRadius v ≤ ‖q.2‖ := by
          linarith [bottomRadius_cons_false v, bottomRadius_lt_topRadius (false :: v),
            topRadius_lowerEdge n v]
        rw [← heq ⟨hqv, hbv⟩ he']
        exact S.mem_worldHole_of_cell hq.2 (hlt ▸ hgt.le) (hub ▸ hq2.le)

/-- A gap enters a region only next to the piece below the region. -/
theorem stageGap_meets (n : ℕ) (l : T.StageIndex (n + 1)) (m : ℕ) (k : HoleIndex T)
    (h : (S.stageGap m k ∩ S.region l.1.1 l.2).Nonempty) :
    (handlePiece T l ∩ worldHole T k).Nonempty := by
  obtain ⟨⟨w, hw⟩, j⟩ := l
  obtain ⟨p, hp, hpr⟩ := h
  have hne : w ≠ [] := fun h => by simp [h] at hw
  change p ∈ S.region w j at hpr
  change (polar '' T.piece w j ∩ _).Nonempty
  rcases k with _ | _ | ⟨v, i⟩
  · exact absurd ⟨(S.region_subset_handle hne j hpr).1, closedBall_subset_closedBall
      (by norm_num) (S.region_subset_handle hne j hpr).2⟩ hp.1
  · rcases exists_replicate_or false w with h | ⟨a, k, h⟩
    · obtain ⟨y, hy⟩ := T.openTorus_nonempty w j
      let s : unitInterval := ⟨levelAt w 0, levelAt_mem_Icc w (by norm_num)⟩
      refine ⟨polar (y, s), ⟨_, ⟨T.endpoint_mem_design y w (Or.inl rfl) rfl, hy,
        mem_levelInterval (by norm_num)⟩, rfl⟩, mem_closedBall_zero_iff.2
          (S.norm_fst_openTorus hy).le, mem_closedBall_zero_iff.2 ?_⟩
      rw [norm_polar_snd_eq]
      show bottomRadius w ≤ 1 / 4
      rw [h]
      exact (bottomRadius_replicate_false_nil _).le
    · have key : ∀ w' : List Bool, w' = a ++ true :: (List.replicate k false ++ []) →
          ∀ j : T.Index w', p ∉ S.region w' j := by
        rintro _ rfl j hj
        refine disjoint_left.1 (S.disjoint_region_below a [] k (m + 1) j) hj ?_
        rw [List.append_nil]
        exact S.stageGap_some_none_subset m hp
      exact absurd hpr (key w (by rw [List.append_nil]; exact h) j)
  obtain ⟨hv, ⟨q, ⟨hq, hqi⟩, hqe⟩, hns, hnr⟩ := S.mem_stageGap hp
  have hpb := S.stageGap_subset_below m v i hp
  have hpv : p ∈ S.region v i := by
    rw [← hqe]
    have h := S.emb_mem_append (List.replicate (m - v.length) false ++ [true]) v (by simp) i
      ⟨S.openCell_subset _ _ hqi,
        by simpa [upperEdge] using S.lowDom_subset_dom _ (S.openLow_subset _ hq)⟩
    simpa [upperEdge] using h
  have hsame : ∀ {u : List Bool} {a b : T.Index u}, p ∈ S.region u a → p ∈ S.region u b → a = b :=
    fun {u a b} ha hb => by_contra fun h => disjoint_left.1 (S.disjoint_region u h) ha hb
  have hmid : ∀ v : List Bool, levelAt v (1 / 3) ≤ levelAt v (2 / 3) := fun v =>
    (levelAt_strictMono v).monotone (by norm_num)
  rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, a, b, x, rfl, rfl⟩
  · obtain rfl := hsame hpv hpr
    obtain ⟨y, hy⟩ := T.openTorus_nonempty v i
    refine piece_inter_worldHole hy (T.openTorus_subset_torus v i hy) (e := false :: v)
      (Or.inr rfl) ?_ ?_ <;> rw [levelAt_false_one]
    · exact mem_levelInterval (by norm_num)
    · exact ⟨le_rfl, hmid v⟩
  · obtain ⟨i', hc, hr⟩ := S.exists_region_append y w i
    obtain rfl := hsame (hr hpv) hpr
    obtain ⟨i'', hi''⟩ := T.exists_openTorus y hy w i
    obtain ⟨y₀, hy₀⟩ := T.openTorus_nonempty (y ++ w) i
    have h1 := S.openTorus_subset_torus_of_cell (levelInterval_append_subset y w) hc hy₀
    have h2 := hi'' (image_subset_range _ _ hy₀)
    obtain rfl : i'' = i' := by_contra fun h =>
      disjoint_left.1 (T.disjoint_torus w i'' i' h) (T.openTorus_subset_torus _ _ h2) h1
    refine piece_inter_worldHole h2 (T.openTorus_subset_torus _ _ hy₀)
      (e := false :: (y ++ w)) (Or.inr rfl) ?_ ?_ <;> rw [levelAt_false_one]
    · exact levelInterval_append_subset y w (mem_levelInterval (by norm_num))
    · exact ⟨le_rfl, hmid _⟩
  · obtain ⟨i', hc, hr⟩ := S.exists_region_append y v j
    obtain rfl := hsame hpv (hr hpr)
    obtain ⟨y₀, hy₀⟩ := T.openTorus_nonempty (y ++ v) j
    have hy₀' := S.openTorus_subset_torus_of_cell (levelInterval_append_subset y v) hc hy₀
    obtain ⟨y, x, rfl⟩ : ∃ y' x, y = y' ++ [x] := ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
    rcases exists_replicate_or (!x) y with h | ⟨a, k, h⟩
    · cases x
      · have e : levelAt (y ++ [false] ++ v) 1 = levelAt v (1 / 3) := by
          rw [List.append_assoc, levelAt_last h, List.singleton_append, levelAt_false_one]
        refine piece_inter_worldHole hy₀ hy₀' (e := y ++ [false] ++ v) (Or.inr rfl)
          (mem_levelInterval (by norm_num)) ?_
        rw [e]
        exact ⟨le_rfl, hmid v⟩
      · have e : levelAt (y ++ [true] ++ v) 0 = levelAt v (2 / 3) := by
          rw [List.append_assoc, levelAt_first h, List.singleton_append, levelAt_true_zero]
        refine piece_inter_worldHole hy₀ hy₀' (e := y ++ [true] ++ v) (Or.inl rfl)
          (mem_levelInterval (by norm_num)) ?_
        rw [e]
        exact ⟨hmid v, le_rfl⟩
    · cases x
      · have key : ∀ w' : List Bool,
            w' = a ++ false :: (List.replicate k true ++ false :: v) →
            ∀ j : T.Index w', p ∉ S.region w' j := by
          rintro _ rfl j hj
          rcases S.region_subset_of_lower a (false :: v) k (m - v.length) j hj with h | h
          · exact hns h
          · obtain ⟨i', hi'⟩ := mem_iUnion.1 h
            exact hnr (S.mem_stageRegions (length_lowerEdge hv) hi')
        exact absurd hpr (key _ (by simp [h]) j)
      · have key : ∀ w' : List Bool,
            w' = a ++ true :: (List.replicate k false ++ true :: v) →
            ∀ j : T.Index w', p ∉ S.region w' j := by
          rintro _ rfl j hj
          exact disjoint_left.1 (S.disjoint_region_below a (true :: v) k (m - v.length) j) hj hpb
        exact absurd hpr (key _ (by simp [h]) j)
  · obtain ⟨i', hi'⟩ := S.exists_region_branch (y := a) (x := x) (u := u)
      (List.append_assoc _ _ _) i
    obtain ⟨j', hj'⟩ := S.exists_region_branch (y := b) (x := !x) (u := u)
      (List.append_assoc _ _ _) j
    cases x
    · exact absurd (hj' hpr) (disjoint_left.1 (S.disjoint_sibling u i' j') (hi' hpv))
    · exact absurd (hi' hpv) (disjoint_left.1 (S.disjoint_sibling u j' i') (hj' hpr))

/-- The gaps of long words lie in regions. -/
theorem stageGap_inside (n : ℕ) :
    ∀ᶠ k in cofinite, ∀ m, ∃ l : T.StageIndex (n + 1),
      S.stageGap m k ⊆ S.region l.1.1 l.2 := by
  rw [eventually_cofinite]
  refine Set.Finite.subset ((((List.finite_length_le Bool n).biUnion fun v _ =>
    (Set.toFinite (univ : Set (T.Index v))).image
      fun i => (some (some ⟨v, i⟩) : HoleIndex T))).union
    (toFinite ({none, some none} : Set (HoleIndex T)))) ?_
  rintro (_ | _ | ⟨v, i⟩) hk
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  refine Or.inl (mem_iUnion₂.2 ⟨v, not_lt.1 fun (hv : n < v.length) => hk fun m => ?_,
    mem_image_of_mem _ (mem_univ i)⟩)
  obtain ⟨y, w, rfl, hw⟩ : ∃ y w : List Bool, v = y ++ w ∧ w.length = n + 1 :=
    ⟨_, _, (List.take_append_drop (v.length - (n + 1)) v).symm, by simp; omega⟩
  obtain ⟨l, -, hl⟩ := S.exists_region_append y w i
  refine ⟨⟨⟨w, hw⟩, l⟩, fun p hp => hl ?_⟩
  obtain ⟨-, ⟨q, ⟨hq, hqi⟩, rfl⟩, -⟩ := S.mem_stageGap hp
  have h := S.emb_mem_append (List.replicate (m - (y ++ w).length) false ++ [true]) (y ++ w)
    (by simp) i ⟨S.openCell_subset _ _ hqi,
      by simpa [upperEdge] using S.lowDom_subset_dom _ (S.openLow_subset _ hq)⟩
  simpa [upperEdge] using h

/-- **The stages of a skyscraper tree.** -/
noncomputable def fillingStages : FillingStages T where
  toFun := S.toFun
  continuousOn := S.continuousOn_toFun
  injOn := S.injOn_toFun
  eqOn_collar := fun z hz => S.toFun_eq_self (Or.inl ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans hz.1))
  region _ k := S.region k.1.1 k.2
  isCompact_region _ k := S.isCompact_region k.1.1 k.2
  disjoint_region n := S.disjoint_region_stage (n + 1)
  nested_region := fun n ⟨⟨w, hw⟩, i⟩ => by
    obtain ⟨x, u, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain ⟨j, -, hj⟩ := S.nested_cell x u i
    exact hj.trans (interior_mono fun p hp => S.mem_stageRegions (by simpa using hw) hp)
  region_null ε hε := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (S.region_null ε hε)] with n hn k
    exact hn k.1.1 k.1.2 k.2
  mapsTo_piece n k := S.mapsTo_handlePiece (n + 1) k
  exists_notMem_region _ hz := S.exists_notMem_stageRegion hz
  gapAt := S.stageGap
  isOpen_gapAt := S.isOpen_stageGap
  disjoint_gapAt := S.disjoint_stageGap
  gapAt_mono := S.stageGap_mono
  gapAt_stable := S.stageGap_stable
  gapAt_avoid := S.stageGap_avoid
  gapAt_toFun := S.disjoint_stageGap_image
  cover n _ hz := S.stageGap_cover n fun h => (mem_iUnion.1 h).elim hz
  frontier_gapAt := S.frontier_stageGap
  meets_hole := S.stageGap_meets
  inside := S.stageGap_inside
  bounded := ⟨2, fun n k p hp => by
    have h := S.stageGap_subset_handle n k hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le (mem_closedBall_zero_iff.1 h.1)
      ((mem_closedBall_zero_iff.1 h.2).trans (by norm_num))⟩

include S in
/-- **A skyscraper tree fills the design of the handle.** -/
theorem exists_designFilling (hsub : ∀ j, range (T.chart [] j) ⊆ {y | ‖(y.1 : ℂ)‖ < 1 / 2}) :
    ∃ F : DesignFilling T, EqOn F.toFun S.toFun (handleDesign T \ handleEnds T) ∧
      ∀ k, F.gap k = ⋃ n, S.stageGap n k :=
  DiscEmbedding.exists_designFilling hsub S.isEmpty_true S.fillingStages

end SkyscraperTree

end DiscEmbedding
