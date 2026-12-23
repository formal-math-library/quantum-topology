/-
The skyscraper tree of a first block and an extension step.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.SkyscraperInside
import Canon.Lemmas.DiscEmbedding.Endgame.TowerEmbeddings

/-!
# The skyscraper tree of an extension step

A good first block and an extension step give a skyscraper tree. Its lower branch is seen, in
half the disc and in the frame of the root, in the model of the first block and the rooms of its
children; outside half the disc it is the handle itself. So a tower in a manifold with that
model is all that the endgame needs from the manifold.

## Main results

* `DiscEmbedding.exists_skyscraperTree_of_extensionStep`: the tree, with the location of its
  lower branch.
-/

open Set Metric Filter Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

noncomputable section

attribute [local instance] PlacedFamily.finite ChartedPattern.finite BingWhitehead.Tower.finite
  LevelTori.finite

variable {G : List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop} {R : ∀ k, RootPiece k}
  (hG : IsExtensionStep G) (hR : ∀ k, (R k).IsGood G)

theorem ne_nil_of_getLast?_cons {w : List Bool} (h : (true :: w).getLast? ≠ some true) :
    w ≠ [] := fun e => h (by subst e; rfl)

theorem getLast?_cons_false {w : List Bool} (h : w.getLast? ≠ some true) :
    (false :: w).getLast? ≠ some true := by
  cases w with
  | nil => simp
  | cons y w => rwa [List.getLast?_cons_cons]

include hG hR

omit hG hR in
theorem torusRoom_false_eq {w : List Bool} (hw : w ≠ []) (i : PieceTorus G R w) :
    torusRoom G R false w i = (torusPiece G R true w i).lowRoom (true :: w) := by
  have hword := word_torusNode w i
  have ht : branchRoom G R (torusNode G R w i) true (torusChambers G R w i) =
      (torusNode G R w i).room := if_pos (Or.inl rfl)
  rw [torusRoom, torusPiece, nodePiece, ht, branchRoom,
    if_neg (fun h => h.elim Bool.false_ne_true fun e => hw (hword.symm.trans e)), hword]

/-- The room of the lower branch is below the upper piece. -/
theorem image_torusRoom_subset {w : List Bool} (hw : w.getLast? ≠ some true)
    (i : PieceTorus G R w) :
    rootFrame G R '' torusRoom G R false w i ⊆ treeEmb G R (true :: w) ''
      ((pieceCells G R).lowDom (true :: w) ∩ pieceCell G R w i '' {y | ‖y.1‖ < 1}) := by
  cases w with
  | nil =>
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨y, hy, rfl⟩ :=
      (hR rootChambers).room_subset i
        (torusRoom_subset hG hR (x := false) (u := []) (by simp) i hq)
    refine ⟨pieceCell G R [] i y, ⟨mem_lowDom_iff.2 ⟨?_, ?_, fun c hc => absurd rfl hc⟩,
      y, hy.1, rfl⟩, ?_⟩
    · exact (norm_pieceCell_fst_le [] i hy.1.le).trans one_le_two
    · exact ((isLong_cellMap _ _ _ [] i).norm_snd_lt
        ((cellRadius_le_cons true []).trans (cellRadius_lt [true]).le) hy.1.le).2 hy.2
    · rw [treeEmb_of_getLast? (w := [true]) rfl]
      exact cellMap_nil_eq G R i hy.1.le
  | cons b u =>
    rw [torusRoom_false_eq (List.cons_ne_nil b u) i]
    rintro _ ⟨_, ⟨⟨q, hq, rfl⟩, -⟩, rfl⟩
    refine ⟨frame G R true (b :: u) i q,
      ⟨frame_mem_lowDom i hq, frame_mem_openCell G R true (b :: u) i hq.1.1⟩, ?_⟩
    exact treeEmb_frame (by rwa [List.getLast?_cons_cons]) i hq.1.1.le

/-- The skyscraper tree of an extension step. -/
def towerTree : SkyscraperTree (prunedTori (pieceSupplier G R)) where
  toTreeCells := pieceCells G R
  emb := treeEmb G R
  region w i := treeRegion G R w i.1
  continuousOn_emb := continuousOn_treeEmb hG hR
  injOn_emb := injOn_treeEmb hG hR
  emb_nil _ _ := rfl
  emb_true z _ := congrFun (treeEmb_of_getLast? (w := [true]) rfl) z
  isEmpty_true := isEmpty_prunedTori_true _
  emb_cons _ _ _ hz := treeEmb_eq_parent hG hR hz.1 hz.2
  isCompact_region w i := by
    obtain ⟨g, hg⟩ := exists_isLong_rootFrame G R
    have hn := isValid_torusNode hG hR i.2 i.1
    exact hn.isCompact_region.image_of_continuousOn
      (hg.continuousOn.mono fun _ hz => (hn.region_subset hz).1)
  disjoint_region w i j h := disjoint_treeRegion hG hR i.2 fun e => h (Subtype.ext e)
  region_null ε hε := by
    obtain ⟨g, hg⟩ := exists_isLong_rootFrame G R
    obtain ⟨η, hη, hη'⟩ := DecompositionSpace.BallToBall.exists_diam_image_lt
      isCompact_handleBlock (hg.continuousOn.mono fun _ hz => hz.1) hε
    filter_upwards [eventually_ge_atTop 1,
      tendsto_one_div_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη)] with n hn1 hnη w hw i
    obtain ⟨x, u, rfl⟩ := List.exists_cons_of_length_pos (l := w) (by omega)
    refine hη' _ (isValid_torusNode hG hR i.2 i.1).region_subset
      (((isExtension_torusPiece hG hR i.2 i.1.1).diam_region Nat.one_div_pos_of_nat i.1.2).trans ?_)
    rw [← hw, List.length_cons, Nat.cast_add, Nat.cast_one] at hnη
    exact hnη
  nested_cell x w j := by
    refine ⟨⟨j.1.1, getLast?_cons_ne j.2⟩, cellMap_image_subset _ _ _ x w j.1, ?_⟩
    obtain ⟨g, hg⟩ := exists_isLong_rootFrame G R
    have hn := isValid_torusNode hG hR (getLast?_cons_ne j.2) j.1.1
    have hs := torusRoom_subset hG hR j.2 j.1.1
    refine (image_mono ((region_child_subset hG hR j.2 j.1).trans hs)).trans (interior_maximal
      (image_mono hn.room_subset) (hg.isOpen_image hn.isOpen_room hn.room_subset_open))
  emb_mem := by
    rintro x w ⟨i, hw⟩ z ⟨⟨y', hy', rfl⟩, hz⟩
    by_cases hv : (x :: w).getLast? = some true
    · rw [treeEmb_of_getLast? hv]
      obtain rfl : w = [] := by
        cases w with
        | nil => rfl
        | cons b u => exact absurd (by rwa [List.getLast?_cons_cons] at hv) hw
      refine ⟨_, ⟨y', ⟨hy', ?_⟩, rfl⟩, (cellMap_nil_eq G R i hy').symm⟩
      exact ((isLong_cellMap _ _ _ [] i).norm_snd_le ((cellRadius_lt_topRadius []).le.trans
        (topRadius_le_three_quarters _)) hy').1
          ((mem_dom_iff.1 hz).2.1.trans (topRadius_le_three_quarters _))
    · obtain ⟨y, hy, he, -⟩ := exists_frame_eq G R x w i hy'
      change pieceCell G R w i y' ∈ _ at hz
      show treeEmb G R (x :: w) (pieceCell G R w i y') ∈ _
      rw [← he] at hz ⊢
      rw [treeEmb_frame hv i hy]
      exact mem_image_of_mem _ (mapsTo_torusPiece hG hR hv i ((frame_mem_dom_iff hv i hy).1 hz))
  emb_below := by
    rintro w ⟨i, hw⟩ _ ⟨_, ⟨⟨y', hy', rfl⟩, hz⟩, rfl⟩
    have hv := getLast?_cons_false hw
    obtain ⟨y, hy, he, hlt⟩ := exists_frame_eq G R false w i (le_of_lt (α := ℝ) hy')
    change pieceCell G R w i y' ∈ _ at hz
    show treeEmb G R (false :: w) (pieceCell G R w i y') ∈ _
    rw [← he] at hz ⊢
    rw [treeEmb_frame hv i hy]
    exact image_torusRoom_subset hG hR hw i (mem_image_of_mem _
      ((isExtension_torusPiece hG hR hv i).mapsTo_room
        ⟨(frame_mem_dom_iff hv i hy).1 hz, hlt hy'⟩))
  region_below w j :=
    ⟨⟨j.1.1, getLast?_cons_ne j.2⟩, cellMap_image_subset _ _ _ false w j.1,
      (image_mono (region_child_subset hG hR j.2 j.1)).trans
        (image_torusRoom_subset hG hR (getLast?_cons_ne j.2) j.1.1)⟩
  disjoint_sibling w i j := by
    refine disjoint_image_of_injOn injOn_rootFrame (isValid_torusNode hG hR i.2 i.1).region_subset
      (isValid_torusNode hG hR j.2 j.1).region_subset ?_
    have hsub : ∀ x, (x :: w).getLast? ≠ some true → ∀ c : PieceTorus G R (x :: w),
        (torusNode G R (x :: w) c).region ⊆ (torusNode G R w c.1).region := fun x hx c =>
      (region_child_subset hG hR hx c).trans ((torusRoom_subset hG hR hx c.1).trans
        (isValid_torusNode hG hR (getLast?_cons_ne hx) c.1).room_subset)
    obtain ⟨⟨i, c⟩, hi⟩ := i
    obtain ⟨⟨i', c'⟩, hi'⟩ := j
    by_cases hii : i = i'
    · subst hii
      refine disjoint_left.2 fun p hp hp' => ?_
      have h := region_child_subset hG hR hi ⟨i, c⟩ hp
      rw [torusRoom_false_eq (ne_nil_of_getLast?_cons hi')] at h
      exact h.2 (mem_iUnion.2 ⟨c', hp'⟩)
    · exact (disjoint_region_torusNode hG hR (getLast?_cons_ne hi) hii).mono (hsub false hi _)
        (hsub true hi' _)
  disjoint_above w j := by
    obtain ⟨⟨i, c⟩, hv⟩ := j
    have hne := ne_nil_of_getLast?_cons hv
    have hw := getLast?_cons_ne hv
    have hsub : (torusNode G R (true :: w) ⟨i, c⟩).region ⊆ (torusNode G R w i).room :=
      (region_child_subset hG hR hv ⟨i, c⟩).trans (torusRoom_subset hG hR hv i)
    rw [disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ (⟨z, hz, he⟩ | ⟨z, hz, he⟩)
    · exact disjoint_left.1 (disjoint_room_sheet hG hR hw i) (mem_image_of_mem _ (hsub hp))
        ⟨z, hz, he⟩
    rcases dom_cases (getLast?_cons_false hw) hz with ⟨hzw, ht⟩ | ⟨i', y, hy, rfl, hyd⟩
    · rw [treeEmb_eq_parent hG hR hzw ht] at he
      exact disjoint_left.1 (disjoint_room_sheet hG hR hw i) (mem_image_of_mem _ (hsub hp))
        ⟨z, hzw, he⟩
    · rw [treeEmb_frame (getLast?_cons_false hw) i' hy.le] at he
      have hm := mapsTo_torusPiece hG hR (getLast?_cons_false hw) i' hyd
      have hp' := (isValid_torusNode hG hR hw i).room_subset (hsub hp)
      have heq := injOn_rootFrame ((isValid_torusNode hG hR hw i').region_subset hm)
        ((isValid_torusNode hG hR hw i).region_subset hp') he
      by_cases hii : i' = i
      · subst hii
        have h := (isExtension_torusPiece hG hR (getLast?_cons_false hw) i').mapsTo_room ⟨hyd, hy⟩
        rw [heq, torusRoom_false_eq hne] at h
        exact h.2 (mem_iUnion.2 ⟨c, hp⟩)
      · exact disjoint_left.1 (disjoint_region_torusNode hG hR hw hii) hm (heq ▸ hp')

/-- The lower branch in half the disc is in the first block and its rooms. -/
theorem lowerBranch_towerTree_subset : (towerTree hG hR).lowerBranch ⊆
    rootFrame G R '' (blockDom (cellRadius []) (5 / 12) (R rootChambers).handles.map ∪
      ⋃ c, (R rootChambers).room c) ∪ {z | 1 / 2 ≤ ‖z.1‖ ∧ ‖z.2‖ ≤ 5 / 12} := by
  have hv : [false].getLast? ≠ some true := by simp
  rintro _ (⟨z, hz, rfl⟩ | hp)
  · change treeEmb G R [false] z ∈ _
    rcases dom_cases (R := R) (G := G) hv hz with ⟨hzu, ht⟩ | ⟨i, y, hy, rfl, hyd⟩
    · rw [treeEmb_eq_parent hG hR hzu ht, topRadius_false] at *
      show z ∈ _
      by_cases ha : 1 / 2 ≤ ‖z.1‖
      · exact Or.inr ⟨ha, ht⟩
      obtain ⟨y, hy, rfl⟩ := exists_rootFrame_eq G R (not_le.1 ha).le
      obtain ⟨g, hg⟩ := exists_isLong_rootFrame G R
      refine Or.inl ⟨y, Or.inl ⟨⟨hy, (hg.norm_snd_le ?_ hy).1 ht⟩, fun hm => ?_⟩, rfl⟩
      · exact ((cellRadius_le_cons false []).trans (cellRadius_lt_topRadius _).le).trans_eq
          topRadius_false
      obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hm
      refine (mem_dom_iff.1 hzu).2.2 c (by simp) ⟨q, hq, ?_⟩
      exact cellMap_nil_eq G R c (le_of_lt (α := ℝ) hq)
    · rw [treeEmb_frame hv i hy.le]
      exact Or.inl ⟨_, Or.inr (mem_iUnion.2 ⟨i, torusRoom_subset hG hR hv i
        ((isExtension_torusPiece hG hR hv i).mapsTo_room ⟨hyd, hy⟩)⟩), rfl⟩
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hp
    exact Or.inl ⟨q, Or.inr (mem_iUnion.2 ⟨j.1.1, torusRoom_subset hG hR hv j.1.1
      (region_child_subset hG hR hv j.1 hq)⟩), rfl⟩

/-- **A skyscraper tree from a first block and an extension step**, its lower branch in half the
disc seen in the model of the first block and its rooms. -/
theorem exists_skyscraperTree_of_extensionStep :
    ∃ (T : LevelTori ℂ (SolidTorus ℂ)) (S : SkyscraperTree T) (H : ℂ × ℂ → ℂ × ℂ),
      (∀ j, range (T.chart [] j) ⊆ {y | ‖(y.1 : ℂ)‖ < 1 / 2}) ∧
      ContinuousOn H {z | ‖z.1‖ ≤ 1} ∧ InjOn H {z | ‖z.1‖ ≤ 1} ∧
      (∀ z, ‖z.1‖ = 1 → H z = ((1 / 2 : ℝ) • z.1, z.2)) ∧
      (∀ z, ‖z.1‖ ≤ 1 → ‖(H z).1‖ ≤ 1 / 2) ∧ (∀ z, ‖z.1‖ < 1 → ‖(H z).1‖ < 1 / 2) ∧
      S.lowerBranch ⊆ H '' (blockDom (cellRadius []) (5 / 12) (R rootChambers).handles.map ∪
        ⋃ c, (R rootChambers).room c) ∪ {z | 1 / 2 ≤ ‖z.1‖ ∧ ‖z.2‖ ≤ 5 / 12} := by
  obtain ⟨g, hg⟩ := exists_isLong_rootFrame G R
  refine ⟨_, towerTree hG hR, rootFrame G R,
    norm_prunedTori_chart_lt (pieceSupplier G R), hg.continuousOn, hg.injOn,
    fun z hz => rootFrame_of_norm_fst_eq_one G R hz, fun z hz => norm_rootFrame_fst_le G R hz,
    fun z hz => ?_, lowerBranch_towerTree_subset hG hR⟩
  refine lt_of_le_of_ne (norm_rootFrame_fst_le G R hz.le) fun he => ?_
  set w : ℂ × ℂ := ((2 : ℝ) • (rootFrame G R z).1, (rootFrame G R z).2) with hw
  have hw1 : ‖w.1‖ = 1 := by
    rw [hw, norm_smul, he, Real.norm_two]
    norm_num
  have : rootFrame G R w = rootFrame G R z := by
    rw [rootFrame_of_norm_fst_eq_one G R hw1, hw, smul_smul]
    norm_num
  rw [hg.injOn hw1.le hz.le this] at hw1
  exact hz.ne hw1

end

end DiscEmbedding
