/-
A tree of embedded towers of the handle, one for each word.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.Assembly

/-!
# Skyscraper trees

For a word `w` the handle up to the top level of the interval of `w`, less open cells over the
tori of `w`, is the model of a finite tower. A skyscraper tree embeds all these models in
`ℂ × ℂ`: a longer word repeats the embedding of a shorter one where it is defined, what it adds
lies in small regions, one over each torus, and the lower branch beyond a word lies below the
upper one. We derive how any two of the embeddings sit relative to each other: points with one
image are equal when one word continues the other, and a lower word lies strictly below a higher
one.

## Main definitions

* `DiscEmbedding.SkyscraperTree T`: the tree.

## Main results

* `DiscEmbedding.SkyscraperTree.eq_of_emb_eq`: comparable words.
* `DiscEmbedding.SkyscraperTree.emb_mem_lowDom`: branched words.
-/

open Set Metric Filter Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus)

/-- The length of the second coordinate at a level. -/
noncomputable def sheetRadius (s : ℝ) : ℝ := 1 / 4 + s / 2

theorem sheetRadius_strictMono : StrictMono sheetRadius := fun s t h => by
  simp only [sheetRadius]; linarith

/-- The radius of the lowest level of a word. -/
noncomputable def bottomRadius (w : List Bool) : ℝ := sheetRadius (levelAt w 0)

/-- The radius of the highest level of a word. -/
noncomputable def topRadius (w : List Bool) : ℝ := sheetRadius (levelAt w 1)

theorem topRadius_cons_true (w : List Bool) : topRadius (true :: w) = topRadius w := by
  simp only [topRadius, levelAt, if_true]
  norm_num

theorem bottomRadius_cons_false (w : List Bool) : bottomRadius (false :: w) = bottomRadius w := by
  simp [bottomRadius, levelAt]

theorem bottomRadius_lt_topRadius (w : List Bool) : bottomRadius w < topRadius w :=
  sheetRadius_strictMono (levelAt_strictMono w zero_lt_one)

theorem topRadius_append_le (y w : List Bool) : topRadius (y ++ w) ≤ topRadius w := by
  refine sheetRadius_strictMono.monotone ?_
  exact (levelInterval_append_subset y w
    (mem_levelInterval (w := y ++ w) (right_mem_Icc.2 zero_le_one))).2

theorem bottomRadius_le_append (y w : List Bool) : bottomRadius w ≤ bottomRadius (y ++ w) := by
  refine sheetRadius_strictMono.monotone ?_
  exact (levelInterval_append_subset y w
    (mem_levelInterval (w := y ++ w) (left_mem_Icc.2 zero_le_one))).1

theorem topRadius_cons_le (x : Bool) (w : List Bool) : topRadius (x :: w) ≤ topRadius w :=
  topRadius_append_le [x] w

theorem topRadius_false_lt_bottomRadius_true (w : List Bool) :
    topRadius (false :: w) < bottomRadius (true :: w) := by
  refine sheetRadius_strictMono ?_
  simp only [levelAt, if_true, if_false, Bool.false_eq_true]
  exact levelAt_strictMono w (by norm_num)

theorem topRadius_le_three_quarters (w : List Bool) : topRadius w ≤ 3 / 4 := by
  have h : levelAt w 1 ≤ 1 := (levelAt_mem_Icc w (right_mem_Icc.2 zero_le_one)).2
  simp only [topRadius, sheetRadius]
  linarith

theorem quarter_le_bottomRadius (w : List Bool) : 1 / 4 ≤ bottomRadius w := by
  have h : 0 ≤ levelAt w 0 := (levelAt_mem_Icc w (left_mem_Icc.2 zero_le_one)).1
  simp only [bottomRadius, sheetRadius]
  linarith

variable (T : LevelTori ℂ (SolidTorus ℂ))

/-- The cells over the tori of every word, and the domains of their models. -/
structure TreeCells where
  /-- The closed cell over a torus. -/
  cell : ∀ w, T.Index w → Set (ℂ × ℂ)
  /-- The open cell over a torus. -/
  openCell : ∀ w, T.Index w → Set (ℂ × ℂ)
  isClosed_cell : ∀ w i, IsClosed (cell w i)
  isOpen_openCell : ∀ w i, IsOpen (openCell w i)
  openCell_subset : ∀ w i, openCell w i ⊆ cell w i
  disjoint_cell : ∀ w, Pairwise (Disjoint on cell w)
  norm_fst_cell : ∀ i, ∀ z ∈ cell [] i, ‖z.1‖ < 1 / 2
  cell_level : ∀ w i (x : SolidTorus ℂ × unitInterval), (x.2 : ℝ) ∈ levelInterval w →
    (polar x ∈ cell w i ↔ x.1 ∈ T.torus w i)
  openCell_level : ∀ w i (x : SolidTorus ℂ × unitInterval), (x.2 : ℝ) ∈ levelInterval w →
    (polar x ∈ openCell w i ↔ x.1 ∈ T.openTorus w i)

variable {T}

namespace TreeCells

variable (C : TreeCells T)

/-- The model of the tower of a word: the handle up to its top level less the open cells. -/
def dom (w : List Bool) : Set (ℂ × ℂ) :=
  (closedBall 0 2 ×ˢ closedBall 0 (topRadius w)) \ ⋃ i, C.openCell w i

/-- The part of the model strictly below the levels of the word, off the closed cells. -/
def lowDom (w : List Bool) : Set (ℂ × ℂ) :=
  (closedBall 0 2 ×ˢ ball 0 (bottomRadius w)) \ ⋃ i, C.cell w i

theorem lowDom_subset_dom (w : List Bool) : C.lowDom w ⊆ C.dom w :=
  sdiff_subset_sdiff (prod_mono subset_rfl
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (bottomRadius_lt_topRadius w).le)))
    (iUnion_mono fun i => C.openCell_subset w i)

theorem norm_snd_le_of_mem_dom {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ C.dom w) :
    ‖z.2‖ ≤ topRadius w :=
  mem_closedBall_zero_iff.1 hz.1.2

theorem isCompact_dom (w : List Bool) : IsCompact (C.dom w) :=
  ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) _)).diff
    (isOpen_iUnion (C.isOpen_openCell w))

theorem notMem_openCell {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ C.dom w) (i : T.Index w) :
    z ∉ C.openCell w i := fun h => hz.2 (mem_iUnion.2 ⟨i, h⟩)

end TreeCells

variable (T) in
/-- **A skyscraper tree**: compatible embeddings of the models of all words, the new parts in
small regions over the tori, the lower branch below the upper one. -/
structure SkyscraperTree extends TreeCells T where
  /-- The embedding of the model of a word. -/
  emb : List Bool → ℂ × ℂ → ℂ × ℂ
  /-- The region over a torus. -/
  region : ∀ w, T.Index w → Set (ℂ × ℂ)
  continuousOn_emb : ∀ w, ContinuousOn (emb w) (toTreeCells.dom w)
  injOn_emb : ∀ w, InjOn (emb w) (toTreeCells.dom w)
  emb_nil : EqOn (emb []) id (toTreeCells.dom [])
  emb_true : EqOn (emb [true]) id (toTreeCells.dom [true])
  isEmpty_true : IsEmpty (T.Index [true])
  emb_cons : ∀ x w, EqOn (emb (x :: w)) (emb w)
    (toTreeCells.dom w ∩ {z | ‖z.2‖ ≤ topRadius (x :: w)})
  isCompact_region : ∀ w i, IsCompact (region w i)
  disjoint_region : ∀ w, Pairwise (Disjoint on region w)
  region_null : ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    ∀ w : List Bool, w.length = n → ∀ i, diam (region w i) < ε
  nested_cell : ∀ x w j, ∃ i, toTreeCells.cell (x :: w) j ⊆ toTreeCells.openCell w i ∧
    region (x :: w) j ⊆ interior (region w i)
  emb_mem : ∀ x w i,
    MapsTo (emb (x :: w)) (toTreeCells.cell w i ∩ toTreeCells.dom (x :: w)) (region w i)
  emb_below : ∀ w i,
    emb (false :: w) '' (toTreeCells.openCell w i ∩ toTreeCells.dom (false :: w)) ⊆
      emb (true :: w) '' (toTreeCells.lowDom (true :: w) ∩ toTreeCells.openCell w i)
  region_below : ∀ w j, ∃ i, toTreeCells.cell (false :: w) j ⊆ toTreeCells.openCell w i ∧
    region (false :: w) j ⊆
      emb (true :: w) '' (toTreeCells.lowDom (true :: w) ∩ toTreeCells.openCell w i)
  disjoint_sibling : ∀ w i j, Disjoint (region (false :: w) i) (region (true :: w) j)
  disjoint_above : ∀ w j,
    Disjoint (region (true :: w) j)
      (emb w '' toTreeCells.dom w ∪ emb (false :: w) '' toTreeCells.dom (false :: w))

namespace SkyscraperTree

variable (S : SkyscraperTree T)

/-- The cells of a continuation lie in the open cells of the word. -/
theorem exists_cell_append : ∀ (y : List Bool), y ≠ [] → ∀ (w : List Bool) (j : T.Index (y ++ w)),
    ∃ i, S.cell (y ++ w) j ⊆ S.openCell w i ∧ S.region (y ++ w) j ⊆ interior (S.region w i)
  | [], h, _, _ => absurd rfl h
  | [x], _, w, j => S.nested_cell x w j
  | x :: x' :: y, _, w, j => by
    obtain ⟨i, hi, hr⟩ := S.nested_cell x (x' :: y ++ w) j
    obtain ⟨i', hi', hr'⟩ := exists_cell_append (x' :: y) (List.cons_ne_nil _ _) w i
    exact ⟨i', hi.trans ((S.openCell_subset _ i).trans (hi'.trans subset_rfl)),
      hr.trans (interior_subset.trans hr')⟩

/-- The cells lie over the inner half of the disc. -/
theorem norm_fst_lt {w : List Bool} {i : T.Index w} {z : ℂ × ℂ} (hz : z ∈ S.cell w i) :
    ‖z.1‖ < 1 / 2 := by
  rcases eq_or_ne w [] with rfl | hw
  · exact S.norm_fst_cell i z hz
  · have key : ∀ w' : List Bool, w' = w ++ [] → ∀ i', z ∈ S.cell w' i' → ‖z.1‖ < 1 / 2 := by
      rintro _ rfl i' hi'
      obtain ⟨k, hk, -⟩ := S.exists_cell_append w hw [] i'
      exact S.norm_fst_cell k z (S.openCell_subset _ k (hk hi'))
    exact key w (List.append_nil w).symm i hz

/-- A point of the model of a word below the top of a continuation is in its model, off the
closed cells. -/
theorem mem_dom_append {y w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.dom w)
    (ht : ‖z.2‖ ≤ topRadius (y ++ w)) : z ∈ S.dom (y ++ w) := by
  rcases eq_or_ne y [] with rfl | hy
  · exact hz
  refine ⟨⟨hz.1.1, mem_closedBall_zero_iff.2 ht⟩, fun h => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  obtain ⟨i, hi, -⟩ := S.exists_cell_append y hy w j
  exact S.notMem_openCell hz i (hi (S.openCell_subset _ j hj))

theorem notMem_cell_append {y w : List Bool} (hy : y ≠ []) {z : ℂ × ℂ} (hz : z ∈ S.dom w)
    (j : T.Index (y ++ w)) : z ∉ S.cell (y ++ w) j := fun h => by
  obtain ⟨i, hi, -⟩ := S.exists_cell_append y hy w j
  exact S.notMem_openCell hz i (hi h)

/-- A continuation repeats the embedding of a word. -/
theorem emb_append : ∀ (y w : List Bool) {z : ℂ × ℂ}, z ∈ S.dom w →
    ‖z.2‖ ≤ topRadius (y ++ w) → S.emb (y ++ w) z = S.emb w z
  | [], _, _, _, _ => rfl
  | x :: y, w, z, hz, ht => by
    have ht' := ht.trans (topRadius_cons_le x (y ++ w))
    rw [← emb_append y w hz ht']
    exact S.emb_cons x (y ++ w) ⟨S.mem_dom_append hz ht', ht⟩

/-- A point of the model of a word below its lowest level stays so for continuations. -/
theorem lowDom_append {y w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.lowDom w) :
    z ∈ S.lowDom (y ++ w) ∧ S.emb (y ++ w) z = S.emb w z := by
  have hlt : ‖z.2‖ < bottomRadius (y ++ w) :=
    (mem_ball_zero_iff.1 hz.1.2).trans_le (bottomRadius_le_append y w)
  have hd := S.lowDom_subset_dom w hz
  refine ⟨⟨⟨hz.1.1, mem_ball_zero_iff.2 hlt⟩, fun h => ?_⟩,
    S.emb_append y w hd (hlt.le.trans (bottomRadius_lt_topRadius _).le)⟩
  rcases eq_or_ne y [] with rfl | hy
  · exact hz.2 h
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    exact S.notMem_cell_append hy hd j hj

/-- What continuations add over a torus lies in its region. -/
theorem emb_mem_append : ∀ (y w : List Bool), y ≠ [] → ∀ (i : T.Index w),
    MapsTo (S.emb (y ++ w)) (S.cell w i ∩ S.dom (y ++ w)) (S.region w i)
  | [], _, h, _ => absurd rfl h
  | [x], w, _, i => S.emb_mem x w i
  | x :: x' :: y, w, _, i => by
    rintro z ⟨hzc, hzd⟩
    have ht : ‖z.2‖ ≤ topRadius (x :: x' :: y ++ w) := S.norm_snd_le_of_mem_dom hzd
    by_cases hz' : z ∈ S.dom (x' :: y ++ w)
    · have he : S.emb (x :: x' :: y ++ w) z = S.emb (x' :: y ++ w) z :=
        S.emb_cons x (x' :: y ++ w) ⟨hz', ht⟩
      rw [he]
      exact emb_mem_append (x' :: y) w (List.cons_ne_nil _ _) i ⟨hzc, hz'⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 fun h => hz'
        ⟨⟨hzd.1.1, mem_closedBall_zero_iff.2 (ht.trans (topRadius_cons_le x _))⟩, h⟩)
      obtain ⟨i', hi', hr⟩ := S.exists_cell_append (x' :: y) (List.cons_ne_nil _ _) w j
      obtain rfl : i' = i := by_contra fun h => disjoint_left.1 (S.disjoint_cell w h)
        (S.openCell_subset _ _ (hi' (S.openCell_subset _ _ hj))) hzc
      exact interior_subset (hr (S.emb_mem x (x' :: y ++ w) j ⟨S.openCell_subset _ _ hj, hzd⟩))

/-- The regions of a word miss the image of every word that it continues. -/
theorem disjoint_region_append {y w : List Bool} (hy : y ≠ []) (j : T.Index (y ++ w)) :
    Disjoint (S.region (y ++ w) j) (S.emb w '' S.dom w) := by
  obtain ⟨z, x, rfl⟩ : ∃ z x, y = z ++ [x] := ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
  have key : ∀ k : T.Index (x :: w), Disjoint (S.region (x :: w) k) (S.emb w '' S.dom w) := by
    intro k
    cases x
    · refine disjoint_left.2 fun p hp hp' => ?_
      obtain ⟨i, -, hi⟩ := S.region_below w k
      obtain ⟨q, ⟨hql, hqc⟩, rfl⟩ := hi hp
      obtain ⟨q', hq', he⟩ := hp'
      have ht : ‖q'.2‖ ≤ topRadius (true :: w) :=
        topRadius_cons_true w ▸ S.norm_snd_le_of_mem_dom hq'
      rw [← S.emb_cons true w ⟨hq', ht⟩] at he
      exact S.notMem_openCell hq' i
        (S.injOn_emb _ (S.mem_dom_append (y := [true]) hq' ht) (S.lowDom_subset_dom _ hql) he ▸ hqc)
    · exact (S.disjoint_above w k).mono_right subset_union_left
  have hgen : ∀ v : List Bool, v = z ++ (x :: w) → ∀ j : T.Index v,
      Disjoint (S.region v j) (S.emb w '' S.dom w) := by
    rintro v rfl j
    rcases eq_or_ne z [] with rfl | hz
    · exact key j
    · obtain ⟨k, -, hk⟩ := S.exists_cell_append z hz (x :: w) j
      exact (key k).mono_left (hk.trans interior_subset)
  exact hgen _ (by simp) j

/-- What the lower branch adds over a torus lies below the upper branch, over that torus. -/
theorem emb_mem_below {u y : List Bool} {i : T.Index u} {z : ℂ × ℂ}
    (hz : z ∈ S.openCell u i) (hzd : z ∈ S.dom (y ++ false :: u)) :
    S.emb (y ++ false :: u) z ∈ S.emb (true :: u) '' (S.lowDom (true :: u) ∩ S.openCell u i) := by
  by_cases h : z ∈ S.dom (false :: u)
  · rw [S.emb_append y _ h (S.norm_snd_le_of_mem_dom hzd)]
    exact S.emb_below u i ⟨z, ⟨hz, h⟩, rfl⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 fun h' => h ⟨⟨hzd.1.1, mem_closedBall_zero_iff.2
      ((S.norm_snd_le_of_mem_dom hzd).trans (topRadius_append_le y _))⟩, h'⟩)
    have hy : y ≠ [] := fun hy => by
      subst hy
      exact h hzd
    obtain ⟨i', hi', hr⟩ := S.region_below u j
    obtain rfl : i' = i := by_contra fun hne => disjoint_left.1 (S.disjoint_cell u hne)
      (S.openCell_subset _ _ (hi' (S.openCell_subset _ _ hj))) (S.openCell_subset _ _ hz)
    exact hr (S.emb_mem_append y _ hy j ⟨S.openCell_subset _ _ hj, hzd⟩)

/-- Two points with one image under comparable words are equal. -/
theorem eq_of_emb_eq {y w : List Bool} {z z' : ℂ × ℂ} (hz : z ∈ S.dom w)
    (hz' : z' ∈ S.dom (y ++ w)) (he : S.emb (y ++ w) z' = S.emb w z) : z' = z := by
  rcases eq_or_ne y [] with rfl | hy
  · exact S.injOn_emb w hz' hz he
  by_cases hzw : z' ∈ S.dom w
  · rw [S.emb_append y w hzw (S.norm_snd_le_of_mem_dom hz')] at he
    exact S.injOn_emb w hzw hz he
  obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h => hzw ⟨⟨hz'.1.1, mem_closedBall_zero_iff.2
    ((S.norm_snd_le_of_mem_dom hz').trans (topRadius_append_le y w))⟩, h⟩)
  obtain ⟨y', x, rfl⟩ : ∃ y' x, y = y' ++ [x] := ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
  have hv : y' ++ [x] ++ w = y' ++ (x :: w) := by simp
  rw [hv] at hz' he
  cases x
  · obtain ⟨q, ⟨hql, hqc⟩, hq⟩ := S.emb_mem_below hi hz'
    rw [he] at hq
    have ht : ‖z.2‖ ≤ topRadius (true :: w) :=
      topRadius_cons_true w ▸ S.norm_snd_le_of_mem_dom hz
    rw [← S.emb_cons true w ⟨hz, ht⟩] at hq
    exact absurd (S.injOn_emb _ (S.lowDom_subset_dom _ hql)
      (S.mem_dom_append (y := [true]) hz ht) hq ▸ hqc) (S.notMem_openCell hz i)
  · by_cases h1 : z' ∈ S.dom (true :: w)
    · rw [S.emb_append y' _ h1 (S.norm_snd_le_of_mem_dom hz')] at he
      have ht : ‖z.2‖ ≤ topRadius (true :: w) :=
        topRadius_cons_true w ▸ S.norm_snd_le_of_mem_dom hz
      rw [← S.emb_cons true w ⟨hz, ht⟩] at he
      exact S.injOn_emb _ h1 (S.mem_dom_append (y := [true]) hz ht) he
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (not_not.1 fun h => h1 ⟨⟨hz'.1.1, mem_closedBall_zero_iff.2
        ((S.norm_snd_le_of_mem_dom hz').trans (topRadius_append_le y' _))⟩, h⟩)
      have hy' : y' ≠ [] := fun hy' => by
        subst hy'
        exact h1 hz'
      have hr := S.emb_mem_append y' _ hy' j ⟨S.openCell_subset _ _ hj, hz'⟩
      rw [he] at hr
      exact absurd ⟨z, hz, rfl⟩
        (disjoint_left.1 (S.disjoint_region_append (y := [true]) (List.cons_ne_nil _ _) j) hr)

/-- A word of the lower branch lies strictly below every word of the upper one. -/
theorem emb_mem_lowDom {u y y' : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.dom (y ++ false :: u)) :
    S.emb (y ++ false :: u) z ∈
      S.emb (y' ++ true :: u) '' S.lowDom (y' ++ true :: u) := by
  have hzt : ‖z.2‖ ≤ topRadius (false :: u) :=
    (S.norm_snd_le_of_mem_dom hz).trans (topRadius_append_le y _)
  by_cases hu : z ∈ S.dom u
  · refine ⟨z, ?_, ?_⟩
    · refine (S.lowDom_append (y := y') (w := true :: u) ⟨⟨hz.1.1, mem_ball_zero_iff.2
        (hzt.trans_lt (topRadius_false_lt_bottomRadius_true u))⟩, fun h => ?_⟩).1
      obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact S.notMem_cell_append (y := [true]) (List.cons_ne_nil _ _) hu j hj
    · have h1 : ‖z.2‖ ≤ topRadius (y' ++ true :: u) :=
        (hzt.trans (topRadius_false_lt_bottomRadius_true u).le).trans
          ((bottomRadius_le_append y' _).trans (bottomRadius_lt_topRadius _).le)
      have e1 := S.emb_append (y' ++ [true]) u hu (by simpa using h1)
      have e2 := S.emb_append (y ++ [false]) u hu (by simpa using S.norm_snd_le_of_mem_dom hz)
      simp only [List.append_assoc, List.singleton_append] at e1 e2
      rw [e1, e2]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h => hu
      ⟨⟨hz.1.1, mem_closedBall_zero_iff.2 (hzt.trans (topRadius_cons_le false u))⟩, h⟩)
    obtain ⟨q, ⟨hq, -⟩, he⟩ := S.emb_mem_below hi hz
    obtain ⟨hq', he'⟩ := S.lowDom_append (y := y') hq
    exact ⟨q, hq', he'.trans he⟩

/-- The regions of two words of one length are disjoint. -/
theorem disjoint_region_stage (n : ℕ) :
    Pairwise fun k l : T.StageIndex n => Disjoint (S.region k.1.1 k.2) (S.region l.1.1 l.2) := by
  rintro ⟨⟨v, hv⟩, i⟩ ⟨⟨w, hw⟩, j⟩ hne
  rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, z, x, rfl, rfl⟩
  · exact S.disjoint_region v fun h => hne (by subst h; rfl)
  · exact absurd (List.length_eq_zero_iff.1 (by simp at hv; omega)) hy
  · exact absurd (List.length_eq_zero_iff.1 (by simp at hw; omega)) hy
  · have hsub : ∀ (y : List Bool) (x : Bool) (v : List Bool), v = y ++ [x] ++ u →
        ∀ k : T.Index v, ∃ k' : T.Index (x :: u), S.region v k ⊆ S.region (x :: u) k' := by
      rintro y x _ rfl k
      rcases eq_or_ne y [] with rfl | hy
      · exact ⟨k, subset_rfl⟩
      have key : ∀ v : List Bool, v = y ++ (x :: u) → ∀ k : T.Index v,
          ∃ k' : T.Index (x :: u), S.region v k ⊆ S.region (x :: u) k' := by
        rintro _ rfl k
        obtain ⟨k', -, hk'⟩ := S.exists_cell_append y hy (x :: u) k
        exact ⟨k', hk'.trans interior_subset⟩
      exact key _ (by simp) k
    obtain ⟨i', hi'⟩ := hsub y x _ rfl i
    obtain ⟨j', hj'⟩ := hsub z (!x) _ rfl j
    cases x
    · exact (S.disjoint_sibling u i' j').mono hi' hj'
    · exact ((S.disjoint_sibling u j' i').mono hj' hi').symm

end SkyscraperTree

end DiscEmbedding
