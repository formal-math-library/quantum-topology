/-
The gaps between the sheets of a skyscraper tree, stage by stage.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.SkyscraperOrder
import Canon.Lemmas.Brouwer.InvarianceOfDomain

/-!
# The gaps between the sheets of a skyscraper tree

At stage `n` the regions are those of the words of length `n + 1`. The gap of a hole is what lies
over its torus below the first word above the hole, outside the regions and not in the sheet of
the last word below the hole; the central gap lies below the first word of all, and the outer gap
outside the handle. We show that these are open, disjoint, miss the design and grow with the
stage, and that with the design they cover what lies outside the regions.

## Main definitions

* `DiscEmbedding.SkyscraperTree.stageRegions`, `DiscEmbedding.SkyscraperTree.stageGap`.

## Main results

* `DiscEmbedding.SkyscraperTree.stageGap_cover`,
  `DiscEmbedding.SkyscraperTree.disjoint_stageGap`,
  `DiscEmbedding.SkyscraperTree.disjoint_stageGap_image`.
-/

open Set Metric Filter Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus)

attribute [local instance] LevelTori.finite

/-- The first word of length `n + 1` above the hole of `v`. -/
def upperEdge (n : ℕ) (v : List Bool) : List Bool :=
  List.replicate (n - v.length) false ++ true :: v

/-- The last word of length `n + 1` below the hole of `v`. -/
def lowerEdge (n : ℕ) (v : List Bool) : List Bool :=
  List.replicate (n - v.length) true ++ false :: v

theorem length_upperEdge {n : ℕ} {v : List Bool} (h : v.length ≤ n) :
    (upperEdge n v).length = n + 1 := by
  simp only [upperEdge, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem length_lowerEdge {n : ℕ} {v : List Bool} (h : v.length ≤ n) :
    (lowerEdge n v).length = n + 1 := by
  simp only [lowerEdge, List.length_append, List.length_replicate, List.length_cons]
  omega

theorem upperEdge_succ {n : ℕ} {v : List Bool} (h : v.length ≤ n) :
    upperEdge (n + 1) v = false :: upperEdge n v := by
  simp [upperEdge, Nat.succ_sub h, List.replicate_succ]

theorem lowerEdge_succ {n : ℕ} {v : List Bool} (h : v.length ≤ n) :
    lowerEdge (n + 1) v = true :: lowerEdge n v := by
  simp [lowerEdge, Nat.succ_sub h, List.replicate_succ]

theorem bottomRadius_upperEdge (n : ℕ) (v : List Bool) :
    bottomRadius (upperEdge n v) = bottomRadius (true :: v) :=
  bottomRadius_replicate_false _ _

theorem topRadius_lowerEdge (n : ℕ) (v : List Bool) :
    topRadius (lowerEdge n v) = topRadius (false :: v) :=
  topRadius_replicate_true _ _

variable {T : LevelTori ℂ (SolidTorus ℂ)}

namespace SkyscraperTree

variable (S : SkyscraperTree T)

/-- The part of the model below the levels of a word, open in the plane of two variables. -/
def openLow (w : List Bool) : Set (ℂ × ℂ) :=
  (ball 0 2 ×ˢ ball 0 (bottomRadius w)) \ ⋃ i, S.cell w i

theorem isOpen_openLow (w : List Bool) : IsOpen (S.openLow w) :=
  (isOpen_ball.prod isOpen_ball).sdiff (isClosed_iUnion_of_finite (S.isClosed_cell w))

theorem openLow_subset (w : List Bool) : S.openLow w ⊆ S.lowDom w :=
  sdiff_subset_sdiff_left (prod_mono ball_subset_closedBall subset_rfl)

theorem isOpen_image_openLow (w : List Bool) {O : Set (ℂ × ℂ)} (hO : IsOpen O) :
    IsOpen (S.emb w '' (S.openLow w ∩ O)) := by
  have h : S.openLow w ∩ O ⊆ S.dom w :=
    inter_subset_left.trans ((S.openLow_subset w).trans (S.lowDom_subset_dom w))
  exact Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl ((S.isOpen_openLow w).inter hO)
    ((S.continuousOn_emb w).mono h) ((S.injOn_emb w).mono h)

/-- The union of the regions of a stage. -/
def stageRegions (n : ℕ) : Set (ℂ × ℂ) := ⋃ k : T.StageIndex (n + 1), S.region k.1.1 k.2

theorem isClosed_stageRegions (n : ℕ) : IsClosed (S.stageRegions n) :=
  isClosed_iUnion_of_finite fun _ => (S.isCompact_region _ _).isClosed

theorem mem_stageRegions {n : ℕ} {w : List Bool} (hw : w.length = n + 1) {i : T.Index w}
    {p : ℂ × ℂ} (hp : p ∈ S.region w i) : p ∈ S.stageRegions n :=
  mem_iUnion.2 ⟨⟨⟨w, hw⟩, i⟩, hp⟩

theorem stageRegions_subset_succ (n : ℕ) : S.stageRegions (n + 1) ⊆ S.stageRegions n := by
  refine iUnion_subset fun k => ?_
  obtain ⟨⟨w, hw⟩, i⟩ := k
  obtain ⟨x, u, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
  obtain ⟨j, -, hj⟩ := S.nested_cell x u i
  exact fun p hp => S.mem_stageRegions (by simpa using hw) (interior_subset (hj hp))

/-- The part of a gap that a stage knows. -/
def stageGap (n : ℕ) : HoleIndex T → Set (ℂ × ℂ)
  | none => (closedBall 0 2 ×ˢ closedBall 0 1)ᶜ \ S.stageRegions n
  | some none => S.emb (List.replicate (n + 1) false) ''
      (S.openLow (List.replicate (n + 1) false) ∩ ball 0 (1 / 2) ×ˢ univ) \ S.stageRegions n
  | some (some ⟨v, i⟩) =>
    if v.length ≤ n then S.emb (upperEdge n v) '' (S.openLow (upperEdge n v) ∩ S.openCell v i) \
      (S.sheet (lowerEdge n v) ∪ S.stageRegions n)
    else ∅

theorem mem_stageGap {n : ℕ} {v : List Bool} {i : T.Index v} {p : ℂ × ℂ}
    (hp : p ∈ S.stageGap n (some (some ⟨v, i⟩))) :
    v.length ≤ n ∧ p ∈ S.emb (upperEdge n v) '' (S.openLow (upperEdge n v) ∩ S.openCell v i) ∧
      p ∉ S.sheet (lowerEdge n v) ∧ p ∉ S.stageRegions n := by
  simp only [stageGap] at hp
  split at hp
  · exact ⟨‹_›, hp.1, fun h => hp.2 (Or.inl h), fun h => hp.2 (Or.inr h)⟩
  · exact hp.elim

theorem mem_stageGap_of {n : ℕ} {v : List Bool} {i : T.Index v} {q : ℂ × ℂ}
    (hv : v.length ≤ n) (hq : q ∈ S.openLow (upperEdge n v)) (hqi : q ∈ S.openCell v i)
    (hs : S.emb (upperEdge n v) q ∉ S.sheet (lowerEdge n v))
    (hr : S.emb (upperEdge n v) q ∉ S.stageRegions n) :
    S.emb (upperEdge n v) q ∈ S.stageGap n (some (some ⟨v, i⟩)) := by
  simp only [stageGap, if_pos hv]
  exact ⟨⟨q, ⟨hq, hqi⟩, rfl⟩, fun h => h.elim hs hr⟩

theorem isOpen_stageGap (n : ℕ) : ∀ k, IsOpen (S.stageGap n k)
  | none => (isClosed_closedBall.prod isClosed_closedBall).isOpen_compl.sdiff
      (S.isClosed_stageRegions n)
  | some none => (S.isOpen_image_openLow _ (isOpen_ball.prod isOpen_univ)).sdiff
      (S.isClosed_stageRegions n)
  | some (some ⟨v, i⟩) => by
    simp only [stageGap]
    split
    · exact (S.isOpen_image_openLow _ (S.isOpen_openCell v i)).sdiff
        ((S.isCompact_sheet _).isClosed.union (S.isClosed_stageRegions n))
    · exact isOpen_empty

theorem stageGap_some_none_subset (n : ℕ) :
    S.stageGap n (some none) ⊆ S.below (List.replicate (n + 1) false) :=
  sdiff_subset.trans (image_mono (inter_subset_left.trans (S.openLow_subset _)))

theorem stageGap_subset_below (n : ℕ) (v : List Bool) (i : T.Index v) :
    S.stageGap n (some (some ⟨v, i⟩)) ⊆ S.below (upperEdge n v) := fun _ hp =>
  image_mono (inter_subset_left.trans (S.openLow_subset _)) (S.mem_stageGap hp).2.1

theorem stageGap_subset_handle (n : ℕ) (k : Option (Σ w, T.Index w)) :
    S.stageGap n (some k) ⊆ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) (3 / 4) := by
  have h : ∀ w, S.below w ⊆ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) (3 / 4) := fun w => by
    rintro _ ⟨q, hq, rfl⟩
    exact S.emb_mem_handle (S.lowDom_subset_dom w hq)
  rcases k with _ | ⟨v, i⟩
  · exact (S.stageGap_some_none_subset n).trans (h _)
  · exact (S.stageGap_subset_below n v i).trans (h _)

theorem stageGap_avoid (n : ℕ) : ∀ k, Disjoint (S.stageGap n k) (S.stageRegions n)
  | none => disjoint_sdiff_left
  | some none => disjoint_sdiff_left
  | some (some ⟨_, _⟩) => disjoint_left.2 fun _ hp => (S.mem_stageGap hp).2.2.2

/-- The first word above a hole is below the words on its upper side. -/
theorem below_upperEdge_subset {n : ℕ} {v y : List Bool} (hl : y.length + v.length = n) :
    S.below (upperEdge n v) ⊆ S.below (y ++ true :: v) := by
  rw [upperEdge, show n - v.length = y.length by omega]
  exact S.below_first_subset y (true :: v)

/-- The last word below a hole is above the words on its lower side. -/
theorem sheet_subset_lowerEdge {n : ℕ} {v y : List Bool} (hl : y.length + v.length = n) :
    S.sheet (y ++ false :: v) ⊆ S.sheet (lowerEdge n v) := by
  rw [lowerEdge, show n - v.length = y.length by omega]
  exact S.sheet_subset_last y (false :: v)

theorem below_first_subset_lowerEdge {n : ℕ} {v : List Bool} (hv : v.length ≤ n) :
    S.below (List.replicate (n + 1) false) ⊆ S.below (lowerEdge n v) := by
  have h := S.below_first_subset (lowerEdge n v) []
  rwa [length_lowerEdge hv, List.append_nil, List.append_nil] at h

/-- Different gaps of one stage are disjoint. -/
theorem disjoint_stageGap (n : ℕ) : Pairwise (Disjoint on S.stageGap n) := by
  have hout : ∀ k, Disjoint (S.stageGap n none) (S.stageGap n (some k)) := fun k =>
    disjoint_left.2 fun p hp hp' => hp.1 ⟨(S.stageGap_subset_handle n k hp').1,
      closedBall_subset_closedBall (by norm_num) (S.stageGap_subset_handle n k hp').2⟩
  have hcen : ∀ k, Disjoint (S.stageGap n (some none)) (S.stageGap n (some (some k))) := by
    rintro ⟨v, i⟩
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨hv, -, hs, -⟩ := S.mem_stageGap hp'
    exact hs (S.below_subset_sheet _
      (S.below_first_subset_lowerEdge hv (S.stageGap_some_none_subset n hp)))
  have hlow : ∀ {u y z v v' : List Bool} {i : T.Index v} {j : T.Index v'},
      v = y ++ false :: u → v' = z ++ true :: u →
      Disjoint (S.stageGap n (some (some ⟨v, i⟩))) (S.stageGap n (some (some ⟨v', j⟩))) := by
    intro u y z v v' i j hv hv'
    subst hv hv'
    refine disjoint_left.2 fun p hp hp' => (S.mem_stageGap hp').2.2.1 ?_
    obtain ⟨hy, -, -, -⟩ := S.mem_stageGap hp
    have hu : upperEdge n (y ++ false :: u) =
        (List.replicate (n - (y ++ false :: u).length) false ++ true :: y) ++ false :: u := by
      simp [upperEdge]
    have hw : lowerEdge n (z ++ true :: u) =
        (List.replicate (n - (z ++ true :: u).length) true ++ false :: z) ++ true :: u := by
      simp [lowerEdge]
    have := S.below_subset_sheet _ (S.stageGap_subset_below n _ i hp)
    rw [hu] at this
    rw [hw]
    exact S.below_subset_sheet _ (S.sheet_subset_below u _ _ this)
  have hnest : ∀ {v v' y : List Bool} {x : Bool} {i : T.Index v} {j : T.Index v'},
      v' = y ++ x :: v →
      Disjoint (S.stageGap n (some (some ⟨v, i⟩))) (S.stageGap n (some (some ⟨v', j⟩))) := by
    intro v v' y x i j hv'
    subst hv'
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨hj, -, hs', -⟩ := S.mem_stageGap hp'
    obtain ⟨-, -, hs, -⟩ := S.mem_stageGap hp
    simp only [List.length_append, List.length_cons] at hj
    cases x
    · refine hs (S.sheet_subset_lowerEdge
        (y := List.replicate (n - (y ++ false :: v).length) false ++ true :: y) ?_ ?_)
      · simp only [List.length_append, List.length_replicate, List.length_cons]
        omega
      · have := S.below_subset_sheet _ (S.stageGap_subset_below n _ j hp')
        simpa [upperEdge] using this
    · refine hs' (S.below_subset_sheet _ ?_)
      have := S.below_upperEdge_subset
        (y := List.replicate (n - (y ++ true :: v).length) true ++ false :: y) ?_
        (S.stageGap_subset_below n v i hp)
      · simpa [lowerEdge] using this
      · simp only [List.length_append, List.length_replicate, List.length_cons]
        omega
  rintro (_ | _ | ⟨v, i⟩) (_ | _ | ⟨w, j⟩) hne
  · exact absurd rfl hne
  · exact hout _
  · exact hout _
  · exact (hout _).symm
  · exact absurd rfl hne
  · exact hcen _
  · exact (hout _).symm
  · exact (hcen _).symm
  rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, z, x, rfl, rfl⟩
  · refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨-, ⟨q, ⟨hq, hqi⟩, rfl⟩, -⟩ := S.mem_stageGap hp
    obtain ⟨-, ⟨q', ⟨hq', hqj⟩, he⟩, -⟩ := S.mem_stageGap hp'
    obtain rfl := S.injOn_emb _ (S.lowDom_subset_dom _ (S.openLow_subset _ hq'))
      (S.lowDom_subset_dom _ (S.openLow_subset _ hq)) he
    exact disjoint_left.1 (S.disjoint_cell v fun h => hne (by rw [h]))
      (S.openCell_subset _ _ hqi) (S.openCell_subset _ _ hqj)
  · obtain ⟨y, x, rfl⟩ : ∃ y' x, y = y' ++ [x] := ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
    exact (hnest (List.append_assoc _ _ _)).symm
  · obtain ⟨y, x, rfl⟩ : ∃ y' x, y = y' ++ [x] := ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
    exact hnest (List.append_assoc _ _ _)
  · cases x
    · exact hlow (List.append_assoc _ _ _) (List.append_assoc _ _ _)
    · exact (hlow (List.append_assoc _ _ _) (List.append_assoc _ _ _)).symm

/-- Near the rim and above the levels the map of the design is the identity. -/
theorem mem_design_of_outer {z : ℂ × ℂ} (h1 : ‖z.1‖ ≤ 2) (h2 : ‖z.2‖ ≤ 1)
    (h : 1 / 2 ≤ ‖z.1‖ ∨ 3 / 4 ≤ ‖z.2‖) :
    z ∈ handleDesign T \ handleEnds T ∧ S.toFun z = z := by
  have key : ∀ x : SolidTorus ℂ × unitInterval, polar x = z → ∀ (w : List Bool) (i : T.Index w),
      x.1 ∈ T.openTorus w i → 1 ≤ (x.2 : ℝ) := by
    intro x hx w i hi
    have hn : ‖z.1‖ < 1 / 2 := hx ▸ S.norm_fst_openTorus hi
    have := h.resolve_left (not_le.2 hn)
    rw [← hx, norm_polar_snd] at this
    linarith
  refine ⟨⟨⟨⟨mem_closedBall_zero_iff.2 h1, mem_closedBall_zero_iff.2 h2⟩, ?_⟩, ?_⟩,
    S.toFun_eq_self (h.imp_right Or.inl)⟩
  · rintro (⟨ha, hb⟩ | ⟨x, hx, hxz⟩)
    · rw [mem_ball_zero_iff] at ha hb
      rcases h with h | h <;> linarith
    · rw [mem_compl_iff, LevelTori.mem_design_iff] at hx
      push Not at hx
      obtain ⟨w, i, hi, hs⟩ := hx
      linarith [key x hxz w i hi, hs.2, (levelAt_mem_Icc w
        (right_mem_Icc.2 zero_le_one)).2, (levelAt_strictMono w).monotone
          (show (2 / 3 : ℝ) ≤ 1 by norm_num)]
  · rintro ⟨x, hx, hxz⟩
    obtain ⟨⟨⟨w, hw⟩, i⟩, -, hi, hs⟩ := hx 1
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hw
    cases b
    · have h1 := key x hxz _ i hi
      have h2 := hs.2
      simp [levelAt] at h2
      linarith
    · exact S.isEmpty_true.false i

/-- With the design, the gaps of a stage cover what lies outside its regions. -/
theorem stageGap_cover (n : ℕ) {p : ℂ × ℂ} (hp : p ∉ S.stageRegions n) :
    p ∈ S.toFun '' (handleDesign T \ handleEnds T) ∨ ∃ k, p ∈ S.stageGap n k := by
  by_cases hH : p ∈ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) 1
  swap
  · exact Or.inr ⟨none, hH, hp⟩
  by_cases h34 : 3 / 4 ≤ ‖p.2‖
  · obtain ⟨hd, he⟩ := S.mem_design_of_outer (mem_closedBall_zero_iff.1 hH.1)
      (mem_closedBall_zero_iff.1 hH.2) (Or.inr h34)
    exact Or.inl ⟨p, hd, he⟩
  push Not at h34
  have key : ∀ m (v : List Bool), v.length + m = n + 1 →
      p ∈ S.sheet (List.replicate m true ++ v) → p ∉ S.below (List.replicate m false ++ v) →
      p ∈ S.toFun '' (handleDesign T \ handleEnds T) ∨ ∃ k, p ∈ S.stageGap n k := by
    intro m
    induction m with
    | zero =>
      intro v hv ⟨q, hq, hqp⟩ hnl
      simp only [List.replicate_zero, List.nil_append] at hq hqp hnl
      by_cases hb : bottomRadius v ≤ ‖q.2‖
      · exact Or.inl ⟨q, S.band_subset v ⟨hq, hb⟩, (S.toFun_eq ⟨hq, hb⟩).trans hqp⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h => hnl
          ⟨q, ⟨⟨hq.1.1, mem_ball_zero_iff.2 (not_le.1 hb)⟩, h⟩, hqp⟩)
        exact absurd (S.mem_stageRegions (by omega) (S.emb_mem_region hq hi)) (hqp ▸ hp)
    | succ m ih =>
      intro v hv hS hnl
      rw [replicate_succ_append] at hS hnl
      by_cases h1 : p ∈ S.below (List.replicate m false ++ true :: v)
      swap
      · exact ih (true :: v) (by simp; omega) hS h1
      by_cases h2 : p ∈ S.sheet (List.replicate m true ++ false :: v)
      · exact ih (false :: v) (by simp; omega) h2 hnl
      have hn : n - v.length = m := by omega
      obtain ⟨q, hq, hqp⟩ := h1
      have hq2 : ‖q.2‖ < bottomRadius (true :: v) :=
        bottomRadius_replicate_false (true :: v) m ▸ mem_ball_zero_iff.1 hq.1.2
      by_cases hc : ∃ i, q ∈ S.openCell v i
      · obtain ⟨i, hi⟩ := hc
        refine Or.inr ⟨some (some ⟨v, i⟩), ?_⟩
        rw [← hqp, ← hn]
        refine S.mem_stageGap_of (by omega) ⟨⟨mem_ball_zero_iff.2 ?_, ?_⟩, ?_⟩ hi ?_ ?_
        · linarith [S.norm_fst_lt (S.openCell_subset v i hi)]
        · rw [mem_ball_zero_iff, bottomRadius_upperEdge]; exact hq2
        · rw [upperEdge, hn]; exact hq.2
        · rw [upperEdge, lowerEdge, hn, hqp]; exact h2
        · rw [upperEdge, hn, hqp]; exact hp
      · have hbv : bottomRadius (true :: v) ≤ topRadius v :=
          (bottomRadius_lt_topRadius _).le.trans_eq (topRadius_cons_true v)
        have hqd : q ∈ S.dom v := ⟨⟨hq.1.1, mem_closedBall_zero_iff.2 (hq2.le.trans hbv)⟩,
          fun h => hc (mem_iUnion.1 h)⟩
        have he : S.emb (List.replicate m false ++ true :: v) q = S.emb v q := by
          have h : ‖q.2‖ ≤ topRadius (List.replicate m false ++ true :: v) :=
            (mem_ball_zero_iff.1 hq.1.2).le.trans (bottomRadius_lt_topRadius _).le
          have := S.emb_append (List.replicate m false ++ [true]) v hqd (by simpa using h)
          simpa using this
        rw [he] at hqp
        by_cases hb : bottomRadius v ≤ ‖q.2‖
        · exact Or.inl ⟨q, S.band_subset v ⟨hqd, hb⟩, (S.toFun_eq ⟨hqd, hb⟩).trans hqp⟩
        · have hlo : ‖q.2‖ ≤ topRadius (List.replicate m true ++ false :: v) := by
            rw [topRadius_replicate_true]
            refine (not_le.1 hb).le.trans ?_
            rw [← bottomRadius_cons_false v]
            exact (bottomRadius_lt_topRadius _).le
          have e := S.emb_append (List.replicate m true ++ [false]) v hqd (by simpa using hlo)
          simp only [List.append_assoc, List.singleton_append] at e
          refine absurd ⟨q, ?_, e.trans hqp⟩ h2
          have hd := S.mem_dom_append (y := List.replicate m true ++ [false]) hqd
            (by simpa using hlo)
          simpa using hd
  have hroot : p ∈ S.sheet (List.replicate (n + 1) true ++ []) := by
    have hp' : p ∈ S.dom [true] := by
      have : IsEmpty (T.Index [true]) := S.isEmpty_true
      refine ⟨⟨hH.1, mem_closedBall_zero_iff.2 (h34.le.trans_eq ?_)⟩,
        fun h => (mem_iUnion.1 h).elim fun i _ => isEmptyElim i⟩
      simp [topRadius, sheetRadius, levelAt]
      norm_num
    rw [replicate_succ_append]
    exact S.sheet_subset_sheet_last _ n ⟨p, hp', S.emb_true hp'⟩
  by_cases hlow : p ∈ S.below (List.replicate (n + 1) false ++ [])
  swap
  · exact key (n + 1) [] (by simp) hroot hlow
  rw [List.append_nil] at hlow
  obtain ⟨q, hq, hqp⟩ := hlow
  have hb : bottomRadius (List.replicate (n + 1) false) = 1 / 4 := by
    have := bottomRadius_replicate_false [] (n + 1)
    rw [List.append_nil] at this
    rw [this]
    simp [bottomRadius, sheetRadius, levelAt]
  by_cases ha : ‖q.1‖ < 1 / 2
  · exact Or.inr ⟨some none, ⟨q, ⟨⟨⟨mem_ball_zero_iff.2 (by linarith), hq.1.2⟩, hq.2⟩,
      ⟨mem_ball_zero_iff.2 ha, mem_univ _⟩⟩, hqp⟩, hp⟩
  · have hq2 : ‖q.2‖ < 1 / 4 := hb ▸ mem_ball_zero_iff.1 hq.1.2
    obtain ⟨hd, he⟩ := S.mem_design_of_outer (mem_closedBall_zero_iff.1 hq.1.1) (by linarith)
      (Or.inl (not_lt.1 ha))
    refine Or.inl ⟨q, hd, ?_⟩
    rw [he, ← hqp, S.emb_eq_self (S.lowDom_subset_dom _ hq) (Or.inl (not_lt.1 ha))]

/-- A point of the design off the ends goes to a region of a stage or to the band of a word of at
most the length of that stage. -/
theorem toFun_mem_or_band (n : ℕ) {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.band w) :
    S.emb w z ∈ S.stageRegions n ∨
      ∃ w' : List Bool, w'.length ≤ n + 1 ∧ z ∈ S.band w' ∧ S.emb w z = S.emb w' z := by
  by_cases hl : w.length ≤ n + 1
  · exact Or.inr ⟨w, hl, hz, rfl⟩
  obtain ⟨y, w', rfl, hw'⟩ : ∃ y w' : List Bool, w = y ++ w' ∧ w'.length = n + 1 :=
    ⟨_, _, (List.take_append_drop (w.length - (n + 1)) w).symm, by simp; omega⟩
  by_cases h : z ∈ S.dom w'
  · exact Or.inr ⟨w', hw'.le, ⟨h, (bottomRadius_le_append y w').trans hz.2⟩,
      S.emb_append y w' h (S.norm_snd_le_of_mem_dom hz.1)⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h' => h ⟨⟨hz.1.1.1, mem_closedBall_zero_iff.2
    ((S.norm_snd_le_of_mem_dom hz.1).trans (topRadius_append_le y w'))⟩, h'⟩)
  exact Or.inl (S.mem_stageRegions hw' (S.emb_mem_append y w'
    (fun hy => by subst hy; exact h hz.1) i ⟨S.openCell_subset _ _ hi, hz.1⟩))

/-- The gaps miss the image of the design. -/
theorem disjoint_stageGap_image (n : ℕ) (k : HoleIndex T) :
    Disjoint (S.stageGap n k) (S.toFun '' (handleDesign T \ handleEnds T)) := by
  refine disjoint_left.2 ?_
  rintro p hp ⟨z, hz, rfl⟩
  rcases S.design_cases hz with ⟨w₀, hw₀⟩ | ⟨hl, ha, he⟩ | ⟨hb, he⟩
  · rw [S.toFun_eq hw₀] at hp
    rcases S.toFun_mem_or_band n hw₀ with h | ⟨w, hwl, hw, he⟩
    · exact disjoint_left.1 (S.stageGap_avoid n k) hp h
    rw [he] at hp
    rcases k with _ | _ | ⟨v, i⟩
    · exact hp.1 ⟨(S.emb_mem_handle hw.1).1,
        closedBall_subset_closedBall (by norm_num) (S.emb_mem_handle hw.1).2⟩
    · have h := S.stageGap_some_none_subset n hp
      refine S.notMem_below_of_band hw (n + 1 - w.length) ?_
      have h' := S.below_first_subset (List.replicate (n + 1 - w.length) false ++ w) []
      simp only [List.append_nil, List.length_append, List.length_replicate] at h'
      rw [show n + 1 - w.length + w.length = n + 1 by omega] at h'
      exact h' h
    obtain ⟨hv, ⟨q, ⟨hq, hqi⟩, hqe⟩, hns, -⟩ := S.mem_stageGap hp
    have hb := S.stageGap_subset_below n v i hp
    have hq2 : ‖q.2‖ < bottomRadius (true :: v) :=
      bottomRadius_upperEdge n v ▸ mem_ball_zero_iff.1 hq.1.2
    rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, y', x, rfl, rfl⟩
    · have h := S.eq_of_emb_eq (y := List.replicate (n - v.length) false ++ [true]) (z' := q)
        hw.1 (by simpa [upperEdge] using S.lowDom_subset_dom _ (S.openLow_subset _ hq))
        (by simpa [upperEdge] using hqe)
      exact S.notMem_openCell hw.1 i (h ▸ hqi)
    · have h := S.eq_of_emb_eq
        (y := List.replicate (n - (y ++ w).length) false ++ true :: y) (z' := q) hw.1
        (by simpa [upperEdge] using S.lowDom_subset_dom _ (S.openLow_subset _ hq))
        (by simpa [upperEdge] using hqe)
      obtain ⟨j, hj, -⟩ := S.exists_cell_append y hy w i
      exact S.notMem_openCell hw.1 j (h ▸ hj (S.openCell_subset _ _ hqi))
    · obtain ⟨y, x, rfl⟩ : ∃ y' x, y = y' ++ [x] :=
        ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons] at hw hwl hb hns
      cases x
      · refine hns (S.sheet_subset_lowerEdge
          (y := List.replicate (n - (y.length + v.length)) true ++ y) ?_ ?_)
        · simp only [List.length_append, List.length_replicate]; omega
        · rw [List.append_assoc]
          exact S.sheet_subset_sheet_last _ _ ⟨z, hw.1, rfl⟩
      · refine S.notMem_below_of_band hw (n - (y.length + v.length)) ?_
        rw [← List.append_assoc]
        refine S.below_upperEdge_subset
          (y := List.replicate (n - (y.length + v.length)) false ++ y) ?_ hb
        simp only [List.length_append, List.length_replicate]; omega
    · simp only [List.append_assoc, List.singleton_append] at hw hwl hp hns hb hv
      cases x
      · refine S.notMem_below_of_band hw
          (n + 1 - (y' ++ (!false) :: u).length) ?_
        rw [← List.append_assoc, Bool.not_false]
        refine S.sheet_subset_below u
          (List.replicate (n - (y ++ false :: u).length) false ++ true :: y) _
          (S.below_subset_sheet _ ?_)
        simpa [upperEdge] using hb
      · refine hns ?_
        have h := S.sheet_subset_sheet_last _ (n + 1 - (y' ++ (!true) :: u).length)
          ⟨z, hw.1, rfl⟩
        rw [← List.append_assoc, Bool.not_true] at h
        have := S.below_subset_sheet _ (S.sheet_subset_below u _
          (List.replicate (n - (y ++ true :: u).length) true ++ false :: y) h)
        simpa [lowerEdge] using this
  · rw [he] at hp
    have hz0 : S.emb [] z = z := S.emb_nil (S.lowDom_subset_dom _ hl)
    have hzl : ∀ w, z ∈ S.below w := fun w => by
      obtain ⟨h1, h2⟩ := S.lowDom_append (y := w) hl
      rw [List.append_nil] at h1 h2
      exact ⟨z, h1, h2.trans hz0⟩
    rcases k with _ | _ | ⟨v, i⟩
    · exact hp.1 ⟨hz.1.1.1, hz.1.1.2⟩
    · obtain ⟨q, ⟨hq, hqa⟩, hqe⟩ := hp.1
      obtain ⟨h1, h2⟩ := S.lowDom_append (y := List.replicate (n + 1) false) hl
      rw [List.append_nil] at h1 h2
      obtain rfl := S.injOn_emb _ (S.lowDom_subset_dom _ (S.openLow_subset _ hq))
        (S.lowDom_subset_dom _ h1) (hqe.trans (h2.trans hz0).symm)
      linarith [mem_ball_zero_iff.1 hqa.1]
    · exact (S.mem_stageGap hp).2.2.1 (S.below_subset_sheet _ (hzl _))
  · rw [he] at hp
    rcases k with _ | k
    · exact hp.1 ⟨hz.1.1.1, hz.1.1.2⟩
    · linarith [mem_closedBall_zero_iff.1 (S.stageGap_subset_handle n k hp).2]

/-- The gaps grow with the stage. -/
theorem stageGap_mono (n : ℕ) (k : HoleIndex T) : S.stageGap n k ⊆ S.stageGap (n + 1) k := by
  rcases k with _ | _ | ⟨v, i⟩
  · exact sdiff_subset_sdiff_right (S.stageRegions_subset_succ n)
  · rintro _ ⟨⟨q, ⟨hq, hqa⟩, rfl⟩, hr⟩
    obtain ⟨h1, h2⟩ := S.lowDom_append (y := [false]) (S.openLow_subset _ hq)
    rw [List.singleton_append, ← List.replicate_succ] at h1 h2
    exact ⟨⟨q, ⟨⟨⟨hq.1.1, h1.1.2⟩, h1.2⟩, hqa⟩, h2⟩, fun h => hr (S.stageRegions_subset_succ n h)⟩
  · intro p hp
    obtain ⟨hv, ⟨q, ⟨hq, hqi⟩, rfl⟩, hs, hr⟩ := S.mem_stageGap hp
    obtain ⟨h1, h2⟩ := S.lowDom_append (y := [false]) (S.openLow_subset _ hq)
    rw [List.singleton_append, ← upperEdge_succ hv] at h1 h2
    rw [← h2]
    refine S.mem_stageGap_of (by omega) ⟨⟨hq.1.1, h1.1.2⟩, h1.2⟩ hqi (fun h => ?_)
      (fun h => hr (S.stageRegions_subset_succ n (h2 ▸ h)))
    rw [h2] at h
    obtain ⟨q', hq', he⟩ := h
    rw [lowerEdge_succ hv] at hq' he
    rcases S.emb_mem_sheet_or_region [true] _ hq' with h' | ⟨j, h'⟩
    · exact hs (he ▸ h')
    · exact hr (S.mem_stageRegions (length_lowerEdge hv) (he ▸ h'))

/-- Outside the regions of a stage the gaps do not grow any more. -/
theorem stageGap_stable (n : ℕ) (k : HoleIndex T) :
    S.stageGap (n + 1) k \ S.stageRegions n ⊆ S.stageGap n k := by
  rcases k with _ | _ | ⟨v, i⟩
  · exact fun p hp => ⟨hp.1.1, hp.2⟩
  · rintro _ ⟨⟨⟨q, ⟨hq, hqa⟩, rfl⟩, -⟩, hr⟩
    set u := List.replicate (n + 1) false with hu
    have hd := S.lowDom_subset_dom _ (S.openLow_subset _ hq)
    have hq2 : ‖q.2‖ < bottomRadius u := by
      rw [← bottomRadius_cons_false u]
      exact mem_ball_zero_iff.1 hq.1.2
    rw [List.replicate_succ, ← hu] at hr hd ⊢
    have hc : ∀ j, q ∉ S.cell u j := fun j hj =>
      hr (S.mem_stageRegions (by simp [hu]) (S.emb_mem false u j ⟨hj, hd⟩))
    have hl : q ∈ S.openLow u := ⟨⟨hq.1.1, mem_ball_zero_iff.2 hq2⟩,
      fun h => (mem_iUnion.1 h).elim hc⟩
    have h2 := (S.lowDom_append (y := [false]) (S.openLow_subset _ hl)).2
    rw [List.singleton_append] at h2
    rw [h2] at hr ⊢
    exact ⟨⟨q, ⟨hl, hqa⟩, rfl⟩, hr⟩
  · rintro p ⟨hp, hr⟩
    obtain ⟨hv', ⟨q, ⟨hq, hqi⟩, rfl⟩, hs, -⟩ := S.mem_stageGap hp
    have hd := S.lowDom_subset_dom _ (S.openLow_subset _ hq)
    rcases Nat.lt_or_ge n v.length with hv | hv
    · have hv'' : v.length = n + 1 := by omega
      simp only [upperEdge, hv'', Nat.sub_self, List.replicate_zero, List.nil_append] at hd hr
      exact absurd (S.mem_stageRegions hv'' (S.emb_mem true v i ⟨S.openCell_subset _ _ hqi, hd⟩)) hr
    set u := upperEdge n v with hu
    have hq2 : ‖q.2‖ < bottomRadius u := by
      rw [← bottomRadius_cons_false u, hu, ← upperEdge_succ hv]
      exact mem_ball_zero_iff.1 hq.1.2
    rw [upperEdge_succ hv, ← hu] at hr hd hs ⊢
    have hc : ∀ j, q ∉ S.cell u j := fun j hj =>
      hr (S.mem_stageRegions (length_upperEdge hv) (S.emb_mem false u j ⟨hj, hd⟩))
    have hl : q ∈ S.openLow u := ⟨⟨hq.1.1, mem_ball_zero_iff.2 hq2⟩,
      fun h => (mem_iUnion.1 h).elim hc⟩
    have h2 := (S.lowDom_append (y := [false]) (S.openLow_subset _ hl)).2
    rw [List.singleton_append] at h2
    rw [h2] at hr hs ⊢
    refine S.mem_stageGap_of hv hl hqi (fun h => hs ?_) hr
    rw [lowerEdge_succ hv]
    exact S.sheet_subset_sheet_last _ 1 h

end SkyscraperTree

end DiscEmbedding
