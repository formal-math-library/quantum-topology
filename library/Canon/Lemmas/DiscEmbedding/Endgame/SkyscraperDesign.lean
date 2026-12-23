/-
The map of the design given by a skyscraper tree.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.SkyscraperTree

/-!
# The design of a skyscraper tree

The band of a word is the part of its model at the levels of the word. The bands, with the band
above the top level and the part beside the central hole below the lowest one, make up the design
off the ends. The embeddings of the tree agree where bands meet, so they give a map of the design
off the ends, and it is injective and continuous.

## Main results

* `DiscEmbedding.SkyscraperTree.toFun_eq`: the map on a band.
* `DiscEmbedding.SkyscraperTree.injOn_toFun`, `DiscEmbedding.SkyscraperTree.continuousOn_toFun`.
-/

open Set Metric Filter Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

theorem norm_polar_snd_eq (x : SolidTorus ℂ × unitInterval) :
    ‖(polar x).2‖ = sheetRadius x.2 := norm_polar_snd x

/-- A level of the interval of a word has radius between those of its ends. -/
theorem sheetRadius_mem {w : List Bool} {s : ℝ} (hs : s ∈ levelInterval w) :
    sheetRadius s ∈ Icc (bottomRadius w) (topRadius w) :=
  ⟨sheetRadius_strictMono.monotone hs.1, sheetRadius_strictMono.monotone hs.2⟩

/-- A point of the interval of a word is in its middle third or the interval of a continuation. -/
theorem levelInterval_cases {w : List Bool} {s : ℝ} (hs : s ∈ levelInterval w) :
    s ∈ levelInterval (false :: w) ∨ s ∈ levelGap w ∨ s ∈ levelInterval (true :: w) := by
  obtain ⟨t, ht, rfl⟩ := exists_of_mem_levelInterval hs
  have hm := levelAt_strictMono w
  simp only [levelInterval, levelGap, levelAt, mem_Icc, mem_Ioo, if_true, if_false,
    Bool.false_eq_true, hm.le_iff_le, hm.lt_iff_lt]
  rcases le_or_gt t (1 / 3) with h | h
  · exact Or.inl ⟨by linarith [ht.1], by linarith⟩
  rcases lt_or_ge t (2 / 3) with h' | h'
  · exact Or.inr (Or.inl ⟨h, h'⟩)
  · exact Or.inr (Or.inr ⟨by linarith, by linarith [ht.2]⟩)

variable {T : LevelTori ℂ (SolidTorus ℂ)}

namespace SkyscraperTree

variable (S : SkyscraperTree T)

/-- The band of a word: its model at the levels of the word. -/
def band (w : List Bool) : Set (ℂ × ℂ) := S.dom w ∩ {z | bottomRadius w ≤ ‖z.2‖}

theorem band_subset_dom (w : List Bool) : S.band w ⊆ S.dom w := inter_subset_left

theorem isClosed_band (w : List Bool) : IsClosed (S.band w) :=
  (S.isCompact_dom w).isClosed.inter (isClosed_le continuous_const continuous_snd.norm)

include S in
/-- The tori of the empty word lie over the inner half of the disc. -/
theorem norm_fst_openTorus {w : List Bool} {i : T.Index w} {y : SolidTorus ℂ}
    (hy : y ∈ T.openTorus w i) : ‖(y.1 : ℂ)‖ < 1 / 2 := by
  let s : unitInterval := ⟨levelAt w 0, levelAt_mem_Icc w (by norm_num)⟩
  exact S.norm_fst_lt (z := polar (y, s)) (S.openCell_subset w i
    ((S.openCell_level w i (y, s) (mem_levelInterval (by norm_num))).2 hy))

/-- Near the rim, and for the words of the upper half, the embeddings are the identity. -/
theorem emb_eq_self {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.dom w)
    (h : 1 / 2 ≤ ‖z.1‖ ∨ ∃ y, w = y ++ [true]) : S.emb w z = z := by
  rcases h with h | ⟨y, rfl⟩
  · have hz' : z ∈ S.dom [] := by
      refine ⟨⟨hz.1.1, mem_closedBall_zero_iff.2 ((S.norm_snd_le_of_mem_dom hz).trans ?_)⟩,
        fun hc => ?_⟩
      · simpa using topRadius_append_le w []
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
        linarith [S.norm_fst_lt (S.openCell_subset [] i hi)]
    have e := S.emb_append w [] hz' (by simpa using S.norm_snd_le_of_mem_dom hz)
    rw [List.append_nil] at e
    exact e.trans (S.emb_nil hz')
  · have : IsEmpty (T.Index [true]) := S.isEmpty_true
    have hz' : z ∈ S.dom [true] := ⟨⟨hz.1.1, mem_closedBall_zero_iff.2
      ((S.norm_snd_le_of_mem_dom hz).trans (topRadius_append_le y [true]))⟩,
      fun hc => (mem_iUnion.1 hc).elim fun i _ => isEmptyElim i⟩
    exact (S.emb_append y [true] hz' (S.norm_snd_le_of_mem_dom hz)).trans (S.emb_true hz')

/-- The images of all models lie in the closed handle up to the top level. -/
theorem emb_mem_handle {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.dom w) :
    S.emb w z ∈ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) (3 / 4) := by
  have hH : ∀ {v : List Bool} {q : ℂ × ℂ}, q ∈ S.dom v →
      q ∈ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) (3 / 4) := fun {v q} hq =>
    ⟨hq.1.1, mem_closedBall_zero_iff.2
      ((S.norm_snd_le_of_mem_dom hq).trans (topRadius_le_three_quarters v))⟩
  rcases eq_or_ne w [] with rfl | hw
  · rw [S.emb_nil hz]
    exact hH hz
  obtain ⟨y, x, rfl⟩ : ∃ y x, w = y ++ [x] := ⟨_, _, (List.dropLast_append_getLast hw).symm⟩
  cases x
  · obtain ⟨q, hq, he⟩ := S.emb_mem_lowDom (y' := []) hz
    simp only [List.nil_append] at hq he
    rw [S.emb_eq_self (S.lowDom_subset_dom _ hq) (Or.inr ⟨[], rfl⟩)] at he
    rw [← he]
    exact hH (S.lowDom_subset_dom _ hq)
  · rw [S.emb_eq_self hz (Or.inr ⟨y, rfl⟩)]
    exact hH hz

/-- The regions of nonempty words lie in the closed handle up to the top level. -/
theorem region_subset_handle {w : List Bool} (hw : w ≠ []) (i : T.Index w) :
    S.region w i ⊆ closedBall (0 : ℂ) 2 ×ˢ closedBall (0 : ℂ) (3 / 4) := by
  obtain ⟨y, x, rfl⟩ : ∃ y x, w = y ++ [x] := ⟨_, _, (List.dropLast_append_getLast hw).symm⟩
  obtain ⟨k, hk⟩ : ∃ k : T.Index [x], S.region (y ++ [x]) i ⊆ S.region [x] k := by
    rcases eq_or_ne y [] with rfl | hy
    · exact ⟨i, subset_rfl⟩
    · obtain ⟨k, -, hk⟩ := S.exists_cell_append y hy [x] i
      exact ⟨k, hk.trans interior_subset⟩
  cases x
  · obtain ⟨j, -, hj⟩ := S.region_below [] k
    refine hk.trans (hj.trans ?_)
    rintro _ ⟨q, hq, rfl⟩
    exact S.emb_mem_handle (S.lowDom_subset_dom _ hq.1)
  · exact (S.isEmpty_true.false k).elim

/-- The bands lie in the design of the handle, off the ends. -/
theorem band_subset (w : List Bool) : S.band w ⊆ handleDesign T \ handleEnds T := by
  rintro z ⟨hz, hb⟩
  have ht := S.norm_snd_le_of_mem_dom hz
  refine ⟨⟨⟨hz.1.1, mem_closedBall_zero_iff.2
    (ht.trans ((topRadius_le_three_quarters w).trans (by norm_num)))⟩, ?_⟩, ?_⟩
  · rintro (⟨-, h⟩ | ⟨x, hx, rfl⟩)
    · linarith [mem_ball_zero_iff.1 h, quarter_le_bottomRadius w,
        show bottomRadius w ≤ ‖z.2‖ from hb]
    · simp only [mem_ofPred_eq, norm_polar_snd_eq] at hb
      rw [norm_polar_snd_eq] at ht
      have hs : (x.2 : ℝ) ∈ levelInterval w :=
        ⟨sheetRadius_strictMono.le_iff_le.1 hb, sheetRadius_strictMono.le_iff_le.1 ht⟩
      rw [mem_compl_iff, LevelTori.mem_design_iff] at hx
      push Not at hx
      obtain ⟨v, i, hyv, hsv⟩ := hx
      have hnot : ∀ j, x.1 ∉ T.openTorus w j := fun j hj =>
        S.notMem_openCell hz j ((S.openCell_level w j x hs).2 hj)
      rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, z', b, rfl, rfl⟩
      · exact hnot i hyv
      · obtain ⟨j, hj⟩ := T.exists_openTorus y hy w i
        exact hnot j (hj (image_subset_range _ _ hyv))
      · exact notMem_levelGap_of_longer hy hs hsv
      · exact disjoint_left.1 (disjoint_levelInterval_branch u y z' b)
          (levelGap_subset_interval _ hsv) hs
  · rintro ⟨x, hx, rfl⟩
    simp only [mem_ofPred_eq, norm_polar_snd_eq] at hb
    rw [norm_polar_snd_eq] at ht
    have hs : (x.2 : ℝ) ∈ levelInterval w :=
      ⟨sheetRadius_strictMono.le_iff_le.1 hb, sheetRadius_strictMono.le_iff_le.1 ht⟩
    obtain ⟨⟨⟨v, hv⟩, j⟩, -, hj, hjs⟩ := hx w.length
    obtain rfl : v = w := eq_of_mem_levelInterval hv hjs hs
    exact S.notMem_openCell hz j ((S.openCell_level v j x hs).2 hj)

/-- A point of the design at the levels that lies in no piece of a length is in a band of a word
of at most that length. -/
theorem exists_band {z : ℂ × ℂ} (hz : z ∈ handleDesign T) (h1 : 1 / 4 ≤ ‖z.2‖)
    (h2 : ‖z.2‖ ≤ 3 / 4) {n : ℕ} (hn : ∀ k : T.StageIndex n, z ∉ handlePiece T k) :
    ∃ w : List Bool, w.length ≤ n ∧ z ∈ S.band w := by
  by_cases hout : 1 / 2 ≤ ‖z.1‖
  · refine ⟨[], Nat.zero_le n, ⟨⟨hz.1.1, mem_closedBall_zero_iff.2 ?_⟩, fun h => ?_⟩, ?_⟩
    · simpa [topRadius, sheetRadius, levelAt] using h2.trans (by norm_num)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      linarith [S.norm_fst_lt (S.openCell_subset [] i hi)]
    · simpa [bottomRadius, sheetRadius, levelAt] using h1
  push Not at hout
  obtain ⟨x, rfl⟩ := mem_range_polar (hout.le.trans (by norm_num)) h1 h2
  have hxd : x ∈ T.design := by_contra fun h => hz.2 (Or.inr ⟨x, h, rfl⟩)
  have hband : ∀ w : List Bool, (x.2 : ℝ) ∈ levelInterval w → (∀ i, x.1 ∉ T.openTorus w i) →
      polar x ∈ S.band w := fun w hs hno =>
    ⟨⟨⟨hz.1.1, mem_closedBall_zero_iff.2 ((norm_polar_snd_eq x).trans_le (sheetRadius_mem hs).2)⟩,
      fun h => (mem_iUnion.1 h).elim fun i hi => hno i ((S.openCell_level w i x hs).1 hi)⟩,
      (sheetRadius_mem hs).1.trans_eq (norm_polar_snd_eq x).symm⟩
  clear hz h1 h2
  induction n with
  | zero =>
    refine ⟨[], le_rfl, hband [] x.2.2 fun i hi => hn ⟨⟨[], rfl⟩, i⟩ ⟨x, ⟨hxd, hi, ?_⟩, rfl⟩⟩
    simp [levelInterval, levelAt]
  | succ n ih =>
    by_cases hp : ∀ k : T.StageIndex n, polar x ∉ handlePiece T k
    · obtain ⟨w, hw, hwb⟩ := ih hp
      exact ⟨w, hw.trans n.le_succ, hwb⟩
    push Not at hp
    obtain ⟨⟨⟨v, hv⟩, j⟩, x', hx', he⟩ := hp
    obtain rfl := injective_polar he
    obtain ⟨-, hj, hs⟩ := hx'
    have hkid : ∀ b, (x'.2 : ℝ) ∈ levelInterval (b :: v) →
        ∃ w : List Bool, w.length ≤ n + 1 ∧ polar x' ∈ S.band w := fun b hb =>
      ⟨b :: v, by simp [hv], hband _ hb fun i hi =>
        hn ⟨⟨b :: v, by simp [hv]⟩, i⟩ ⟨x', ⟨hxd, hi, hb⟩, rfl⟩⟩
    rcases levelInterval_cases hs with h | h | h
    · exact hkid false h
    · exact absurd h ((LevelTori.mem_design_iff T).1 hxd v j hj)
    · exact hkid true h

open scoped Classical in
/-- The map of the design off the ends. -/
noncomputable def toFun (z : ℂ × ℂ) : ℂ × ℂ :=
  if h : ∃ w, z ∈ S.band w then S.emb h.choose z else z

/-- Two bands meet only for comparable words. -/
theorem not_band_branch {u y y' : List Bool} {z : ℂ × ℂ} (h : z ∈ S.band (y ++ false :: u)) :
    z ∉ S.band (y' ++ true :: u) := fun h' => by
  linarith [(S.norm_snd_le_of_mem_dom h.1).trans (topRadius_append_le y (false :: u)),
    topRadius_false_lt_bottomRadius_true u,
    (bottomRadius_le_append y' (true :: u)).trans
      (show bottomRadius (y' ++ true :: u) ≤ ‖z.2‖ from h'.2)]

theorem toFun_eq {w : List Bool} {z : ℂ × ℂ} (hz : z ∈ S.band w) : S.toFun z = S.emb w z := by
  have hex : ∃ v, z ∈ S.band v := ⟨w, hz⟩
  rw [toFun, dif_pos hex]
  have hv := hex.choose_spec
  generalize hex.choose = v at hv ⊢
  rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, y', x, rfl, rfl⟩
  · rfl
  · exact S.emb_append y w hz.1 (S.norm_snd_le_of_mem_dom hv.1)
  · exact (S.emb_append y v hv.1 (S.norm_snd_le_of_mem_dom hz.1)).symm
  · simp only [List.append_assoc, List.singleton_append] at hv hz ⊢
    cases x
    · exact absurd hz (S.not_band_branch hv)
    · exact absurd hv (S.not_band_branch hz)

/-- Beside the central hole, near the rim and above the levels the map is the identity. -/
theorem toFun_eq_self {z : ℂ × ℂ} (h : 1 / 2 ≤ ‖z.1‖ ∨ 3 / 4 ≤ ‖z.2‖ ∨ ‖z.2‖ < 1 / 4) :
    S.toFun z = z := by
  by_cases hex : ∃ w, z ∈ S.band w
  swap
  · rw [toFun, dif_neg hex]
  obtain ⟨w, hw⟩ := hex
  rw [S.toFun_eq hw]
  rcases h with h | h | h
  · exact S.emb_eq_self hw.1 (Or.inl h)
  · rcases eq_or_ne w [] with rfl | hne
    · exact S.emb_nil hw.1
    obtain ⟨y, x, rfl⟩ : ∃ y x, w = y ++ [x] := ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
    cases x
    · have := ((S.norm_snd_le_of_mem_dom hw.1).trans (topRadius_append_le y [false]))
      simp only [topRadius, sheetRadius, levelAt] at this
      norm_num at this
      linarith
    · exact S.emb_eq_self hw.1 (Or.inr ⟨y, rfl⟩)
  · linarith [quarter_le_bottomRadius w, show bottomRadius w ≤ ‖z.2‖ from hw.2]

/-- A point of the design below the levels is beside the central hole. -/
theorem half_le_of_below {z : ℂ × ℂ} (hz : z ∈ handleDesign T) (h : ‖z.2‖ < 1 / 4) :
    1 / 2 ≤ ‖z.1‖ :=
  not_lt.1 fun h' => hz.2 (Or.inl ⟨mem_ball_zero_iff.2 h', mem_ball_zero_iff.2 h⟩)

/-- The three kinds of points of the design off the ends. -/
theorem design_cases {z : ℂ × ℂ} (hz : z ∈ handleDesign T \ handleEnds T) :
    (∃ w, z ∈ S.band w) ∨ (z ∈ S.lowDom [] ∧ 1 / 2 ≤ ‖z.1‖ ∧ S.toFun z = z) ∨
      (3 / 4 < ‖z.2‖ ∧ S.toFun z = z) := by
  rcases lt_or_ge ‖z.2‖ (1 / 4) with h | h
  · have ha := half_le_of_below hz.1 h
    refine Or.inr (Or.inl ⟨⟨⟨hz.1.1.1, mem_ball_zero_iff.2 ?_⟩, fun hc => ?_⟩, ha,
      S.toFun_eq_self (Or.inl ha)⟩)
    · simpa [bottomRadius, sheetRadius, levelAt] using h
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hc
      linarith [S.norm_fst_lt hi]
  rcases le_or_gt ‖z.2‖ (3 / 4) with h' | h'
  swap
  · exact Or.inr (Or.inr ⟨h', S.toFun_eq_self (Or.inr (Or.inl h'.le))⟩)
  obtain ⟨n, hn⟩ : ∃ n, ∀ k : T.StageIndex n, z ∉ handlePiece T k := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨_, _⟩, x, -, rfl⟩ := hc 0
    refine hz.2 ⟨x, fun n => ?_, rfl⟩
    obtain ⟨k, x', hx', he⟩ := hc n
    exact ⟨k, injective_polar he ▸ hx'⟩
  obtain ⟨w, -, hw⟩ := S.exists_band hz.1 h h' hn
  exact Or.inl ⟨w, hw⟩

/-- The map of the design off the ends is injective. -/
theorem injOn_toFun : InjOn S.toFun (handleDesign T \ handleEnds T) := by
  have hband : ∀ {z z' : ℂ × ℂ}, (∃ w, z ∈ S.band w) →
      z' ∈ handleDesign T \ handleEnds T → S.toFun z = S.toFun z' → z' = z := by
    rintro z z' ⟨w, hw⟩ hz' he
    rw [S.toFun_eq hw] at he
    rcases S.design_cases hz' with ⟨v, hv⟩ | ⟨hl, -, hs⟩ | ⟨hb, hs⟩
    · rw [S.toFun_eq hv] at he
      rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, y', x, rfl, rfl⟩
      · exact (S.injOn_emb _ hw.1 hv.1 he).symm
      · exact S.eq_of_emb_eq hw.1 hv.1 he.symm
      · exact (S.eq_of_emb_eq hv.1 hw.1 he).symm
      · simp only [List.append_assoc, List.singleton_append] at hv hw he
        cases x
        · obtain ⟨q, hq, hqe⟩ := S.emb_mem_lowDom (y' := y') hv.1
          have := S.injOn_emb _ (S.lowDom_subset_dom _ hq) hw.1 (hqe.trans he.symm)
          rw [this] at hq
          exact absurd (show bottomRadius _ ≤ ‖z.2‖ from hw.2)
            (not_le.2 (mem_ball_zero_iff.1 hq.1.2))
        · obtain ⟨q, hq, hqe⟩ := S.emb_mem_lowDom (y' := y) hw.1
          have := S.injOn_emb _ (S.lowDom_subset_dom _ hq) hv.1 (hqe.trans he)
          rw [this] at hq
          exact absurd (show bottomRadius _ ≤ ‖z'.2‖ from hv.2)
            (not_le.2 (mem_ball_zero_iff.1 hq.1.2))
    · rw [hs, show z' = S.emb [] z' from (S.emb_nil (S.lowDom_subset_dom _ hl)).symm] at he
      exact (S.eq_of_emb_eq (y := w) (w := []) (S.lowDom_subset_dom _ hl)
        (by rw [List.append_nil]; exact hw.1) (by rw [List.append_nil]; exact he)).symm
    · have := S.emb_mem_handle hw.1
      rw [he, hs] at this
      linarith [mem_closedBall_zero_iff.1 this.2]
  intro z hz z' hz' he
  rcases S.design_cases hz with h | ⟨-, -, hs⟩ | ⟨-, hs⟩
  · exact (hband h hz' he).symm
  all_goals rcases S.design_cases hz' with h' | ⟨-, -, hs'⟩ | ⟨-, hs'⟩
  all_goals first
    | exact hband h' hz he.symm
    | rwa [hs, hs'] at he

/-- The map of the design off the ends is continuous. -/
theorem continuousOn_toFun : ContinuousOn S.toFun (handleDesign T \ handleEnds T) := by
  intro z hz
  obtain ⟨n, hn⟩ : ∃ n, ∀ k : T.StageIndex n, z ∉ handlePiece T k := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨_, _⟩, x, -, rfl⟩ := hc 0
    refine hz.2 ⟨x, fun n => ?_, rfl⟩
    obtain ⟨k, x', hx', he⟩ := hc n
    exact ⟨k, injective_polar he ▸ hx'⟩
  set P : Set (ℂ × ℂ) := ⋃ k : T.StageIndex (n + 1), polar ''
    (T.torus k.1.1 k.2 ×ˢ ((fun s : unitInterval => (s : ℝ)) ⁻¹' levelInterval k.1.1)) with hP
  have hPc : IsClosed P := isClosed_iUnion_of_finite fun k =>
    (((T.isCompact_torus _ _).prod ((isClosed_Icc.preimage continuous_subtype_val).isCompact)).image
      continuous_polar).isClosed
  have hzP : z ∉ P := by
    intro h
    obtain ⟨⟨⟨v, hv⟩, j⟩, x, ⟨hxt, hxs⟩, rfl⟩ := mem_iUnion.1 h
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv
    obtain ⟨i, hi⟩ := T.nested v b j
    refine hn ⟨⟨v, by simpa using hv⟩, i⟩ ⟨x, ⟨?_, hi (image_subset_range _ _ hxt),
      levelInterval_append_subset [b] v hxs⟩, rfl⟩
    exact by_contra fun hd => hz.1.2 (Or.inr ⟨x, hd, rfl⟩)
  let A : Option (Option {w : List Bool // w.length ≤ n + 1}) → Set (ℂ × ℂ) := fun o =>
    match o with
    | none => {q | 3 / 4 ≤ ‖q.2‖}
    | some none => {q | 1 / 2 ≤ ‖q.1‖}
    | some (some w) => S.band w.1
  have : Finite {w : List Bool // w.length ≤ n + 1} :=
    (List.finite_length_le Bool (n + 1)).to_subtype
  have hcont : ContinuousOn S.toFun (⋃ o, A o) := by
    refine (locallyFinite_of_finite _).continuousOn_iUnion ?_ ?_
    · rintro (_ | _ | w)
      · exact isClosed_le continuous_const continuous_snd.norm
      · exact isClosed_le continuous_const continuous_fst.norm
      · exact S.isClosed_band w.1
    · rintro (_ | _ | w)
      · exact continuousOn_id.congr fun q hq => S.toFun_eq_self (Or.inr (Or.inl hq))
      · exact continuousOn_id.congr fun q hq => S.toFun_eq_self (Or.inl hq)
      · exact ((S.continuousOn_emb w.1).mono (S.band_subset_dom w.1)).congr
          fun q hq => S.toFun_eq hq
  have hsub : ∀ q ∈ handleDesign T \ handleEnds T, q ∉ P → q ∈ ⋃ o, A o := by
    intro q hq hqP
    by_cases ha : 1 / 2 ≤ ‖q.1‖
    · exact mem_iUnion.2 ⟨some none, ha⟩
    by_cases hb : 3 / 4 ≤ ‖q.2‖
    · exact mem_iUnion.2 ⟨none, hb⟩
    push Not at ha hb
    have h1 : 1 / 4 ≤ ‖q.2‖ := not_lt.1 fun h => (half_le_of_below hq.1 h).not_gt ha
    obtain ⟨w, hwl, hw⟩ := S.exists_band hq.1 h1 hb.le (n := n + 1) fun k hk => by
      obtain ⟨x, hx, rfl⟩ := hk
      exact hqP (mem_iUnion.2 ⟨k, x, ⟨T.openTorus_subset_torus _ _ hx.2.1, hx.2.2⟩, rfl⟩)
    exact mem_iUnion.2 ⟨some (some ⟨w, hwl⟩), hw⟩
  exact (hcont z (hsub z hz hzP)).mono_of_mem_nhdsWithin
    (mem_nhdsWithin.2 ⟨Pᶜ, hPc.isOpen_compl, hzP, fun q hq => hsub q hq.2 hq.1⟩)

end SkyscraperTree

end DiscEmbedding
