import Canon.Lemmas.DiscEmbedding.Endgame.DiscHoles

/-!
# A design of the handle laid in `ℂ × ℂ`, with its gaps

The skyscraper side of the endgame is a copy of the design of the standard handle in `ℂ × ℂ`,
standard on the attaching collar, whose complement is cut into open gaps matched with the holes:
the frontier of a gap lies in the copy of the edge of its hole, and the bounded gaps form a null
family. The inner handle has fibre radius `3/8`, the level `1/4`, which no hole meets: every
bounded hole is in it or off it. We show that each gap with the copy of its edge is closed, that
these form a null family, and that what the copy puts inside the inner handle is compact.
-/

open Set Metric Function Topology

namespace DiscEmbedding

open BingWhitehead (SolidTorus torusInterior)

/-- The attaching collar. -/
def collar : Set (ℂ × ℂ) := {x | 1 ≤ ‖x.1‖ ∧ ‖x.1‖ ≤ 2 ∧ ‖x.2‖ ≤ 1}

/-- The inner handle. -/
def innerHandle : Set (ℂ × ℂ) := closedBall 0 1 ×ˢ closedBall 0 (3 / 8)

/-- The interior of the inner handle. -/
def innerInterior : Set (ℂ × ℂ) := ball 0 1 ×ˢ ball 0 (3 / 8)

/-- The boundary of the inner handle with a collar of its attaching circle. -/
def rim : Set (ℂ × ℂ) :=
  innerHandle ∩ {x | ‖x.1‖ = 1 ∨ ‖x.2‖ = 3 / 8 ∨ (3 / 4 ≤ ‖x.1‖ ∧ ‖x.2‖ ≤ 1 / 8)}

theorem mem_innerHandle {x : ℂ × ℂ} (hx : x ∈ innerHandle) : ‖x.1‖ ≤ 1 ∧ ‖x.2‖ ≤ 3 / 8 :=
  ⟨mem_closedBall_zero_iff.1 hx.1, mem_closedBall_zero_iff.1 hx.2⟩

theorem innerInterior_subset : innerInterior ⊆ innerHandle :=
  prod_mono ball_subset_closedBall ball_subset_closedBall

theorem mem_rim_of_notMem_innerInterior {x : ℂ × ℂ} (hx : x ∈ innerHandle)
    (hx' : x ∉ innerInterior) : x ∈ rim := by
  refine ⟨hx, ?_⟩
  obtain ⟨h1, h2⟩ := mem_innerHandle hx
  by_contra hc
  simp only [mem_ofPred_eq, not_or] at hc
  exact hx' ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne h1 hc.1),
    mem_ball_zero_iff.2 (lt_of_le_of_ne h2 hc.2.1)⟩

theorem isCompact_innerHandle : IsCompact innerHandle :=
  (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

theorem isCompact_rim : IsCompact rim :=
  isCompact_innerHandle.inter_right ((isClosed_eq continuous_fst.norm continuous_const).union
    ((isClosed_eq continuous_snd.norm continuous_const).union
      ((isClosed_le continuous_const continuous_fst.norm).inter
        (isClosed_le continuous_snd.norm continuous_const))))

theorem quarter_lt_norm_sub_eye {x : ℂ × ℂ} (hx : ‖x.1‖ < 5 / 4) : 1 / 4 < ‖x - eye‖ := by
  refine lt_of_lt_of_le ?_ (norm_fst_le _)
  rw [Prod.fst_sub, norm_sub_rev]
  linarith [norm_sub_norm_le eye.1 x.1, norm_eye_fst]

theorem mem_collar_of_near {x : ℂ × ℂ} (hx : ‖x - eye‖ ≤ 1 / 4) : x ∈ collar := by
  have h1 : ‖x.1 - eye.1‖ ≤ 1 / 4 := (norm_fst_le (x - eye)).trans hx
  have h2 : ‖x.2 - eye.2‖ ≤ 1 / 4 := (norm_snd_le (x - eye)).trans hx
  rw [show eye.2 = 0 from rfl, sub_zero] at h2
  have h3 := norm_sub_rev x.1 eye.1
  refine ⟨?_, ?_, ?_⟩ <;>
    linarith [norm_sub_norm_le eye.1 x.1, norm_sub_norm_le x.1 eye.1, norm_eye_fst]

/-- The parameters of the level `1/4` in the intervals of the words. -/
theorem parameter_of_levelAt_eq_quarter : ∀ (w : List Bool) {t : ℝ}, levelAt w t = 1 / 4 →
    t = 1 / 4 ∨ t = 3 / 4 ∨ t < 0 ∨ 1 < t
  | [], _, h => Or.inl h
  | b :: w, t, h => by
    have h' := parameter_of_levelAt_eq_quarter w (t := (t + if b then 2 else 0) / 3) h
    cases b <;> simp only [if_true, if_false, Bool.false_eq_true, add_zero] at h' <;>
      rcases h' with h' | h' | h' | h' <;>
      first
        | exact Or.inl (by linarith)
        | exact Or.inr (Or.inl (by linarith))
        | exact Or.inr (Or.inr (Or.inl (by linarith)))
        | exact Or.inr (Or.inr (Or.inr (by linarith)))

/-- The level `1/4` is in no column. -/
theorem levelAt_ne_quarter (w : List Bool) {t : ℝ} (ht : t ∈ column) : levelAt w t ≠ 1 / 4 := by
  intro h
  rcases parameter_of_levelAt_eq_quarter w h with h' | h' | h' | h' <;> linarith [ht.1, ht.2]

/-- The holes of the levels miss the radius `3/8`. -/
theorem norm_polar_snd_ne {T : LevelTori ℂ (SolidTorus ℂ)} {k : Σ w, T.Index w}
    {p : SolidTorus ℂ × unitInterval} (hp : p ∈ T.levelHole k) : ‖(polar p).2‖ ≠ 3 / 8 := by
  intro h
  obtain ⟨q, hq, hqe⟩ := hp
  have hs : levelAt k.1 q.2 = (p.2 : ℝ) := congrArg Prod.snd hqe
  rw [norm_polar_snd] at h
  exact levelAt_ne_quarter k.1 (T.mem_column_of_mem_model hq) (by linarith)

/-- The side of the inner handle is in the design. -/
theorem mem_handleDesign_of_side {T : LevelTori ℂ (SolidTorus ℂ)} {x : ℂ × ℂ} (h1 : ‖x.1‖ ≤ 1)
    (h2 : ‖x.2‖ = 3 / 8) : x ∈ handleDesign T := by
  refine ⟨⟨mem_closedBall_zero_iff.2 (h1.trans one_le_two),
    mem_closedBall_zero_iff.2 (by linarith)⟩, ?_⟩
  rintro (⟨-, hb⟩ | ⟨p, hp, rfl⟩)
  · linarith [mem_ball_zero_iff.1 hb]
  · obtain ⟨k, hk⟩ := T.exists_levelHole hp
    exact norm_polar_snd_ne hk h2

/-- The bounded holes in the inner handle. -/
abbrev InnerHole (T : LevelTori ℂ (SolidTorus ℂ)) : Type :=
  {k : Option (Σ w, T.Index w) // worldHole T (some k) ⊆ innerInterior}

/-- The bounded holes off the inner handle. -/
abbrev OuterHole (T : LevelTori ℂ (SolidTorus ℂ)) : Type :=
  {k : Option (Σ w, T.Index w) // ¬worldHole T (some k) ⊆ innerInterior}

/-- A bounded hole is in the inner handle or off it. -/
theorem disjoint_innerHandle {T : LevelTori ℂ (SolidTorus ℂ)}
    (hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ) (k : OuterHole T) :
    Disjoint (worldHole T (some k.1)) innerHandle := by
  obtain ⟨_ | ⟨w, i⟩, hk⟩ := k
  · exact absurd (prod_mono (closedBall_subset_ball (by norm_num))
      (closedBall_subset_ball (by norm_num))) hk
  have hmono := (levelAt_strictMono w).monotone
  have hlev : ∀ x ∈ worldHole T (some (some ⟨w, i⟩)), ∃ t ∈ column,
      ‖x.2‖ = 1 / 4 + levelAt w t / 2 := by
    rintro x ⟨p, ⟨q, hq, hqe⟩, rfl⟩
    exact ⟨q.2, T.mem_column_of_mem_model hq,
      (norm_polar_snd p).trans (by rw [← show levelAt w q.2 = (p.2 : ℝ) from congrArg Prod.snd hqe])⟩
  by_cases hhi : levelAt w (25 / 36) < 1 / 4
  · refine absurd (fun x hx => ?_) hk
    obtain ⟨t, ht, hxt⟩ := hlev x hx
    exact ⟨mem_ball_zero_iff.2 (norm_lt_of_mem_worldHole hroot hx).1,
      mem_ball_zero_iff.2 (by linarith [hmono ht.2])⟩
  · have hlo : 1 / 4 < levelAt w (11 / 36) := by
      by_contra hc
      obtain ⟨t, ht, hte⟩ := intermediate_value_Icc (show (11 / 36 : ℝ) ≤ 25 / 36 by norm_num)
        (continuous_levelAt w).continuousOn ⟨not_lt.1 hc, not_lt.1 hhi⟩
      exact levelAt_ne_quarter w ht hte
    refine disjoint_left.2 fun x hx hxi => ?_
    obtain ⟨t, ht, hxt⟩ := hlev x hx
    linarith [(mem_innerHandle hxi).2, hmono ht.1]

/-- A union of a compact set and of a null family of bounded sets with frontiers in it is
compact. -/
theorem isCompact_union_of_null {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] {ι : Type*} {A : Set E} (hA : IsCompact A)
    {O : ι → Set E} (hb : ∀ i, Bornology.IsBounded (O i))
    (hnull : ∀ δ > (0 : ℝ), {i | δ ≤ diam (O i)}.Finite) (hfr : ∀ i, frontier (O i) ⊆ A) :
    IsCompact (A ∪ ⋃ i, O i) := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hnear : ∀ i, ∀ y ∈ O i, ∃ a ∈ A, dist y a ≤ diam (O i) := fun i y hy => by
    obtain ⟨a, ha⟩ : (frontier (O i)).Nonempty := nonempty_frontier_iff.2 ⟨⟨y, hy⟩, fun h =>
      NormedSpace.unbounded_univ ℝ E (h ▸ hb i)⟩
    refine ⟨a, hfr i ha, ?_⟩
    rw [← diam_closure]
    exact dist_le_diam_of_mem (hb i).closure (subset_closure hy) (frontier_subset_closure ha)
  have hcl : ∀ i, closure (O i) ⊆ A ∪ ⋃ i, O i := fun i => by
    rw [closure_eq_self_union_frontier]
    exact union_subset ((subset_iUnion O i).trans subset_union_right)
      ((hfr i).trans subset_union_left)
  refine isCompact_of_isClosed_isBounded ?_ ?_
  · refine isClosed_of_closure_subset fun x hx => by_contra fun hxn => ?_
    obtain ⟨ε, hε, hεA⟩ := Metric.isOpen_iff.1 hA.isClosed.isOpen_compl x fun h => hxn (Or.inl h)
    set C := ⋃ i ∈ {i | ε / 2 ≤ diam (O i)}, closure (O i)
    have hxC : x ∉ C := fun h => by
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
      exact hxn (hcl i hi)
    obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.1
      ((hnull _ (half_pos hε)).isClosed_biUnion fun i _ => isClosed_closure).isOpen_compl x hxC
    obtain ⟨y, hy, hyx⟩ := Metric.mem_closure_iff.1 hx _ (lt_min hδ (half_pos hε))
    have hyx' : dist y x < δ ∧ dist y x < ε / 2 :=
      ⟨by rw [dist_comm]; exact hyx.trans_le (min_le_left _ _),
        by rw [dist_comm]; exact hyx.trans_le (min_le_right _ _)⟩
    rcases hy with hy | hy
    · exact hεA (mem_ball.2 (hyx'.2.trans (half_lt_self hε))) hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    by_cases hbig : ε / 2 ≤ diam (O i)
    · exact hδC (mem_ball.2 hyx'.1) (mem_iUnion₂.2 ⟨i, hbig, subset_closure hi⟩)
    · obtain ⟨a, ha, hya⟩ := hnear i y hi
      exact hεA (mem_ball.2 (by linarith [dist_triangle a y x, dist_comm a y])) ha
  · refine (((Bornology.isBounded_biUnion (hnull 1 one_pos)).2 fun i _ => hb i).union
      (hA.isBounded.cthickening (δ := 1))).subset ?_
    rintro y (hy | hy)
    · exact Or.inr (self_subset_cthickening A hy)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    by_cases hbig : (1 : ℝ) ≤ diam (O i)
    · exact Or.inl (mem_iUnion₂.2 ⟨i, hbig, hi⟩)
    · obtain ⟨a, ha, hya⟩ := hnear i y hi
      exact Or.inr (mem_cthickening_of_dist_le y a 1 A ha (by linarith))

/-- A copy of the design of the handle in `ℂ × ℂ`, standard on the collar, with open gaps. -/
structure DesignFilling (T : LevelTori ℂ (SolidTorus ℂ)) where
  /-- The map of the design. -/
  toFun : ℂ × ℂ → ℂ × ℂ
  continuousOn : ContinuousOn toFun (handleDesign T)
  injOn : InjOn toFun (handleDesign T)
  eqOn_collar : EqOn toFun id collar
  /-- The gap of a hole. -/
  gap : HoleIndex T → Set (ℂ × ℂ)
  isOpen_gap : ∀ k, IsOpen (gap k)
  pairwise_disjoint_gap : Pairwise fun k l => Disjoint (gap k) (gap l)
  compl_image : (toFun '' handleDesign T)ᶜ = ⋃ k, gap k
  frontier_gap : ∀ k, frontier (gap k) ⊆ toFun '' (worldHole T k ∩ handleDesign T)
  isBounded_gap : ∀ k, Bornology.IsBounded (gap (some k))
  finite_big_gap : ∀ δ > (0 : ℝ), {k | δ ≤ diam (gap (some k))}.Finite

namespace DesignFilling

variable {T : LevelTori ℂ (SolidTorus ℂ)} (F : DesignFilling T)

/-- A gap with the copy of the edge of its hole. -/
def filled (k : HoleIndex T) : Set (ℂ × ℂ) :=
  F.gap k ∪ F.toFun '' (worldHole T k ∩ handleDesign T)

/-- What the copy puts inside the inner handle. -/
def inside : Set (ℂ × ℂ) :=
  F.toFun '' (handleDesign T ∩ innerHandle) ∪ ⋃ k : InnerHole T, F.gap (some k.1)

/-- The bounded part of what the copy puts off the inner handle. -/
def beside : Set (ℂ × ℂ) :=
  F.toFun '' (handleDesign T \ innerInterior) ∪ ⋃ k : OuterHole T, F.gap (some k.1)

/-- What the copy puts outside the inner handle. -/
def outside : Set (ℂ × ℂ) := F.beside ∪ F.gap none

theorem notMem_gap {k : HoleIndex T} {z : ℂ × ℂ} (hz : z ∈ handleDesign T) :
    F.toFun z ∉ F.gap k := fun h =>
  (F.compl_image.symm.subset (mem_iUnion.2 ⟨k, h⟩)) ⟨z, hz, rfl⟩

variable (hroot : ∀ j, range (T.chart [] j) ⊆ torusInterior ℂ)
include hroot

theorem collar_subset : collar ⊆ handleDesign T :=
  fun _ hx => mem_handleDesign hroot hx.2.1 hx.2.2 (Or.inl hx.1)

theorem isCompact_handleDesign : IsCompact (handleDesign T) :=
  ((isCompact_closedBall (0 : ℂ) 2).prod (isCompact_closedBall (0 : ℂ) 1)).of_isClosed_subset
    (isClosed_handleDesign hroot) sdiff_subset

/-- Only points of the collar go near the eye, and they stay. -/
theorem eq_of_near {z : ℂ × ℂ} (hz : z ∈ handleDesign T) (h : ‖F.toFun z - eye‖ ≤ 1 / 4) :
    F.toFun z = z :=
  F.injOn (collar_subset hroot (mem_collar_of_near h)) hz (F.eqOn_collar (mem_collar_of_near h))

theorem lt_norm_sub_eye_filled {k : HoleIndex T} {x : ℂ × ℂ} (hx : x ∈ F.filled k) :
    1 / 4 < ‖x - eye‖ := by
  by_contra hc
  push Not at hc
  rcases hx with hx | ⟨z, ⟨hzk, hz⟩, rfl⟩
  · exact F.notMem_gap (collar_subset hroot (mem_collar_of_near hc)) (k := k)
      (by rw [F.eqOn_collar (mem_collar_of_near hc)]; exact hx)
  · rw [F.eq_of_near hroot hz hc] at hc
    linarith [DiscEmbedding.lt_norm_sub_eye hroot hzk]

theorem isCompact_edge (k : HoleIndex T) :
    IsCompact (F.toFun '' (worldHole T k ∩ handleDesign T)) :=
  ((isCompact_handleDesign hroot).inter_left (isClosed_worldHole k)).image_of_continuousOn
    (F.continuousOn.mono inter_subset_right)

omit hroot in
theorem closure_gap_subset (k : HoleIndex T) : closure (F.gap k) ⊆ F.filled k := by
  rw [closure_eq_self_union_frontier]
  exact union_subset_union_right _ (F.frontier_gap k)

theorem isClosed_filled (k : HoleIndex T) : IsClosed (F.filled k) := by
  refine isClosed_of_closure_subset ?_
  rw [filled, closure_union, (F.isCompact_edge hroot k).isClosed.closure_eq]
  exact union_subset (F.closure_gap_subset k) subset_union_right

theorem isCompact_filled (k : Option (Σ w, T.Index w)) : IsCompact (F.filled (some k)) :=
  isCompact_of_isClosed_isBounded (F.isClosed_filled hroot _)
    ((F.isBounded_gap k).union (F.isCompact_edge hroot _).isBounded)

theorem finite_big_filled {δ : ℝ} (hδ : 0 < δ) :
    {k | δ ≤ diam (F.filled (some k))}.Finite := by
  obtain ⟨η, hη, hη'⟩ := DecompositionSpace.BallToBall.exists_diam_image_lt
    (isCompact_handleDesign hroot) F.continuousOn (half_pos hδ)
  refine ((F.finite_big_gap _ (half_pos hδ)).union (finite_big_worldHole hη)).subset fun k hk => ?_
  by_contra hc
  simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hc
  have hk' : δ ≤ diam (F.filled (some k)) := hk
  have himg := hη' _ inter_subset_right
    ((diam_mono inter_subset_left (isCompact_worldHole k).isBounded).trans_lt hc.2)
  rcases (F.gap (some k)).eq_empty_or_nonempty with h | h
  · rw [filled, h, empty_union] at hk'
    linarith
  · obtain ⟨a, ha⟩ : (frontier (F.gap (some k))).Nonempty := nonempty_frontier_iff.2 ⟨h, fun he =>
      NormedSpace.unbounded_univ ℝ (ℂ × ℂ) (he ▸ F.isBounded_gap k)⟩
    have hle := (diam_mono (union_subset_union_left _ subset_closure)
      ((F.isBounded_gap k).closure.union (F.isCompact_edge hroot _).isBounded)).trans
      (diam_union' ⟨a, frontier_subset_closure ha, F.frontier_gap _ ha⟩)
    rw [diam_closure] at hle
    rw [filled] at hk'
    linarith

omit hroot in
theorem finite_big_gap_subtype (p : Option (Σ w, T.Index w) → Prop) {δ : ℝ} (hδ : 0 < δ) :
    {k : Subtype p | δ ≤ diam (F.gap (some k.1))}.Finite :=
  Set.Finite.preimage (f := Subtype.val) (s := {k | δ ≤ diam (F.gap (some k))})
    Subtype.val_injective.injOn (F.finite_big_gap δ hδ)

theorem isCompact_inside : IsCompact F.inside := by
  refine isCompact_union_of_null (((isCompact_handleDesign hroot).inter_right
    isCompact_innerHandle.isClosed).image_of_continuousOn
    (F.continuousOn.mono inter_subset_left)) (fun k => F.isBounded_gap k.1)
    (fun _ hδ => F.finite_big_gap_subtype _ hδ) fun k => ?_
  exact (F.frontier_gap (some k.1)).trans
    (image_mono fun z hz => ⟨hz.2, innerInterior_subset (k.2 hz.1)⟩)

theorem isCompact_beside : IsCompact F.beside := by
  refine isCompact_union_of_null (((isCompact_handleDesign hroot).diff
    (isOpen_ball.prod isOpen_ball)).image_of_continuousOn (F.continuousOn.mono sdiff_subset))
    (fun k => F.isBounded_gap k.1) (fun _ hδ => F.finite_big_gap_subtype _ hδ) fun k => ?_
  exact (F.frontier_gap (some k.1)).trans (image_mono fun z hz =>
    ⟨hz.2, fun h => disjoint_left.1 (disjoint_innerHandle hroot k) hz.1 (innerInterior_subset h)⟩)

theorem isClosed_outside : IsClosed F.outside := by
  refine isClosed_of_closure_subset ?_
  rw [outside, closure_union, (F.isCompact_beside hroot).isClosed.closure_eq]
  refine union_subset subset_union_left ((F.closure_gap_subset none).trans
    (union_subset subset_union_right ?_))
  refine (image_mono fun z hz => ?_).trans (subset_union_left.trans subset_union_left)
  refine ⟨hz.2, fun h => hz.1 ⟨ball_subset_ball one_le_two h.1, ball_subset_ball ?_ h.2⟩⟩
  norm_num

theorem lt_norm_sub_eye_inside {x : ℂ × ℂ} (hx : x ∈ F.inside) : 1 / 4 < ‖x - eye‖ := by
  rcases hx with ⟨z, ⟨hz, hzi⟩, rfl⟩ | hx
  · by_contra hc
    push Not at hc
    rw [F.eq_of_near hroot hz hc] at hc
    linarith [quarter_lt_norm_sub_eye (x := z) (by linarith [(mem_innerHandle hzi).1])]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    exact F.lt_norm_sub_eye_filled hroot (k := some k.1) (Or.inl hk)

end DesignFilling

end DiscEmbedding
