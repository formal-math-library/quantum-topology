/-
The ends of the design at the levels, and the pieces of the design above the tori of a word.
-/
import Canon.Lemmas.DiscEmbedding.Endgame.LevelTori

/-!
# Pieces and ends of the design

The design at the levels is cut by the words of one length: the piece of a torus of the word `w`
consists of the points of the design over the open torus at a level in the interval of `w`. These
pieces are open in the design, pairwise disjoint, become small, and the points lying in a piece at
every length are the ends. We show that the ends are closed, have dense complement, and record
which rims of holes a piece meets. These are the pieces to which the finite stages of a skyscraper
attach their regions.
-/

open Set Metric Filter Function Topology

namespace DiscEmbedding

/-- The parameters of an interval sent into the interval of a shorter word. -/
theorem levelAt_mem_Icc : ∀ (w : List Bool) {t : ℝ}, t ∈ Icc (0 : ℝ) 1 →
    levelAt w t ∈ Icc (0 : ℝ) 1
  | [], _, h => h
  | b :: w, _, h => levelAt_mem_Icc w (by cases b <;> constructor <;> simp <;> linarith [h.1, h.2])

/-- A longer word with first continuation `x` lies in the closed third of `x`. -/
theorem levelAt_mem_closedThird (y : List Bool) (x : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    levelAt (y ++ [x]) t ∈ if x then Icc (2 / 3 : ℝ) 1 else Icc (0 : ℝ) (1 / 3) := by
  rw [levelAt_append]
  obtain ⟨h1, h2⟩ := levelAt_mem_Icc y ht
  cases x <;> simp only [levelAt, if_true, if_false, Bool.false_eq_true] <;>
    constructor <;> linarith

/-- The interval of a word. -/
def levelInterval (w : List Bool) : Set ℝ := Icc (levelAt w 0) (levelAt w 1)

/-- The open middle third of the interval of a word. -/
def levelGap (w : List Bool) : Set ℝ := Ioo (levelAt w (1 / 3)) (levelAt w (2 / 3))

theorem mem_levelInterval {w : List Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    levelAt w t ∈ levelInterval w :=
  ⟨(levelAt_strictMono w).monotone ht.1, (levelAt_strictMono w).monotone ht.2⟩

theorem exists_of_mem_levelInterval {w : List Bool} {s : ℝ} (hs : s ∈ levelInterval w) :
    ∃ t ∈ Icc (0 : ℝ) 1, levelAt w t = s := by
  obtain ⟨t, ht, hts⟩ := intermediate_value_Icc zero_le_one (continuous_levelAt w).continuousOn hs
  exact ⟨t, ht, hts⟩

theorem levelInterval_append_subset (y w : List Bool) :
    levelInterval (y ++ w) ⊆ levelInterval w := by
  intro s hs
  obtain ⟨t, ht, rfl⟩ := exists_of_mem_levelInterval hs
  rw [levelAt_append]
  exact mem_levelInterval (levelAt_mem_Icc y ht)

theorem levelGap_subset_interval (w : List Bool) : levelGap w ⊆ levelInterval w := fun _ hs =>
  ⟨((levelAt_strictMono w).monotone (by norm_num)).trans hs.1.le,
    hs.2.le.trans ((levelAt_strictMono w).monotone (by norm_num))⟩

theorem notMem_levelGap_of_longer {y w : List Bool} (hy : y ≠ []) {s : ℝ}
    (hs : s ∈ levelInterval (y ++ w)) : s ∉ levelGap w := by
  intro hg
  obtain ⟨t, ht, rfl⟩ := exists_of_mem_levelInterval hs
  obtain ⟨z, x, rfl⟩ : ∃ z x, y = z ++ [x] :=
    ⟨_, _, (List.dropLast_append_getLast hy).symm⟩
  have h := levelAt_mem_closedThird z x ht
  rw [levelAt_append] at hg
  have h1 := (levelAt_strictMono w).lt_iff_lt.1 hg.1
  have h2 := (levelAt_strictMono w).lt_iff_lt.1 hg.2
  cases x <;> simp only [if_true, if_false, Bool.false_eq_true] at h <;> linarith [h.1, h.2]

theorem disjoint_levelInterval_branch (u y z : List Bool) (x : Bool) :
    Disjoint (levelInterval (y ++ [x] ++ u)) (levelInterval (z ++ [!x] ++ u)) := by
  rw [disjoint_left]
  intro s hs hs'
  obtain ⟨t, ht, rfl⟩ := exists_of_mem_levelInterval hs
  obtain ⟨t', ht', he⟩ := exists_of_mem_levelInterval hs'
  rw [levelAt_append (z ++ [!x]), levelAt_append (y ++ [x])] at he
  have h1 := levelAt_mem_closedThird y x ht
  have h2 := levelAt_mem_closedThird z (!x) ht'
  rw [(levelAt_strictMono u).injective he] at h2
  cases x <;> simp only [Bool.not_true, Bool.not_false, if_true, if_false,
    Bool.false_eq_true] at h1 h2 <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- The intervals of different words of one length are disjoint. -/
theorem eq_of_mem_levelInterval {v w : List Bool} (hl : v.length = w.length) {s : ℝ}
    (hv : s ∈ levelInterval v) (hw : s ∈ levelInterval w) : v = w := by
  rcases word_cases v w with h | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, z, x, rfl, rfl⟩
  · exact h
  · exact absurd (List.length_eq_zero_iff.1 (by simpa using hl)) hy
  · exact absurd (List.length_eq_zero_iff.1 (by simpa using hl)) hy
  · exact absurd hw (disjoint_left.1 (disjoint_levelInterval_branch u y z x) hv)

/-- An end of the interval of a word lies in no open middle third. -/
theorem endpoint_notMem_levelGap (v w : List Bool) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    levelAt v t ∉ levelGap w := by
  have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
  rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, z, x, rfl, rfl⟩
  · intro h
    have h1 := (levelAt_strictMono v).lt_iff_lt.1 h.1
    have h2 := (levelAt_strictMono v).lt_iff_lt.1 h.2
    rcases ht with rfl | rfl <;> linarith
  · exact notMem_levelGap_of_longer hy (mem_levelInterval htI)
  · intro h
    obtain ⟨hl, hr⟩ := h
    rw [levelAt_append] at hl hr
    have hl' := (levelAt_mem_Icc y (t := 1 / 3) (by norm_num)).1
    have hr' := (levelAt_mem_Icc y (t := 2 / 3) (by norm_num)).2
    have h1 := (levelAt_strictMono v).lt_iff_lt.1 hl
    have h2 := (levelAt_strictMono v).lt_iff_lt.1 hr
    rcases ht with rfl | rfl <;> linarith
  · exact fun h => disjoint_left.1 (disjoint_levelInterval_branch u y z x) (mem_levelInterval htI)
      (levelGap_subset_interval _ h)

namespace LevelTori

variable {U : Type*} [NormedAddCommGroup U] {Y : Type*} [MetricSpace Y] (T : LevelTori U Y)

/-- The tori of the words of length `n`. -/
abbrev StageIndex (n : ℕ) : Type := Σ w : {w : List Bool // w.length = n}, T.Index w.1

instance finite_stageIndex (n : ℕ) : Finite (T.StageIndex n) := by
  have : Finite {w : List Bool // w.length = n} := (List.finite_length_eq Bool n).to_subtype
  have : ∀ w : {w : List Bool // w.length = n}, Finite (T.Index w.1) := fun w => T.finite w.1
  infer_instance

theorem mem_design_iff {x : Y × unitInterval} :
    x ∈ T.design ↔ ∀ w i, x.1 ∈ T.openTorus w i → (x.2 : ℝ) ∉ levelGap w := Iff.rfl

/-- The piece of the design over a torus, at the levels of its word. -/
def piece (w : List Bool) (i : T.Index w) : Set (Y × unitInterval) :=
  {x ∈ T.design | x.1 ∈ T.openTorus w i ∧ (x.2 : ℝ) ∈ levelInterval w}

/-- The ends of the design: the points in a piece for every length of words. -/
def designEnds : Set (Y × unitInterval) :=
  {x | ∀ n, ∃ k : T.StageIndex n, x ∈ T.piece k.1.1 k.2}

/-- The levels of the ends of an interval lie in the design, over any point. -/
theorem endpoint_mem_design (y : Y) (v : List Bool) {t : ℝ} (ht : t = 0 ∨ t = 1)
    {s : unitInterval} (hs : (s : ℝ) = levelAt v t) : (y, s) ∈ T.design := by
  refine fun w i _ h => endpoint_notMem_levelGap v w ht ?_
  rw [← hs]
  exact h

/-- A point of the design over an open torus of `w` and less than one interval away from the
interval of `w` lies in it. -/
theorem mem_levelInterval_of_near : ∀ (w : List Bool) (i : T.Index w) {x : Y × unitInterval},
    x ∈ T.design → x.1 ∈ T.openTorus w i →
    (x.2 : ℝ) ∈ Ioo (2 * levelAt w 0 - levelAt w 1) (2 * levelAt w 1 - levelAt w 0) →
    (x.2 : ℝ) ∈ levelInterval w
  | [], _, x, _, _, _ => ⟨x.2.2.1, x.2.2.2⟩
  | c :: v, i, x, hx, hi, hs => by
    obtain ⟨j, hj⟩ := T.nested v c i
    have hxj : x.1 ∈ T.openTorus v j := hj (image_subset_range _ _ hi)
    obtain ⟨hs1, hs2⟩ := hs
    have hl : (0 : ℝ) < (1 / 3) ^ v.length := by positivity
    have hc : ∀ t : ℝ, levelAt (c :: v) t =
        levelAt v 0 + (1 / 3) ^ v.length * ((t + if c then 2 else 0) / 3) := fun t =>
      levelAt_eq v _
    rw [hc 0, hc 1] at hs1 hs2
    have hv : (x.2 : ℝ) ∈ levelInterval v := by
      refine mem_levelInterval_of_near v j hx hxj ⟨?_, ?_⟩
      · rw [levelAt_eq v 1]; cases c <;> norm_num at hs1 ⊢ <;> nlinarith
      · rw [levelAt_eq v 1]; cases c <;> norm_num at hs2 ⊢ <;> nlinarith
    obtain ⟨t, ht, hts⟩ := exists_of_mem_levelInterval hv
    have hgap : t ≤ 1 / 3 ∨ 2 / 3 ≤ t := by
      by_contra h
      push Not at h
      refine hx v j hxj ?_
      rw [← hts]
      exact ⟨levelAt_strictMono v h.1, levelAt_strictMono v h.2⟩
    rw [← hts, levelAt_eq v t] at hs1 hs2
    rw [← hts, levelAt_eq v t, levelInterval, hc 0, hc 1, mem_Icc]
    cases c <;> norm_num at hs1 hs2 ⊢ <;> rcases hgap with hg | hg <;>
      constructor <;> nlinarith [ht.1, ht.2]

/-- The piece of a torus is open in the design. -/
theorem exists_isOpen_piece (w : List Bool) (i : T.Index w) :
    ∃ O : Set (Y × unitInterval), IsOpen O ∧ O ∩ T.design = T.piece w i := by
  refine ⟨Prod.fst ⁻¹' T.openTorus w i ∩ (fun x : Y × unitInterval => (x.2 : ℝ)) ⁻¹'
    Ioo (2 * levelAt w 0 - levelAt w 1) (2 * levelAt w 1 - levelAt w 0),
    ((T.isOpen_openTorus w i).preimage continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd)), ?_⟩
  ext x
  refine ⟨fun ⟨⟨h1, h2⟩, h⟩ => ⟨h, h1, T.mem_levelInterval_of_near w i h h1 h2⟩, ?_⟩
  rintro ⟨h, h1, h2, h3⟩
  have := levelAt_strictMono w (zero_lt_one (α := ℝ))
  exact ⟨⟨h1, by show _ < _; linarith, by show _ < _; linarith⟩, h⟩

/-- Pieces of long words are small. -/
theorem piece_null {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : T.StageIndex n, diam (T.piece k.1.1 k.2) < ε := by
  obtain ⟨n, hn⟩ := T.small (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 3 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (max n m)] with N hN
  rintro ⟨⟨w, hw⟩, i⟩
  refine (diam_le_of_forall_dist_le (half_pos hε).le ?_).trans_lt (half_lt_self hε)
  rintro x ⟨-, ⟨p, -, hp⟩, hx⟩ y ⟨-, ⟨q, -, hq⟩, hy⟩
  rw [Prod.dist_eq]
  refine max_le ?_ ?_
  · rw [← hp, ← hq]
    exact hn w (hw ▸ (le_max_left _ _).trans hN) i p q
  · rw [Subtype.dist_eq]
    refine (Real.dist_le_of_mem_Icc hx hy).trans ?_
    rw [levelAt_eq w 1, mul_one, add_sub_cancel_left]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (hw ▸ (le_max_right _ _).trans hN)).trans hm.le

theorem designEnds_subset_design : T.designEnds ⊆ T.design := fun x hx => by
  obtain ⟨k, hk⟩ := hx 0
  exact hk.1

/-- A point over the boundary of a torus at an end level of its word is no end. -/
theorem notMem_designEnds {w : List Bool} {i : T.Index w} {x : Y × unitInterval}
    (hx : x.1 ∈ T.torus w i) (hx' : x.1 ∉ T.openTorus w i) (hs : (x.2 : ℝ) ∈ levelInterval w) :
    x ∉ T.designEnds := by
  intro h
  obtain ⟨⟨⟨v, hv⟩, j⟩, -, hj, hjs⟩ := h w.length
  obtain rfl : v = w := eq_of_mem_levelInterval hv hjs hs
  by_cases hij : i = j
  · exact hx' (hij ▸ hj)
  · exact disjoint_left.1 (T.disjoint_torus v i j hij) hx
      (image_mono (openShell_subset_shell _ _) hj)

variable [NormedSpace ℝ U]

section
variable [Nontrivial U]

theorem openTorus_nonempty (w : List Bool) (i : T.Index w) : (T.openTorus w i).Nonempty := by
  obtain ⟨u, hu⟩ := exists_norm_eq U zero_le_one
  exact ⟨_, mem_image_of_mem _ (⟨by simp [hu, T.thick_pos w i], by simp [T.width_pos w i]⟩ :
    ((u, 0) : U × ℝ) ∈ openShell (T.thick w i) (T.width w i))⟩

theorem piece_nonempty (w : List Bool) (i : T.Index w) : (T.piece w i).Nonempty := by
  obtain ⟨y, hy⟩ := T.openTorus_nonempty w i
  let s : unitInterval := ⟨levelAt w 0, levelAt_mem_Icc w (by norm_num)⟩
  exact ⟨(y, s), T.endpoint_mem_design y w (Or.inl rfl) rfl, hy, mem_levelInterval (by norm_num)⟩

theorem exists_mem_torus_notMem_openTorus (w : List Bool) (i : T.Index w) :
    ∃ y ∈ T.torus w i, y ∉ T.openTorus w i := by
  obtain ⟨u, hu⟩ := exists_norm_eq U zero_le_one
  refine ⟨_, mem_image_of_mem _ (⟨by simp [hu, (T.thick_pos w i).le],
    by simp [abs_of_pos (T.width_pos w i)]⟩ :
      ((u, T.width w i) : U × ℝ) ∈ shell (T.thick w i) (T.width w i)), ?_⟩
  rintro ⟨q, hq, he⟩
  obtain rfl := (T.isOpenEmbedding w i).injective he
  exact absurd hq.2 (by simp [abs_of_pos (T.width_pos w i)])

/-- Every end is a limit of points of the design which are no ends. -/
theorem designEnds_subset_closure : T.designEnds ⊆ closure (T.design \ T.designEnds) := by
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := T.small (ε / 2) (half_pos hε)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (show (1 / 3 : ℝ) < 1 by norm_num)
  obtain ⟨⟨⟨w, hw⟩, i⟩, -, ⟨p, -, hp⟩, hxs⟩ := hx (max n m)
  obtain ⟨y, hy, hy'⟩ := T.exists_mem_torus_notMem_openTorus w i
  have hy0 := hy
  obtain ⟨q, -, hq⟩ := hy
  let s : unitInterval := ⟨levelAt w 0, levelAt_mem_Icc w (by norm_num)⟩
  refine ⟨(y, s), ⟨T.endpoint_mem_design y w (Or.inl rfl) rfl,
    T.notMem_designEnds hy0 hy' (mem_levelInterval (by norm_num))⟩, ?_⟩
  rw [Prod.dist_eq]
  refine max_lt ?_ ?_
  · rw [← hp, ← hq]
    exact (hn w (hw ▸ le_max_left n m) i p q).trans_lt (half_lt_self hε)
  · rw [Subtype.dist_eq]
    refine ((Real.dist_le_of_mem_Icc hxs (mem_levelInterval (w := w) (t := 0)
      (by norm_num))).trans ?_).trans_lt (half_lt_self hε)
    rw [levelAt_eq w 1, mul_one, add_sub_cancel_left]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (hw ▸ le_max_right n m)).trans hm.le

end

variable [FiniteDimensional ℝ U]

/-- The ends are closed. -/
theorem isClosed_designEnds : IsClosed T.designEnds := by
  have key : T.designEnds = T.design ∩ ⋂ n, ⋃ k : T.StageIndex n,
      (Prod.fst ⁻¹' T.torus k.1.1 k.2 ∩
        (fun x : Y × unitInterval => (x.2 : ℝ)) ⁻¹' levelInterval k.1.1) := by
    ext x
    simp only [mem_inter_iff, mem_iInter, mem_iUnion]
    refine ⟨fun hx => ⟨T.designEnds_subset_design hx, fun n => ?_⟩, fun ⟨hd, hx⟩ n => ?_⟩
    · obtain ⟨k, hk⟩ := hx n
      exact ⟨k, T.openTorus_subset_torus _ _ hk.2.1, hk.2.2⟩
    · obtain ⟨⟨⟨_ | ⟨c, v⟩, hw⟩, i⟩, hi, his⟩ := hx (n + 1)
      · simp at hw
      obtain ⟨j, hj⟩ := T.nested v c i
      exact ⟨⟨⟨v, Nat.succ.inj hw⟩, j⟩, hd, hj (image_subset_range _ _ hi),
        levelInterval_append_subset [c] v his⟩
  rw [key]
  exact T.isClosed_design.inter (isClosed_iInter fun n => isClosed_iUnion_of_finite fun k =>
    ((T.isCompact_torus _ _).isClosed.preimage continuous_fst).inter
      (isClosed_Icc.preimage (continuous_subtype_val.comp continuous_snd)))

end LevelTori

end DiscEmbedding
