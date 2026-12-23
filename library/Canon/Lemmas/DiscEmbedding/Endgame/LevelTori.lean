import Canon.Lemmas.DiscEmbedding.Endgame.TernaryLevels
import Canon.Lemmas.DecompositionSpace.DiscWithTorus
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# Nested tori carrying discs, over the middle third levels

For every word in two letters we are given finitely many solid tori in a compact level space `Y`,
each in a chart in which it is a standard shell, the tori of a longer word lying in those of a
shorter one and becoming small. The torus of a word, times the middle third of its interval of
levels, is a hole of the endgame. To it we add the disc spanning it in the chart, pushed by a
short ramp next to the torus to a special level on the side of the torus. Here we set this up and
show that these enlarged holes are pairwise disjoint, form a null family, and shrink in null
families.
-/

open Set Metric Function Topology

namespace DiscEmbedding

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- The standard solid torus of half thickness `a` and half width `b`. -/
def shell (a b : ℝ) : Set (U × ℝ) := {p | |‖p.1‖ - 1| ≤ a ∧ |p.2| ≤ b}

/-- The interior of the standard solid torus. -/
def openShell (a b : ℝ) : Set (U × ℝ) := {p | |‖p.1‖ - 1| < a ∧ |p.2| < b}

/-- The disc of radius `r` in the middle plane. -/
def flatDisc (r : ℝ) : Set (U × ℝ) := {p | ‖p.1‖ ≤ r ∧ p.2 = 0}

/-- The annulus between the radii `r` and `r'` in the middle plane. -/
def flatAnnulus (r r' : ℝ) : Set (U × ℝ) := {p | r ≤ ‖p.1‖ ∧ ‖p.1‖ ≤ r' ∧ p.2 = 0}

omit [NormedSpace ℝ U] in
theorem openShell_subset_shell (a b : ℝ) : (openShell a b : Set (U × ℝ)) ⊆ shell a b :=
  fun _ h => ⟨h.1.le, h.2.le⟩

omit [NormedSpace ℝ U] in
theorem isOpen_openShell (a b : ℝ) : IsOpen (openShell a b : Set (U × ℝ)) :=
  (isOpen_lt (continuous_fst.norm.sub continuous_const).abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem isCompact_shell [FiniteDimensional ℝ U] (a b : ℝ) :
    IsCompact (shell a b : Set (U × ℝ)) := by
  have : ProperSpace U := FiniteDimensional.proper_real U
  refine (isCompact_closedBall (0 : U × ℝ) (max (1 + |a|) |b|)).of_isClosed_subset
    ((isClosed_le (continuous_fst.norm.sub continuous_const).abs continuous_const).inter
      (isClosed_le continuous_snd.abs continuous_const)) fun p hp => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  exact max_le_max (by linarith [(abs_le.1 hp.1).2, le_abs_self a])
    (hp.2.trans (le_abs_self b))

theorem isCompact_flatAnnulus [FiniteDimensional ℝ U] (r r' : ℝ) :
    IsCompact (flatAnnulus r r' : Set (U × ℝ)) := by
  have : ProperSpace U := FiniteDimensional.proper_real U
  refine (isCompact_closedBall (0 : U × ℝ) |r'|).of_isClosed_subset
    ((isClosed_le continuous_const continuous_fst.norm).inter
      ((isClosed_le continuous_fst.norm continuous_const).inter
        (isClosed_eq continuous_snd continuous_const))) fun p hp => ?_
  rw [mem_closedBall_zero_iff, Prod.norm_def, hp.2.2, norm_zero]
  exact max_le (hp.2.1.trans (le_abs_self r')) (abs_nonneg _)

/-- Solid tori in charts of the level space `Y` for all words, with discs of two sides. The tori
of the word `x :: w` lie inside those of `w`, and the charts of long words have small images. -/
structure LevelTori (U : Type*) [NormedAddCommGroup U] (Y : Type*) [MetricSpace Y] where
  /-- The tori of a word. -/
  Index : List Bool → Type
  /-- A word has finitely many tori. -/
  finite : ∀ w, Finite (Index w)
  /-- The chart of a torus. -/
  chart : ∀ w, Index w → U × ℝ → Y
  isOpenEmbedding : ∀ w i, IsOpenEmbedding (chart w i)
  /-- The half thickness of a torus in its chart. -/
  thick : ∀ w, Index w → ℝ
  /-- The half width of a torus in its chart. -/
  width : ∀ w, Index w → ℝ
  thick_pos : ∀ w i, 0 < thick w i
  thick_lt_one : ∀ w i, thick w i < 1
  width_pos : ∀ w i, 0 < width w i
  /-- The side on which the disc of a torus is pushed. -/
  side : ∀ w, Index w → Bool
  disjoint_torus : ∀ w i j, i ≠ j →
    Disjoint (chart w i '' shell (thick w i) (width w i))
      (chart w j '' shell (thick w j) (width w j))
  disjoint_disc : ∀ w i j, i ≠ j → side w i = side w j →
    Disjoint (chart w i '' flatDisc (1 - thick w i)) (chart w j '' flatDisc (1 - thick w j))
  nested : ∀ w x i, ∃ j, range (chart (x :: w) i) ⊆ chart w j '' openShell (thick w j) (width w j)
  small : ∀ ε > (0 : ℝ), ∃ n, ∀ w : List Bool, n ≤ w.length → ∀ i, ∀ p q,
    dist (chart w i p) (chart w i q) ≤ ε

attribute [local instance] LevelTori.finite

namespace LevelTori

variable {Y : Type*} [MetricSpace Y] (T : LevelTori U Y)

/-- A torus in the level space. -/
def torus (w : List Bool) (i : T.Index w) : Set Y :=
  T.chart w i '' shell (T.thick w i) (T.width w i)

/-- The open torus in the level space. -/
def openTorus (w : List Bool) (i : T.Index w) : Set Y :=
  T.chart w i '' openShell (T.thick w i) (T.width w i)

omit [NormedSpace ℝ U] in
theorem openTorus_subset_torus (w : List Bool) (i : T.Index w) :
    T.openTorus w i ⊆ T.torus w i :=
  image_mono (openShell_subset_shell _ _)

omit [NormedSpace ℝ U] in
theorem isOpen_openTorus (w : List Bool) (i : T.Index w) : IsOpen (T.openTorus w i) :=
  (T.isOpenEmbedding w i).isOpenMap _ (isOpen_openShell _ _)

omit [NormedSpace ℝ U] in
/-- The charts of a longer word lie in the open tori of a shorter one. -/
theorem exists_openTorus : ∀ (y : List Bool), y ≠ [] → ∀ (w : List Bool) (i : T.Index (y ++ w)),
    ∃ j, range (T.chart (y ++ w) i) ⊆ T.openTorus w j
  | [x], _, w, i => T.nested w x i
  | x :: z :: y, _, w, i => by
    obtain ⟨k, hk⟩ := T.nested (z :: y ++ w) x i
    obtain ⟨j, hj⟩ := exists_openTorus (z :: y) (List.cons_ne_nil _ _) w k
    exact ⟨j, hk.trans ((image_subset_range _ _).trans hj)⟩

variable [FiniteDimensional ℝ U]

theorem isCompact_torus (w : List Bool) (i : T.Index w) : IsCompact (T.torus w i) :=
  (isCompact_shell _ _).image (T.isOpenEmbedding w i).continuous

/-- There is room for a ramp next to each torus, off the other tori of its word. -/
theorem exists_slope (w : List Bool) (i : T.Index w) :
    ∃ d ∈ Ioo (0 : ℝ) (1 - T.thick w i), ∀ j ≠ i,
      Disjoint (T.chart w i '' flatAnnulus (1 - T.thick w i - d) (1 - T.thick w i))
        (T.torus w j) := by
  set r := 1 - T.thick w i with hr
  have hr0 : 0 < r := by linarith [T.thick_lt_one w i]
  set O := T.chart w i ⁻¹' (⋃ j ∈ ({i}ᶜ : Set (T.Index w)), T.torus w j)ᶜ
  have hO : IsOpen O := ((Set.toFinite _).isClosed_biUnion fun j _ =>
    (T.isCompact_torus w j).isClosed).isOpen_compl.preimage (T.isOpenEmbedding w i).continuous
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_flatAnnulus (U := U) r r).exists_thickening_subset_open hO
    (fun p hp => by
      simp only [O, mem_preimage, mem_compl_iff, mem_iUnion, not_exists]
      intro j hj hpj
      refine disjoint_left.1 (T.disjoint_torus w i j (Ne.symm hj)) ⟨p, ⟨?_, ?_⟩, rfl⟩ hpj
      · rw [le_antisymm hp.2.1 hp.1, hr, sub_sub_cancel_left, abs_neg,
          abs_of_pos (T.thick_pos w i)]
      · rw [hp.2.2, abs_zero]
        exact (T.width_pos w i).le)
  refine ⟨min (δ / 2) (r / 2), ⟨lt_min (half_pos hδ) (half_pos hr0),
    (min_le_right _ _).trans_lt (half_lt_self hr0)⟩, fun j hj => disjoint_left.2 ?_⟩
  rintro _ ⟨⟨u, v⟩, ⟨h1, h2, h3⟩, rfl⟩ hmem
  simp only at h1 h2 h3
  subst h3
  have hu : 0 < ‖u‖ := by linarith [min_le_right (δ / 2) (r / 2)]
  have hmemO : ((u, 0) : U × ℝ) ∈ O := hδO (mem_thickening_iff.2
    ⟨((r / ‖u‖) • u, 0), ⟨?_, ?_, rfl⟩, ?_⟩)
  · simp only [O, mem_preimage, mem_compl_iff, mem_iUnion, not_exists] at hmemO
    exact hmemO j hj hmem
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu.ne']
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu.ne']
  · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm,
      show u - (r / ‖u‖) • u = (1 - r / ‖u‖) • u by rw [sub_smul, one_smul],
      norm_smul, Real.norm_eq_abs]
    have : |1 - r / ‖u‖| * ‖u‖ = r - ‖u‖ := by
      rw [← abs_of_pos hu, ← abs_mul, abs_of_pos hu, sub_mul, one_mul, div_mul_cancel₀ _ hu.ne',
        abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [this]
    linarith [min_le_left (δ / 2) (r / 2)]

/-- The length of the ramp next to a torus. -/
noncomputable def slope (w : List Bool) (i : T.Index w) : ℝ := (T.exists_slope w i).choose

theorem slope_mem (w : List Bool) (i : T.Index w) :
    T.slope w i ∈ Ioo (0 : ℝ) (1 - T.thick w i) :=
  (T.exists_slope w i).choose_spec.1

theorem disjoint_annulus (w : List Bool) {i j : T.Index w} (h : j ≠ i) :
    Disjoint (T.chart w i '' flatAnnulus (1 - T.thick w i - T.slope w i) (1 - T.thick w i))
      (T.torus w j) :=
  (T.exists_slope w i).choose_spec.2 j h

/-- The special level of a side. -/
noncomputable def special (x : Bool) : ℝ := if x then 25 / 36 else 11 / 36

theorem special_eq (x : Bool) : special x = 11 / 36 ∨ special x = 25 / 36 := by
  cases x <;> simp [special]

/-- The height of the disc of a torus over the radius `r`. -/
noncomputable def height (w : List Bool) (i : T.Index w) (r : ℝ) : ℝ :=
  special (T.side w i) + (1 / 2 - special (T.side w i)) *
    DecompositionSpace.ramp (1 - T.thick w i - T.slope w i) (1 - T.thick w i) r

theorem height_of_le (w : List Bool) (i : T.Index w) {r : ℝ}
    (hr : r ≤ 1 - T.thick w i - T.slope w i) : T.height w i r = special (T.side w i) := by
  rw [height, DecompositionSpace.ramp_of_le (by linarith [(T.slope_mem w i).1]) hr, mul_zero,
    add_zero]

theorem height_of_ge (w : List Bool) (i : T.Index w) {r : ℝ} (hr : 1 - T.thick w i ≤ r) :
    T.height w i r = 1 / 2 := by
  rw [height, DecompositionSpace.ramp_of_ge (by linarith [(T.slope_mem w i).1]) hr]
  ring

theorem height_mem_column (w : List Bool) (i : T.Index w) (r : ℝ) :
    T.height w i r ∈ column := by
  have h0 := DecompositionSpace.ramp_nonneg (1 - T.thick w i - T.slope w i) (1 - T.thick w i) r
  have h1 := DecompositionSpace.ramp_le_one (1 - T.thick w i - T.slope w i) (1 - T.thick w i) r
  rw [height]
  rcases special_eq (T.side w i) with h | h <;> rw [h] <;> constructor <;> nlinarith

/-- Discs of different sides meet no common level except at their edges. -/
theorem ge_of_height_eq (w : List Bool) {i j : T.Index w} (h : T.side w i ≠ T.side w j)
    {r r' : ℝ} (he : T.height w i r = T.height w j r') : 1 - T.thick w i ≤ r := by
  by_contra hc
  push Not at hc
  have hd := (T.slope_mem w i).1
  have key : DecompositionSpace.ramp (1 - T.thick w i - T.slope w i) (1 - T.thick w i) r < 1 := by
    refine max_lt one_pos ((min_le_right _ _).trans_lt ?_)
    rw [div_lt_one (by linarith)]
    linarith
  have h0 := DecompositionSpace.ramp_nonneg (1 - T.thick w j - T.slope w j) (1 - T.thick w j) r'
  have h1 := DecompositionSpace.ramp_le_one (1 - T.thick w j - T.slope w j) (1 - T.thick w j) r'
  rw [height, height] at he
  cases hi : T.side w i <;> cases hj : T.side w j <;>
    simp only [hi, hj, ne_eq, not_true_eq_false] at h <;>
    simp only [hi, hj, special, if_true, if_false, Bool.false_eq_true] at he <;> nlinarith

@[fun_prop]
theorem continuous_height (w : List Bool) (i : T.Index w) : Continuous (T.height w i) := by
  unfold height; fun_prop

/-- The enlarged hole in the coordinates of its chart and its interval of levels. -/
def model (w : List Bool) (i : T.Index w) : Set ((U × ℝ) × ℝ) :=
  {p | (p.1 ∈ shell (T.thick w i) (T.width w i) ∧ p.2 ∈ Icc (1 / 3 : ℝ) (2 / 3)) ∨
    (p.1 ∈ flatDisc (1 - T.thick w i) ∧ p.2 = T.height w i ‖p.1.1‖)}

/-- The passage from chart and interval coordinates to the level space and the line. -/
noncomputable def place (w : List Bool) (i : T.Index w) (p : (U × ℝ) × ℝ) : Y × ℝ :=
  (T.chart w i p.1, levelAt w p.2)

/-- The enlarged hole. -/
def hole (w : List Bool) (i : T.Index w) : Set (Y × ℝ) := T.place w i '' T.model w i

theorem mem_column_of_mem_model {w : List Bool} {i : T.Index w} {p : (U × ℝ) × ℝ}
    (hp : p ∈ T.model w i) : p.2 ∈ column := by
  rcases hp with ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact h ▸ T.height_mem_column w i _

theorem isCompact_hole (w : List Bool) (i : T.Index w) : IsCompact (T.hole w i) := by
  refine IsCompact.image ?_ ((((T.isOpenEmbedding w i).continuous).comp continuous_fst).prodMk
    ((continuous_levelAt w).comp continuous_snd))
  refine (((isCompact_shell (T.thick w i) (T.width w i)).prod
    (isCompact_Icc (a := (1 / 3 : ℝ)) (b := 2 / 3))).union
    ((isCompact_flatAnnulus 0 (1 - T.thick w i)).image
      (f := fun q : U × ℝ => (q, T.height w i ‖q.1‖))
      (continuous_id.prodMk ((T.continuous_height w i).comp continuous_fst.norm)))).of_isClosed_subset
    ?_ ?_
  · exact ((((isCompact_shell _ _).isClosed.preimage continuous_fst).inter
      (isClosed_Icc.preimage continuous_snd))).union
      (((isClosed_le continuous_fst.fst.norm continuous_const).inter
        (isClosed_eq continuous_fst.snd continuous_const)).inter
        (isClosed_eq continuous_snd ((T.continuous_height w i).comp continuous_fst.fst.norm)))
  · rintro ⟨q, t⟩ (h | ⟨h, h'⟩)
    · exact Or.inl h
    · exact Or.inr ⟨q, ⟨norm_nonneg _, h⟩, Prod.ext rfl h'.symm⟩

/-- An enlarged hole meets no point that lies in an open torus of its word at a column level of
a longer word. -/
theorem not_mem_hole_of_longer {w y : List Bool} (hy : y ≠ []) {i k : T.Index w} {z : Y}
    (hz : z ∈ T.openTorus w k) {t : ℝ} (ht : t ∈ column) :
    (z, levelAt (y ++ w) t) ∉ T.hole w i := by
  rintro ⟨p, hp, hpe⟩
  obtain ⟨hz', hlev⟩ := Prod.mk.inj hpe
  rcases hp with ⟨-, hm⟩ | ⟨hD, hh⟩
  · exact levelAt_ne_middle hy ht hm hlev.symm
  by_cases hr : ‖p.1.1‖ ≤ 1 - T.thick w i - T.slope w i
  · rw [hh, T.height_of_le w i hr] at hlev
    exact levelAt_ne_special hy ht (special_eq _) hlev.symm
  have hA : p.1 ∈ flatAnnulus (1 - T.thick w i - T.slope w i) (1 - T.thick w i) :=
    ⟨(not_le.1 hr).le, hD.1, hD.2⟩
  by_cases hki : k = i
  · subst hki
    obtain ⟨q, hq, hqe⟩ := hz
    rw [(T.isOpenEmbedding w k).injective (hz'.trans hqe.symm)] at hD
    linarith [(abs_lt.1 hq.1).1, hD.1]
  · exact disjoint_left.1 (T.disjoint_annulus w hki) ⟨p.1, hA, hz'⟩
      (T.openTorus_subset_torus w k hz)

/-- The enlarged holes are pairwise disjoint. -/
theorem disjoint_hole {w v : List Bool} {i : T.Index w} {j : T.Index v}
    (h : (⟨w, i⟩ : Σ w, T.Index w) ≠ ⟨v, j⟩) : Disjoint (T.hole w i) (T.hole v j) := by
  rw [disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ hq
  rcases word_cases w v with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, z, x, rfl, rfl⟩
  · have hij : i ≠ j := fun he => h (he ▸ rfl)
    obtain ⟨q, hq', hqe⟩ := hq
    obtain ⟨he, hlev⟩ := Prod.mk.inj hqe
    have ht : q.2 = p.2 := (levelAt_strictMono w).injective hlev
    have key : ∀ (a b : T.Index w) (P Q : (U × ℝ) × ℝ), a ≠ b → P.2 = Q.2 →
        T.chart w a P.1 = T.chart w b Q.1 → P.1 ∈ shell (T.thick w a) (T.width w a) →
        P.2 ∈ Icc (1 / 3 : ℝ) (2 / 3) → Q ∈ T.model w b → False := by
      intro a b P Q hab ht he hP hPt hQ
      rcases hQ with ⟨hQ, -⟩ | ⟨hQ, hQh⟩
      · exact disjoint_left.1 (T.disjoint_torus w a b hab) ⟨P.1, hP, he⟩ ⟨Q.1, hQ, rfl⟩
      by_cases hr : ‖Q.1.1‖ ≤ 1 - T.thick w b - T.slope w b
      · rw [ht, hQh, T.height_of_le w b hr] at hPt
        rcases special_eq (T.side w b) with hs | hs <;> rw [hs] at hPt <;>
          linarith [hPt.1, hPt.2]
      · exact disjoint_left.1 (T.disjoint_annulus w hab)
          ⟨Q.1, ⟨(not_le.1 hr).le, hQ.1, hQ.2⟩, rfl⟩ ⟨P.1, hP, he⟩
    rcases hp with ⟨hp, hpt⟩ | ⟨hp, hph⟩
    · exact key i j p q hij ht.symm he.symm hp hpt hq'
    rcases hq' with ⟨hqs, hqt⟩ | ⟨hqd, hqh⟩
    · exact key j i q p hij.symm ht he hqs hqt (Or.inr ⟨hp, hph⟩)
    by_cases hs : T.side w i = T.side w j
    · exact disjoint_left.1 (T.disjoint_disc w i j hij hs) ⟨p.1, hp, rfl⟩ ⟨q.1, hqd, he⟩
    have hh : T.height w i ‖p.1.1‖ = T.height w j ‖q.1.1‖ := by rw [← hph, ← hqh, ht]
    have h1 := T.ge_of_height_eq w hs hh
    have h2 := T.ge_of_height_eq w (Ne.symm hs) hh.symm
    refine disjoint_left.1 (T.disjoint_torus w i j hij) ⟨p.1, ⟨?_, ?_⟩, rfl⟩
      ⟨q.1, ⟨?_, ?_⟩, he⟩
    · rw [le_antisymm hp.1 h1, sub_sub_cancel_left, abs_neg, abs_of_pos (T.thick_pos w i)]
    · rw [hp.2, abs_zero]; exact (T.width_pos w i).le
    · rw [le_antisymm hqd.1 h2, sub_sub_cancel_left, abs_neg, abs_of_pos (T.thick_pos w j)]
    · rw [hqd.2, abs_zero]; exact (T.width_pos w j).le
  · obtain ⟨k, hk⟩ := T.exists_openTorus y hy v i
    exact T.not_mem_hole_of_longer hy (hk (mem_range_self p.1)) (T.mem_column_of_mem_model hp) hq
  · obtain ⟨q, hq', hqe⟩ := hq
    obtain ⟨k, hk⟩ := T.exists_openTorus y hy w j
    exact T.not_mem_hole_of_longer hy (hk (mem_range_self q.1)) (T.mem_column_of_mem_model hq')
      ⟨p, hp, hqe.symm⟩
  · obtain ⟨q, hq', hqe⟩ := hq
    exact levelAt_ne_of_branch (T.mem_column_of_mem_model hp) (T.mem_column_of_mem_model hq')
      (congrArg Prod.snd hqe).symm

variable [CompactSpace Y]

/-- An enlarged hole in the product with the interval of levels. -/
def levelHole (k : Σ w, T.Index w) : Set (Y × unitInterval) :=
  (fun p => (p.1, (p.2 : ℝ))) ⁻¹' T.hole k.1 k.2

theorem isCompact_levelHole (k : Σ w, T.Index w) : IsCompact (T.levelHole k) :=
  ((T.isCompact_hole k.1 k.2).isClosed.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).isCompact

omit [CompactSpace Y] in
theorem pairwise_disjoint_levelHole :
    Pairwise fun k l => Disjoint (T.levelHole k) (T.levelHole l) :=
  fun k l h => (T.disjoint_hole (w := k.1) (i := k.2) (v := l.1) (j := l.2) h).preimage _

omit [CompactSpace Y] in
/-- The levels of an enlarged hole lie strictly between `0` and `1`. -/
theorem snd_mem_Ioo {k : Σ w, T.Index w} {p : Y × unitInterval} (hp : p ∈ T.levelHole k) :
    (p.2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨q, hq, he⟩ := hp
  obtain ⟨-, h2⟩ := Prod.mk.inj he
  rw [← h2]
  exact levelAt_mem_Ioo _ (column_subset_Ioo (T.mem_column_of_mem_model hq))

omit [CompactSpace Y] in
/-- An enlarged hole lies over a chart of a torus of the empty word. -/
theorem exists_root {k : Σ w, T.Index w} {p : Y × unitInterval} (hp : p ∈ T.levelHole k) :
    ∃ j, p.1 ∈ range (T.chart [] j) := by
  obtain ⟨w, i⟩ := k
  obtain ⟨q, -, he⟩ := hp
  have he' : T.chart w i q.1 = p.1 := congrArg Prod.fst he
  rcases eq_or_ne w [] with rfl | hw
  · exact ⟨i, q.1, he'⟩
  have key : ∀ w' : List Bool, w' = w ++ [] → ∀ i', T.chart w' i' q.1 = p.1 →
      ∃ j, p.1 ∈ range (T.chart [] j) := by
    rintro _ rfl i' hi'
    obtain ⟨j, hj⟩ := T.exists_openTorus w hw [] i'
    exact ⟨j, image_subset_range _ _ (hj ⟨q.1, hi'⟩)⟩
  exact key w (List.append_nil w).symm i he'

omit [CompactSpace Y] in
/-- The enlarged holes form a null family. -/
theorem finite_big_levelHole {δ : ℝ} (hδ : 0 < δ) :
    {k | δ ≤ diam (T.levelHole k)}.Finite := by
  obtain ⟨n, hn⟩ := T.small (δ / 2) (half_pos hδ)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hδ) (show (1 / 3 : ℝ) < 1 by norm_num)
  refine Set.Finite.subset ((List.finite_length_le Bool (max n m)).biUnion
    fun w _ => (finite_univ (α := T.Index w)).image (Sigma.mk w)) ?_
  rintro ⟨w, i⟩ hk
  refine mem_iUnion₂.2 ⟨w, ?_, mem_image_of_mem _ (mem_univ i)⟩
  show w.length ≤ max n m
  by_contra hc
  push Not at hc
  refine absurd hk (not_le.2 ((diam_le_of_forall_dist_le (half_pos hδ).le ?_).trans_lt
    (half_lt_self hδ)))
  rintro x ⟨p, hp, hpe⟩ x' ⟨p', hp', hpe'⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj hpe
  obtain ⟨h1', h2'⟩ := Prod.mk.inj hpe'
  rw [Prod.dist_eq, Subtype.dist_eq, ← h1, ← h2, ← h1', ← h2']
  refine max_le (hn w ((le_max_left _ _).trans hc.le) i _ _) ?_
  rw [dist_levelAt]
  refine (mul_le_mul_of_nonneg_left (b := dist p.2 p'.2) (c := 1) ?_ (by positivity)).trans ?_
  · obtain ⟨a1, a2⟩ := T.mem_column_of_mem_model hp
    obtain ⟨b1, b2⟩ := T.mem_column_of_mem_model hp'
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  · rw [mul_one]
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      ((le_max_right _ _).trans hc.le)).trans hm.le

/-- A hole with its disc is, in a chart, a shell with a disc, so it shrinks in null families. -/
theorem shrinksInNullFamilies_levelHole [Nontrivial U] (k : Σ w, T.Index w) :
    DecompositionSpace.ShrinksInNullFamilies (T.levelHole k) := by
  obtain ⟨w, i⟩ := k
  set κ := T.chart w i with hκ
  have hemb := T.isOpenEmbedding w i
  have : Nonempty (U × ℝ) := ⟨0⟩
  let eI : OpenPartialHomeomorph unitInterval ℝ :=
    { toFun := Subtype.val
      invFun := projIcc 0 1 zero_le_one
      source := Subtype.val ⁻¹' Ioo 0 1
      target := Ioo 0 1
      map_source' := fun _ h => h
      map_target' := fun x hx => by
        simp only [mem_preimage, projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
        exact hx
      left_inv' := fun x _ => projIcc_val zero_le_one x
      right_inv' := fun x hx => by rw [projIcc_of_mem _ (Ioo_subset_Icc_self hx)]
      open_source := isOpen_Ioo.preimage continuous_subtype_val
      open_target := isOpen_Ioo
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := continuous_projIcc.continuousOn }
  set c := levelAt w 0 with hc
  set l : ℝ := (1 / 3) ^ w.length with hl
  have hl0 : 0 < l := by positivity
  set b := T.width w i with hb
  have hb0 := T.width_pos w i
  have hbne : b ≠ 0 := hb0.ne'
  have hcont := T.continuous_height w i
  let G : (U × ℝ) × ℝ ≃ₜ U × (ℝ × ℝ) :=
    { toFun := fun p => (p.1.1, (p.1.2 / (2 * b), 3 * ((p.2 - c) / l - T.height w i ‖p.1.1‖)))
      invFun := fun p => ((p.1, p.2.1 * (2 * b)), (p.2.2 / 3 + T.height w i ‖p.1‖) * l + c)
      left_inv := fun p => by
        refine Prod.ext (Prod.ext rfl ?_) ?_ <;> field_simp
        ring
      right_inv := fun p => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> field_simp
        ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e := (OpenPartialHomeomorph.prod (hemb.toOpenPartialHomeomorph κ).symm eI).transHomeomorph G
  have he : ∀ q : (U × ℝ) × ℝ, ∀ x : Y × unitInterval, x.1 = κ q.1 → (x.2 : ℝ) = levelAt w q.2 →
      e x = (q.1.1, (q.1.2 / (2 * b), 3 * (q.2 - T.height w i ‖q.1.1‖))) := by
    intro q x h1 h2
    have h1' : (hemb.toOpenPartialHomeomorph κ).symm x.1 = q.1 := by
      rw [h1]
      exact hemb.toOpenPartialHomeomorph_left_inv κ
    show G ((hemb.toOpenPartialHomeomorph κ).symm x.1, (x.2 : ℝ)) = _
    rw [h1', h2, levelAt_eq w q.2, ← hc, ← hl]
    show (_, (_, 3 * ((c + l * q.2 - c) / l - _))) = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hl0.ne']
  have hsrc : T.levelHole ⟨w, i⟩ ⊆ e.source := by
    intro x hx
    have h2 := T.snd_mem_Ioo hx
    obtain ⟨q, -, hqe⟩ := hx
    exact ⟨⟨q.1, mem_univ _, congrArg Prod.fst hqe⟩, h2⟩
  refine DecompositionSpace.shrinksInNullFamilies_of_chart e hsrc (T.isCompact_levelHole _) ?_
  have himage : e '' T.levelHole ⟨w, i⟩ =
      DecompositionSpace.shellWithDisc U (ℝ × ℝ) (T.thick w i) (1 / 2) := by
    ext z
    constructor
    · rintro ⟨x, ⟨q, hq, hqe⟩, rfl⟩
      rw [he q x (congrArg Prod.fst hqe).symm (congrArg Prod.snd hqe).symm]
      rcases hq with ⟨hs, ht⟩ | ⟨hd, ht⟩
      · refine Or.inl ⟨hs.1, ?_⟩
        rw [T.height_of_ge w i (by linarith [(abs_le.1 hs.1).1]), Prod.norm_def, Real.norm_eq_abs,
          Real.norm_eq_abs]
        refine max_le ?_ (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * b), div_le_iff₀ (by linarith)]
        linarith [hs.2]
      · refine Or.inr ⟨by linarith [hd.1, T.thick_pos w i], ?_⟩
        rw [hd.2, zero_div, ht, sub_self, mul_zero]
        rfl
    · intro hz
      obtain ⟨q, hq, hqz⟩ : ∃ q ∈ T.model w i,
          (q.1.1, (q.1.2 / (2 * b), 3 * (q.2 - T.height w i ‖q.1.1‖))) = z := by
        obtain ⟨u, α, β⟩ := z
        by_cases hu : ‖u‖ ≤ 1 - T.thick w i
        · rcases hz with ⟨h1, h2⟩ | ⟨-, h2⟩
          · have hue : ‖u‖ = 1 - T.thick w i := le_antisymm hu (by linarith [(abs_le.1 h1).1])
            rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h2
            refine ⟨((u, α * (2 * b)), β / 3 + 1 / 2), Or.inl ⟨⟨h1, ?_⟩, ?_⟩, ?_⟩
            · rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * b)]
              nlinarith [h2.1]
            · constructor <;> linarith [(abs_le.1 h2.2).1, (abs_le.1 h2.2).2]
            · rw [T.height_of_ge w i hue.ge, mul_div_cancel_right₀ _ (by linarith : (2 * b) ≠ 0)]
              exact Prod.ext rfl (Prod.ext rfl (by ring))
          · obtain ⟨hα, hβ⟩ := Prod.mk.inj (show (α, β) = (0, 0) from h2)
            exact ⟨((u, 0), T.height w i ‖u‖), Or.inr ⟨⟨hu, rfl⟩, rfl⟩,
              Prod.ext rfl (Prod.ext (by simp [hα]) (by simp [hβ]))⟩
        · push Not at hu
          have h : |‖u‖ - 1| ≤ T.thick w i ∧ ‖(α, β)‖ ≤ 1 / 2 := by
            rcases hz with h | ⟨h1, h2⟩
            · exact h
            · refine ⟨abs_le.2 ⟨by linarith, by linarith [T.thick_pos w i]⟩, ?_⟩
              rw [show (α, β) = (0 : ℝ × ℝ) from h2, norm_zero]
              norm_num
          rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, max_le_iff] at h
          refine ⟨((u, α * (2 * b)), β / 3 + 1 / 2), Or.inl ⟨⟨h.1, ?_⟩, ?_⟩, ?_⟩
          · rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * b)]
            nlinarith [h.2.1]
          · constructor <;> linarith [(abs_le.1 h.2.2).1, (abs_le.1 h.2.2).2]
          · rw [T.height_of_ge w i hu.le, mul_div_cancel_right₀ _ (by linarith : (2 * b) ≠ 0)]
            exact Prod.ext rfl (Prod.ext rfl (by ring))
      have hlev := levelAt_mem_Ioo w (column_subset_Ioo (T.mem_column_of_mem_model hq))
      exact ⟨(κ q.1, ⟨levelAt w q.2, Ioo_subset_Icc_self hlev⟩), ⟨q, hq, rfl⟩,
        (he q _ rfl rfl).trans hqz⟩
  rw [himage]
  exact DecompositionSpace.shrinksInNullFamilies_shellWithDisc (T.thick_pos w i)
    (T.thick_lt_one w i) (by norm_num)

omit [CompactSpace Y] in
/-- The edge of each torus is a limit of points that are not limits of enlarged holes. -/
theorem edge_levelHole [Nontrivial U] (k : Σ w, T.Index w) :
    (T.levelHole k ∩ closure (closure (⋃ l, T.levelHole l))ᶜ).Nonempty := by
  obtain ⟨w, i⟩ := k
  obtain ⟨u₀, hu₀⟩ : ∃ u : U, ‖u‖ = 1 + T.thick w i :=
    exists_norm_eq U (by linarith [T.thick_pos w i])
  set a := T.thick w i
  have ha := T.thick_pos w i
  set F : Set Y := (⋃ j ∈ ({i}ᶜ : Set (T.Index w)), T.torus w j ∪
    T.chart w j '' flatAnnulus (1 - T.thick w j - T.slope w j) (1 - T.thick w j)) with hF
  have hFc : IsClosed F := (Set.toFinite _).isClosed_biUnion fun j _ =>
    (T.isCompact_torus w j).isClosed.union
      ((isCompact_flatAnnulus _ _).image (T.isOpenEmbedding w j).continuous).isClosed
  set W : Set (Y × unitInterval) := {x | x.1 ∈ T.chart w i '' {p | 1 + a < ‖p.1‖} ∧ x.1 ∉ F ∧
    levelAt w (1 / 3) < x.2 ∧ (x.2 : ℝ) < levelAt w (2 / 3)} with hW
  have hWo : IsOpen W :=
    (((T.isOpenEmbedding w i).isOpenMap _
      (isOpen_lt continuous_const continuous_fst.norm)).preimage continuous_fst).inter
      ((hFc.isOpen_compl.preimage continuous_fst).inter
        ((isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)))
  have hWd : Disjoint W (⋃ l, T.levelHole l) := by
    rw [disjoint_left]
    rintro x ⟨⟨P, hP, hPx⟩, hxF, hs1, hs2⟩ hx
    obtain ⟨⟨v, j⟩, hxv⟩ := mem_iUnion.1 hx
    obtain ⟨q, hq, hqe⟩ := hxv
    obtain ⟨hqz, hqs⟩ := Prod.mk.inj hqe
    obtain ⟨t, ht, hts⟩ : ∃ t ∈ Ioo (1 / 3 : ℝ) (2 / 3), levelAt w t = x.2 := by
      have hl0 : (0 : ℝ) < (1 / 3) ^ w.length := by positivity
      rw [levelAt_eq w (1 / 3)] at hs1
      rw [levelAt_eq w (2 / 3)] at hs2
      refine ⟨((x.2 : ℝ) - levelAt w 0) / (1 / 3) ^ w.length, ⟨?_, ?_⟩, ?_⟩
      · rw [lt_div_iff₀ hl0]; linarith
      · rw [div_lt_iff₀ hl0]; linarith
      · rw [levelAt_eq w, mul_div_cancel₀ _ hl0.ne']; ring
    have htc : t ∈ column := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hlev : levelAt v q.2 = levelAt w t := hqs.trans hts.symm
    rcases word_cases v w with rfl | ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨u, y, z, e, rfl, rfl⟩
    · have hqt : q.2 = t := (levelAt_strictMono v).injective hlev
      by_cases hji : j = i
      · subst hji
        have hq1 : q.1 = P := (T.isOpenEmbedding v j).injective (hqz.trans hPx.symm)
        rcases hq with ⟨hs, -⟩ | ⟨hd, -⟩
        · rw [hq1] at hs
          linarith [show 1 + a < ‖P.1‖ from hP, (abs_le.1 hs.1).2]
        · rw [hq1] at hd
          linarith [show 1 + a < ‖P.1‖ from hP, hd.1]
      refine hxF (mem_iUnion₂.2 ⟨j, hji, ?_⟩)
      rcases hq with ⟨hs, -⟩ | ⟨hd, hh⟩
      · exact Or.inl ⟨q.1, hs, hqz⟩
      · refine Or.inr ⟨q.1, ⟨(not_le.1 fun hr => ?_).le, hd.1, hd.2⟩, hqz⟩
        rw [T.height_of_le v j hr, hqt] at hh
        rcases special_eq (T.side v j) with h | h <;> rw [h] at hh <;> linarith [ht.1, ht.2]
    · exact levelAt_ne_middle hy (T.mem_column_of_mem_model hq) (Ioo_subset_Icc_self ht) hlev
    · obtain ⟨k, hk⟩ := T.exists_openTorus y hy v i
      exact T.not_mem_hole_of_longer hy (hk ⟨P, hPx⟩) htc ⟨q, hq, Prod.ext hqz hlev⟩
    · exact levelAt_ne_of_branch (T.mem_column_of_mem_model hq) htc hlev
  have hWc : W ⊆ (closure (⋃ l, T.levelHole l))ᶜ := fun x hx hxc =>
    (disjoint_left.1 (hWd.closure_right hWo)) hx hxc
  have hmid : levelAt w (1 / 2) ∈ Ioo (0 : ℝ) 1 := levelAt_mem_Ioo w (by norm_num)
  set mid : unitInterval := ⟨levelAt w (1 / 2), Ioo_subset_Icc_self hmid⟩ with hmid'
  set g : ℝ → Y × unitInterval := fun s => (T.chart w i (s • u₀, 0), mid) with hg
  have hgc : Continuous g :=
    ((T.isOpenEmbedding w i).continuous.comp
      ((continuous_id.smul continuous_const).prodMk continuous_const)).prodMk continuous_const
  have hx₀ : g 1 ∈ T.levelHole ⟨w, i⟩ := by
    refine ⟨((u₀, 0), 1 / 2), Or.inl ⟨⟨?_, ?_⟩, by norm_num, by norm_num⟩, ?_⟩
    · rw [hu₀, add_sub_cancel_left, abs_of_pos ha]
    · rw [abs_zero]; exact (T.width_pos w i).le
    · simp [g, mid, place]
  refine ⟨g 1, hx₀, mem_closure_of_tendsto (b := 𝓝[>] (1 : ℝ))
    ((hgc.tendsto 1).mono_left nhdsWithin_le_nhds) ?_⟩
  have hout : (g 1).1 ∉ F := by
    intro h
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.1 h
    obtain ⟨q, hq, hqe⟩ := hx₀
    have hin : (g 1).1 ∈ T.torus w i := ⟨(u₀, 0), ⟨by rw [hu₀, add_sub_cancel_left, abs_of_pos ha],
      by rw [abs_zero]; exact (T.width_pos w i).le⟩, by simp [g]⟩
    rcases hj' with hj' | hj'
    · exact disjoint_left.1 (T.disjoint_torus w i j (Ne.symm hj)) hin hj'
    · exact disjoint_left.1 (T.disjoint_annulus w (Ne.symm hj)) hj' hin
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    ((hFc.isOpen_compl.preimage (continuous_fst.comp hgc)).mem_nhds hout)] with s hs hsF
  refine hWc ⟨⟨(s • u₀, 0), ?_, rfl⟩, hsF, levelAt_strictMono w (by norm_num),
    levelAt_strictMono w (by norm_num)⟩
  show 1 + a < ‖s • u₀‖
  rw [norm_smul, hu₀, Real.norm_of_nonneg (le_of_lt (one_pos.trans hs))]
  nlinarith [show (1 : ℝ) < s from hs]

/-- The design of the handle at the levels: what is left when the open tori times the open middle
thirds are taken out. -/
def design : Set (Y × unitInterval) :=
  {x | ∀ w i, x.1 ∈ T.openTorus w i →
    (x.2 : ℝ) ∈ Ioo (levelAt w (1 / 3)) (levelAt w (2 / 3)) → False}

omit [NormedSpace ℝ U] [FiniteDimensional ℝ U] [CompactSpace Y] in
theorem isClosed_design : IsClosed T.design := by
  rw [← isOpen_compl_iff]
  have : T.designᶜ = ⋃ w, ⋃ i, (Prod.fst ⁻¹' T.openTorus w i) ∩
      ((fun x : Y × unitInterval => (x.2 : ℝ)) ⁻¹' Ioo (levelAt w (1 / 3)) (levelAt w (2 / 3))) := by
    ext x
    simp only [design, mem_compl_iff, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    push Not
    simp
  rw [this]
  exact isOpen_iUnion fun w => isOpen_iUnion fun i =>
    ((T.isOpen_openTorus w i).preimage continuous_fst).inter
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))

omit [CompactSpace Y] in
/-- The enlarged holes cover the complement of the design. -/
theorem exists_levelHole {x : Y × unitInterval} (hx : x ∉ T.design) : ∃ k, x ∈ T.levelHole k := by
  simp only [design, mem_ofPred_eq] at hx
  push Not at hx
  obtain ⟨w, i, hxT, hs, -⟩ := hx
  obtain ⟨p, hp, hpe⟩ := hxT
  have hl0 : (0 : ℝ) < (1 / 3) ^ w.length := by positivity
  obtain ⟨hs1, hs2⟩ := hs
  rw [levelAt_eq w (1 / 3)] at hs1
  rw [levelAt_eq w (2 / 3)] at hs2
  refine ⟨⟨w, i⟩, (p, ((x.2 : ℝ) - levelAt w 0) / (1 / 3) ^ w.length),
    Or.inl ⟨openShell_subset_shell _ _ hp, ?_, ?_⟩, Prod.ext hpe ?_⟩
  · rw [le_div_iff₀ hl0]; linarith
  · rw [div_le_iff₀ hl0]; linarith
  · show levelAt w _ = _
    rw [levelAt_eq w, mul_div_cancel₀ _ hl0.ne']; ring

end LevelTori

end DiscEmbedding
