/-
Charts round the components on the back of a stage, with their spanning discs.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StagePattern
import Canon.Lemmas.DiscEmbedding.Endgame.TowerTori

/-!
# Charts about the back pattern of a stage

Where `|x| < 1` the saddle block is `(-1, 1)` times a planar region, whatever `x`. In the back of
the handle this gives each component an open cell: the tube round the hole above `z = -3 / 2`
closed by a cap over the rest of the bottom. In radial coordinates of tube and cap a component,
shrunk to half its section, is a standard shell, and the flat disc inside it meets only the other
component of its pair. So the back pattern of a stage is a charted pattern.
-/

open Set Metric Topology
open scoped Real

namespace DiscEmbedding

namespace StageHandle

open SaddleBlock BingWhitehead

noncomputable section

/-- The height above the circle of radius `r`: falling on the cap and on the tube. -/
def chartHeight (r : ℝ) : ℝ := -1 + 28 * max 0 (1 / 4 - r) - max 0 (r - 1 / 4) / 3

/-- The radius at a height. -/
def chartRadius (z : ℝ) : ℝ := 1 / 4 + 3 * max 0 (-1 - z) - max 0 (z + 1) / 28

theorem chartRadius_chartHeight (r : ℝ) : chartRadius (chartHeight r) = r := by
  rcases le_total r (1 / 4) with h | h
  · rw [chartRadius, chartHeight, max_eq_right (by linarith : 0 ≤ 1 / 4 - r),
      max_eq_left (by linarith : r - 1 / 4 ≤ 0)]
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [chartRadius, chartHeight, max_eq_left (by linarith : 1 / 4 - r ≤ 0),
      max_eq_right (by linarith : 0 ≤ r - 1 / 4)]
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem chartHeight_chartRadius (z : ℝ) : chartHeight (chartRadius z) = z := by
  rcases le_total z (-1) with h | h
  · rw [chartRadius, chartHeight, max_eq_right (by linarith : 0 ≤ -1 - z),
      max_eq_left (by linarith : z + 1 ≤ 0)]
    rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  · rw [chartRadius, chartHeight, max_eq_left (by linarith : -1 - z ≤ 0),
      max_eq_right (by linarith : 0 ≤ z + 1)]
    rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    ring

theorem chartHeight_mem {r : ℝ} (h : 1 / 8 ≤ r) (h' : r < 7 / 4) :
    chartHeight r ∈ Ioc (-3 / 2 : ℝ) (5 / 2) := by
  rcases le_total r (1 / 4) with hr | hr
  · rw [chartHeight, max_eq_right (by linarith : 0 ≤ 1 / 4 - r),
      max_eq_left (by linarith : r - 1 / 4 ≤ 0)]
    exact ⟨by linarith, by linarith⟩
  · rw [chartHeight, max_eq_left (by linarith : 1 / 4 - r ≤ 0),
      max_eq_right (by linarith : 0 ≤ r - 1 / 4)]
    exact ⟨by linarith, by linarith⟩

theorem chartRadius_mem {z : ℝ} (h : -3 / 2 < z) (h' : z ≤ 5 / 2) :
    1 / 8 ≤ chartRadius z ∧ chartRadius z < 7 / 4 := by
  rcases le_total z (-1) with hz | hz
  · rw [chartRadius, max_eq_right (by linarith : 0 ≤ -1 - z),
      max_eq_left (by linarith : z + 1 ≤ 0)]
    exact ⟨by linarith, by linarith⟩
  · rw [chartRadius, max_eq_left (by linarith : -1 - z ≤ 0),
      max_eq_right (by linarith : 0 ≤ z + 1)]
    exact ⟨by linarith, by linarith⟩

/-- Half the width of the shrunk section at a height. -/
def chartWidth (z : ℝ) : ℝ := 5 / 8 - max (-(1 / 8)) (min (1 / 8) (z + 5 / 4))

theorem chartWidth_mem (z : ℝ) : chartWidth z ∈ Icc (1 / 2 : ℝ) (3 / 4) := by
  rw [chartWidth]
  constructor
  · linarith [max_le (show (-(1 / 8) : ℝ) ≤ 1 / 8 by norm_num) (min_le_left (1 / 8 : ℝ) (z + 5 / 4))]
  · linarith [le_max_left (-(1 / 8) : ℝ) (min (1 / 8) (z + 5 / 4))]

/-- The width of the slab of the chart at a height. -/
def slabWidth (z : ℝ) : ℝ := 21 / 16 * chartWidth z

/-- The radial coordinate of the chart, squashed into the disc of radius `7 / 4`. -/
def chartDisc (w : ℂ) : ℂ := (4 : ℝ) • radial w

theorem norm_chartDisc (w : ℂ) : ‖chartDisc w‖ = 4 * shrinkRadius ‖w‖ := by
  rw [chartDisc, norm_smul, Real.norm_of_nonneg (by norm_num), norm_radial]

theorem chartDisc_of_le {w : ℂ} (h : ‖w‖ ≤ 3 / 2) : chartDisc w = w := by
  rw [chartDisc, radial_of_le h, smul_smul]
  norm_num

/-- A point of the chart in the block times the interval, before the symmetry. -/
def slabPoint (q : ℂ × ℝ) : (ℝ × ℝ × ℝ) × ℝ :=
  let r := max (1 / 8) ‖chartDisc q.1‖
  let e := r⁻¹ • square (chartDisc q.1)
  ((3 * radial q.2 * chartWidth (chartHeight r), e.1 * (max (chartHeight r) (-1) + 2),
    chartHeight r), e.2)

/-- The coordinates of a point of the slab. -/
def slabCoord (P : (ℝ × ℝ × ℝ) × ℝ) : ℂ × ℝ :=
  (round (chartRadius P.1.2.2 • (P.1.2.1 / (max P.1.2.2 (-1) + 2), P.2)),
    P.1.1 / (3 * chartWidth P.1.2.2))

/-- The slab about a hole above `z = -3 / 2`. -/
def slab : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  {P | -3 / 2 < P.1.2.2 ∧ |P.1.1| < slabWidth P.1.2.2}

theorem slabPoint_bounds (q : ℂ × ℝ) :
    slabPoint q ∈ slab ∧ (slabPoint q).1.2.2 ≤ 5 / 2 ∧ |(slabPoint q).1.1| < 1 ∧
      |(slabPoint q).1.2.1| ≤ max (slabPoint q).1.2.2 (-1) + 2 ∧ |(slabPoint q).2| ≤ 1 ∧
      (|(slabPoint q).1.2.1| = max (slabPoint q).1.2.2 (-1) + 2 ∨ |(slabPoint q).2| = 1 ∨
        (slabPoint q).1.2.2 = 5 / 2) := by
  set r := max (1 / 8) ‖chartDisc q.1‖ with hr
  have hr0 : 1 / 8 ≤ r := le_max_left _ _
  have hr1 : r < 7 / 4 := max_lt (by norm_num) (by
    rw [norm_chartDisc]; linarith [shrinkRadius_lt ‖q.1‖])
  obtain ⟨hz1, hz2⟩ := chartHeight_mem hr0 hr1
  obtain ⟨hk1, hk2⟩ := chartWidth_mem (chartHeight r)
  set e := r⁻¹ • square (chartDisc q.1) with he
  have hne : ‖e‖ ≤ 1 := by
    rw [he, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), norm_square,
      inv_mul_le_one₀ (by linarith)]
    exact le_max_right _ _
  have hv : |radial q.2| < 7 / 16 := by
    rw [← Real.norm_eq_abs, norm_radial]; exact shrinkRadius_lt _
  have hd : 1 ≤ max (chartHeight r) (-1) + 2 := by linarith [le_max_right (chartHeight r) (-1)]
  have hx : |3 * radial q.2 * chartWidth (chartHeight r)| =
      3 * |radial q.2| * chartWidth (chartHeight r) := by
    rw [abs_mul, abs_mul, abs_of_pos (three_pos : (0 : ℝ) < 3), abs_of_nonneg (a := chartWidth _)
      (by linarith)]
  have hy : |e.1 * (max (chartHeight r) (-1) + 2)| = |e.1| * (max (chartHeight r) (-1) + 2) := by
    rw [abs_mul, abs_of_nonneg (a := max (chartHeight r) (-1) + 2) (by linarith)]
  refine ⟨⟨hz1, ?_⟩, hz2, ?_, ?_, (norm_snd_le e).trans hne, ?_⟩
  · show |3 * radial q.2 * chartWidth (chartHeight r)| < slabWidth (chartHeight r)
    rw [hx, slabWidth]
    nlinarith [mul_lt_mul_of_pos_right hv (show 0 < chartWidth (chartHeight r) by linarith)]
  · show |3 * radial q.2 * chartWidth (chartHeight r)| < 1
    rw [hx]
    nlinarith [abs_nonneg (radial q.2)]
  · show |e.1 * (max (chartHeight r) (-1) + 2)| ≤ max (chartHeight r) (-1) + 2
    rw [hy]
    exact mul_le_of_le_one_left (by linarith) ((norm_fst_le e).trans hne)
  · show |e.1 * _| = _ ∨ |e.2| = 1 ∨ chartHeight r = 5 / 2
    rcases le_total ‖chartDisc q.1‖ (1 / 8) with h | h
    · refine Or.inr (Or.inr ?_)
      rw [hr, max_eq_left h, chartHeight]
      norm_num
    · have hn : ‖e‖ = 1 := by
        rw [he, norm_smul, norm_inv, Real.norm_of_nonneg (by linarith), norm_square, hr,
          max_eq_right h, inv_mul_cancel₀ (by linarith : ‖chartDisc q.1‖ ≠ 0)]
      rw [Prod.norm_def] at hn
      rcases max_choice ‖e.1‖ ‖e.2‖ with h' | h' <;> rw [h', Real.norm_eq_abs] at hn
      · left; rw [hy, hn, one_mul]; rfl
      · right; left; exact hn

theorem slabCoord_slabPoint (q : ℂ × ℝ) :
    slabCoord (slabPoint q) = (chartDisc q.1, radial q.2) := by
  set r := max (1 / 8) ‖chartDisc q.1‖
  have hr0 : r ≠ 0 := by linarith [le_max_left (1 / 8 : ℝ) ‖chartDisc q.1‖]
  have hd : max (chartHeight r) (-1) + 2 ≠ 0 := by linarith [le_max_right (chartHeight r) (-1)]
  have hk : chartWidth (chartHeight r) ≠ 0 := by linarith [(chartWidth_mem (chartHeight r)).1]
  simp only [slabCoord, slabPoint]
  refine Prod.ext ?_ ?_
  · show round (chartRadius (chartHeight r) • _) = _
    rw [chartRadius_chartHeight, mul_div_cancel_right₀ _ hd]
    show round (r • (r⁻¹ • square (chartDisc q.1))) = _
    rw [smul_inv_smul₀ hr0, round_square]
  · show 3 * radial q.2 * chartWidth (chartHeight r) / (3 * chartWidth (chartHeight r)) = _
    field_simp

theorem slabPoint_injective : Function.Injective slabPoint := fun q q' h => by
  have := congrArg slabCoord h
  rw [slabCoord_slabPoint, slabCoord_slabPoint, Prod.mk.injEq, chartDisc, chartDisc] at this
  exact Prod.ext (radial_injective (smul_right_injective ℂ (by norm_num : (4 : ℝ) ≠ 0) this.1))
    (radial_injective this.2)

theorem continuous_slabCoord : Continuous slabCoord := by
  have hz : Continuous fun P : (ℝ × ℝ × ℝ) × ℝ => P.1.2.2 := by fun_prop
  refine (continuous_round.comp ?_).prodMk ?_
  · refine ((by unfold chartRadius; fun_prop : Continuous chartRadius).comp hz).smul
      (Continuous.prodMk (Continuous.div (by fun_prop) (by fun_prop) fun P => ?_) (by fun_prop))
    linarith [le_max_right P.1.2.2 (-1)]
  · refine Continuous.div (by fun_prop) (continuous_const.mul
      ((by unfold chartWidth; fun_prop : Continuous chartWidth).comp hz)) fun P => ?_
    have := (chartWidth_mem P.1.2.2).1
    positivity

theorem continuous_slabPoint : Continuous slabPoint := by
  have hd : Continuous fun q : ℂ × ℝ => chartDisc q.1 :=
    (continuous_radial.comp continuous_fst).const_smul (4 : ℝ)
  have hr : Continuous fun q : ℂ × ℝ => max (1 / 8) ‖chartDisc q.1‖ :=
    continuous_const.max hd.norm
  have hz : Continuous fun q : ℂ × ℝ => chartHeight (max (1 / 8) ‖chartDisc q.1‖) :=
    (by unfold chartHeight; fun_prop : Continuous chartHeight).comp hr
  have he : Continuous fun q : ℂ × ℝ =>
      (max (1 / 8) ‖chartDisc q.1‖)⁻¹ • square (chartDisc q.1) :=
    (hr.inv₀ fun q => by linarith [le_max_left (1 / 8 : ℝ) ‖chartDisc q.1‖]).smul
      (continuous_square.comp hd)
  refine Continuous.prodMk (Continuous.prodMk ?_ ((he.fst.mul ?_).prodMk hz)) he.snd
  · exact ((continuous_const.mul (continuous_radial.comp continuous_snd)).mul
      ((by unfold chartWidth; fun_prop : Continuous chartWidth).comp hz))
  · exact (hz.max continuous_const).add continuous_const

/-- The block times the interval, after the symmetry, in the back of the handle. -/
def backSet (ε : Bool) : Set ((ℝ × ℝ × ℝ) × ℝ) :=
  {P | (sheet ε P.1, P.2) ∈ thickBlock ∧ ‖(toHandle (sheet ε P.1, P.2)).2‖ = 1}

theorem gaugeA_swap_le_one_iff {q : ℝ × ℝ × ℝ} : gaugeA (swap q) ≤ 1 ↔
    |q.1| ≤ 1 ∧ -1 ≤ q.2.2 ∧ |q.2.1| ≤ q.2.2 + 2 ∧ q.2.2 ≤ 5 / 2 := by
  simp only [gaugeA, swap, max_le_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, by linarith, by linarith, by linarith⟩

theorem slabPoint_mem_backSet (ε : Bool) (q : ℂ × ℝ) : slabPoint q ∈ backSet ε := by
  obtain ⟨⟨hz, -⟩, hz', hx, hy, hu, hor⟩ := slabPoint_bounds q
  set P := slabPoint q
  have hg : blockGauge P.1 ≤ 1 := by
    rw [blockGauge]
    rcases le_total P.1.2.2 (-1) with h | h
    · rw [max_eq_right h] at hy
      refine min_le_of_left_le ?_
      simp only [gaugeA, max_le_iff]
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rw [max_eq_left h] at hy
      exact min_le_of_right_le (gaugeA_swap_le_one_iff.2 ⟨hx.le, h, hy, hz'⟩)
  refine ⟨⟨(blockGauge_sheet ε P.1).trans_le hg, abs_le.1 hu⟩, ?_⟩
  have hle : |(blockMap (sheet ε P.1)).2| ≤ 1 := (_root_.norm_snd_le _).trans
    ((norm_blockMap _).trans_le ((blockGauge_sheet ε P.1).trans_le hg))
  rw [norm_toHandle_snd]
  rcases hor with h | h | h
  rotate_left
  · exact le_antisymm (max_le hle hu) (h.ge.trans (le_max_right _ _))
  all_goals
    have hbot : P.1 ∈ bottom := by
      rcases lt_or_ge P.1.2.2 (-1) with h' | h'
      · refine Or.inr (mem_faceA_iff.2 ⟨?_, ⟨hz.le, h'.le⟩, by linarith⟩)
        first
          | (rw [max_eq_right h'.le] at h; linarith)
          | linarith
      · refine Or.inl (mem_band_iff.2 ⟨hx.le, ⟨h', hz'⟩, by rwa [max_eq_left h'] at hy, ?_⟩)
        first
          | (left; rwa [max_eq_left h'] at h)
          | (right; exact h)
    refine le_antisymm (max_le hle hu) (le_trans (le_of_eq ?_) (le_max_left _ _))
    cases ε
    · show 1 = |(blockMap P.1).2|
      rw [blockMap_bottom hbot, abs_neg, abs_one]
    · show 1 = |(blockMap (swap P.1)).2|
      rw [blockMap_top (show swap (swap P.1) ∈ bottom by rwa [swap_swap]), abs_one]

/-- The back of the handle above the slab is the image of the chart. -/
theorem exists_slabPoint_eq {ε : Bool} {P : (ℝ × ℝ × ℝ) × ℝ} (hP : P ∈ backSet ε)
    (hs : P ∈ slab) : ∃ q, slabPoint q = P := by
  obtain ⟨⟨hg, hu⟩, hback⟩ := hP
  obtain ⟨hz, hx⟩ := hs
  have hu1 : |P.2| ≤ 1 := abs_le.2 hu
  replace hg : blockGauge P.1 ≤ 1 := blockGauge_sheet ε P.1 ▸ hg
  obtain ⟨hk1, hk2⟩ := chartWidth_mem P.1.2.2
  have hx1 : |P.1.1| < 1 := by
    have : slabWidth P.1.2.2 ≤ 21 / 16 * (3 / 4) := by rw [slabWidth]; linarith
    linarith
  have hyz : |P.1.2.1| ≤ max P.1.2.2 (-1) + 2 ∧ P.1.2.2 ≤ 5 / 2 := by
    rcases min_le_iff.1 (show min _ _ ≤ (1 : ℝ) from hg) with h | h
    · simp only [gaugeA, max_le_iff] at h
      exact ⟨by linarith [le_max_right P.1.2.2 (-1)], by linarith⟩
    · obtain ⟨-, h2, h3, h4⟩ := gaugeA_swap_le_one_iff.1 h
      exact ⟨h3.trans (by linarith [le_max_left P.1.2.2 (-1)]), h4⟩
  set d := max P.1.2.2 (-1) + 2 with hd
  have hd1 : 1 ≤ d := by linarith [le_max_right P.1.2.2 (-1)]
  set r := chartRadius P.1.2.2
  obtain ⟨hr0, hr1⟩ := chartRadius_mem hz hyz.2
  set e : ℝ × ℝ := (P.1.2.1 / d, P.2)
  have hne : ‖e‖ ≤ 1 := max_le (by
    show ‖P.1.2.1 / d‖ ≤ 1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < d), div_le_one (by linarith)]
    exact hyz.1) hu1
  have hnorm : ‖round (r • e)‖ = r * ‖e‖ := by
    rw [norm_round, norm_smul, Real.norm_of_nonneg (by linarith)]
  have hmax : max (1 / 8) ‖round (r • e)‖ = r := by
    rcases eq_or_lt_of_le hyz.2 with h | h
    · have hr8 : r = 1 / 8 := by
        show chartRadius P.1.2.2 = _
        rw [h, chartRadius]; norm_num
      rw [hnorm, hr8, max_eq_left (mul_le_of_le_one_right (by norm_num) hne)]
    · suffices he1 : ‖e‖ = 1 by rw [hnorm, he1, mul_one, max_eq_right hr0]
      by_contra hne1
      have hlt := lt_of_le_of_ne hne hne1
      have hy' : |P.1.2.1| < d := by
        have := (_root_.norm_fst_le e).trans_lt hlt
        rw [show e.1 = P.1.2.1 / d from rfl, Real.norm_eq_abs, abs_div,
          abs_of_pos (by linarith : 0 < d), div_lt_one (by linarith)] at this
        exact this
      have hg1 : blockGauge P.1 < 1 := by
        rw [blockGauge, min_lt_iff]
        rcases le_or_gt P.1.2.2 (-1) with h' | h'
        · left
          rw [hd, max_eq_right h'] at hy'
          simp only [gaugeA, max_lt_iff]
          exact ⟨by linarith, by linarith, by linarith, by linarith⟩
        · right
          rw [hd, max_eq_left h'.le] at hy'
          simp only [gaugeA, swap, max_lt_iff]
          exact ⟨hx1, by linarith, by linarith, by linarith⟩
      rw [norm_toHandle_snd] at hback
      have h2 : |(blockMap (sheet ε P.1)).2| < 1 :=
        (_root_.norm_snd_le (blockMap (sheet ε P.1))).trans_lt
          ((norm_blockMap _).trans_lt ((blockGauge_sheet ε P.1).trans_lt hg1))
      exact (max_lt h2 ((_root_.norm_snd_le e).trans_lt hlt)).ne hback
  obtain ⟨w, hw⟩ : ∃ w, chartDisc w = round (r • e) := by
    have hm : (4 : ℝ)⁻¹ • round (r • e) ∈ range (radial : ℂ → ℂ) := by
      rw [range_radial, mem_ball_zero_iff, norm_smul, hnorm, Real.norm_of_nonneg (by norm_num)]
      have : r * ‖e‖ ≤ r := mul_le_of_le_one_right (by linarith) hne
      linarith
    obtain ⟨w, hw⟩ := hm
    exact ⟨w, by rw [chartDisc, hw, smul_inv_smul₀ (by norm_num : (4 : ℝ) ≠ 0)]⟩
  obtain ⟨v, hv⟩ : P.1.1 / (3 * chartWidth P.1.2.2) ∈ range (radial : ℝ → ℝ) := by
    rw [range_radial, mem_ball_zero_iff, Real.norm_eq_abs, abs_div,
      abs_of_pos (show 0 < 3 * chartWidth P.1.2.2 by linarith), div_lt_iff₀ (by linarith)]
    rw [slabWidth] at hx
    linarith
  refine ⟨(w, v), ?_⟩
  have hz' : chartHeight r = P.1.2.2 := chartHeight_chartRadius _
  simp only [slabPoint, hw, hmax, hv, hz', square_round, inv_smul_smul₀ (by linarith : r ≠ 0), e]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl
  · have : chartWidth P.1.2.2 ≠ 0 := by linarith
    field_simp
  · show P.1.2.1 / d * d = _
    rw [div_mul_cancel₀ _ (by linarith : d ≠ 0)]

/-- A point of the back of the handle as a point of the solid torus. -/
def toTorus (ε : Bool) (P : (ℝ × ℝ × ℝ) × ℝ) (h : P ∈ backSet ε) : SolidTorus ℂ :=
  (⟨(toHandle (sheet ε P.1, P.2)).1, mem_closedBall_zero_iff.2 ((_root_.norm_fst_le _).trans
    (mem_closedBall_zero_iff.1 (bijOn_toHandle.mapsTo h.1)))⟩,
    angleOf (toHandle (sheet ε P.1, P.2)).2)

theorem toTorus_eq {ε : Bool} {P : (ℝ × ℝ × ℝ) × ℝ} (h : P ∈ backSet ε) :
    (((toTorus ε P h).1 : ℂ), (AddCircle.toCircle (toTorus ε P h).2 : ℂ)) =
      toHandle (sheet ε P.1, P.2) := by
  refine Prod.ext rfl ?_
  show (AddCircle.toCircle (angleOf _) : ℂ) = _
  rw [toCircle_angleOf (norm_ne_zero_iff.1 (by rw [h.2]; norm_num)), h.2, inv_one, one_smul]

theorem toTorus_inj {ε : Bool} {P P' : (ℝ × ℝ × ℝ) × ℝ} {h : P ∈ backSet ε}
    {h' : P' ∈ backSet ε} (he : toTorus ε P h = toTorus ε P' h') : P = P' := by
  have h2 := bijOn_toHandle.injOn h.1 h'.1
    (by rw [← toTorus_eq h, ← toTorus_eq h', he])
  simp only [Prod.mk.injEq] at h2
  exact Prod.ext (Function.LeftInverse.injective (sheet_sheet ε) h2.1) h2.2

/-- The chart about a component, in its copy of the solid torus. -/
def slabChart (ε : Bool) (q : ℂ × ℝ) : SolidTorus ℂ :=
  toTorus ε (slabPoint q) (slabPoint_mem_backSet ε q)

theorem slabChart_mem_interior (ε : Bool) (q : ℂ × ℝ) : slabChart ε q ∈ torusInterior ℂ := by
  obtain ⟨⟨hz, -⟩, -, hx, -, -, -⟩ := slabPoint_bounds q
  set P := slabPoint q with hP
  have h := slabPoint_mem_backSet ε q
  show ‖(toHandle (sheet ε P.1, P.2)).1‖ < 1
  refine lt_of_le_of_ne ((_root_.norm_fst_le _).trans
    (mem_closedBall_zero_iff.1 (bijOn_toHandle.mapsTo h.1))) fun h1 => ?_
  obtain ⟨p, hp, hpe⟩ := bijOn_edgeMap.surjOn (mem_sphere_zero_iff_norm.2 h1)
  set t := (blockMap (sheet ε P.1)).2
  have ht : t ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((_root_.norm_snd_le _).trans
    ((norm_blockMap _).trans_le h.1.1))
  have hmove : move t p = sheet ε P.1 := bijOn_blockMap.injOn
    (block_eq.symm.subset (Or.inl (Or.inl ⟨(t, p), ⟨ht, edge_subset_surface hp⟩, rfl⟩))) h.1.1
    (by rw [blockMap_edge ht hp]; exact Prod.ext hpe rfl)
  have key : ∀ {s : ℝ} {r : ℝ × ℝ × ℝ}, s ∈ Icc (-1 : ℝ) 1 → r ∈ edge → move s r = P.1 → False := by
    intro s r hs hr he
    have hbend : |r.1| ≤ 1 := (abs_bend_le_one_iff (slope_pos hs)).1
      (show |(move s r).1| ≤ 1 by rw [he]; exact hx.le)
    have hr1 : (move s r).1 = r.1 := bend_of_abs_le _ hbend
    rcases hr with hr | hr
    · rcases outerA_cases hr.1 with h' | h'
      · rw [he] at hr1
        rw [← hr1] at h'
        linarith
      · have := move_z_of_stripA s hr.1.1
        rw [he, h'] at this
        unfold SaddleBlock.slope at this
        linarith [hs.1]
    · have h' : |r.1| = 1 := hr.2
      rw [← hr1, he] at h'
      linarith
  cases ε
  · exact key ht hp hmove
  · refine key (neg_mem_Icc ht) (swap_mem_edge hp) ?_
    rw [← swap_move, hmove]
    exact swap_swap _

theorem continuous_slabChart (ε : Bool) : Continuous (slabChart ε) := by
  have h : Continuous fun q : ℂ × ℝ => toHandle (sheet ε (slabPoint q).1, (slabPoint q).2) :=
    continuous_toHandle.comp (((continuous_sheet ε).comp continuous_slabPoint.fst).prodMk
      continuous_slabPoint.snd)
  refine (Continuous.subtype_mk h.fst _).prodMk
    (continuousOn_angleOf.comp_continuous h.snd fun q => norm_ne_zero_iff.1 ?_)
  rw [(slabPoint_mem_backSet ε q).2]
  norm_num

theorem slabChart_injective (ε : Bool) : Function.Injective (slabChart ε) :=
  fun _ _ h => slabPoint_injective (toTorus_inj h)

theorem isCompact_backSet (ε : Bool) : IsCompact (backSet ε) := by
  have hc : Continuous fun P : (ℝ × ℝ × ℝ) × ℝ => (sheet ε P.1, P.2) :=
    ((continuous_sheet ε).comp continuous_fst).prodMk continuous_snd
  have hK : IsCompact {z | z ∈ thickBlock ∧ ‖(toHandle z).2‖ = 1} :=
    ((isGauge_blockGauge.isCompact_le 1).prod isCompact_Icc).inter_right
      (isClosed_eq continuous_toHandle.snd.norm continuous_const)
  convert hK.image hc using 1
  ext P
  refine ⟨fun hP => ⟨_, hP, Prod.ext (sheet_sheet ε _) rfl⟩, ?_⟩
  rintro ⟨z, hz, rfl⟩
  simpa [backSet, sheet_sheet] using hz

theorem isOpenEmbedding_slabChart (ε : Bool) : IsOpenEmbedding (slabChart ε) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_slabChart ε)
    (slabChart_injective ε) fun U hU => ?_
  have hf : IsOpenEmbedding fun q : ℂ × ℝ => (chartDisc q.1, radial q.2) :=
    ((Homeomorph.smulOfNeZero (4 : ℝ) (by norm_num)).isOpenEmbedding.comp
      isOpenEmbedding_radial).prodMap isOpenEmbedding_radial
  let T := slab ∩ slabCoord ⁻¹' ((fun q : ℂ × ℝ => (chartDisc q.1, radial q.2)) '' U)
  have hT : IsOpen T := by
    refine IsOpen.inter ?_ ((hf.isOpenMap U hU).preimage continuous_slabCoord)
    have hz : Continuous fun P : (ℝ × ℝ × ℝ) × ℝ => P.1.2.2 := by fun_prop
    have hx : Continuous fun P : (ℝ × ℝ × ℝ) × ℝ => |P.1.1| := by fun_prop
    exact (isOpen_lt continuous_const hz).inter (isOpen_lt hx
      (continuous_const.mul (((by unfold chartWidth; fun_prop : Continuous chartWidth)).comp hz)))
  have hC : IsClosed ((fun P : (ℝ × ℝ × ℝ) × ℝ => toHandle (sheet ε P.1, P.2)) ''
      (backSet ε ∩ Tᶜ)) :=
    (((isCompact_backSet ε).inter_right hT.isClosed_compl).image (continuous_toHandle.comp
      (((continuous_sheet ε).comp continuous_fst).prodMk continuous_snd))).isClosed
  have hL : Continuous fun p : SolidTorus ℂ => ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd))
  refine (congrArg IsOpen (?_ : _ =
    ((fun p : SolidTorus ℂ => ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ))) ⁻¹'
      ((fun P : (ℝ × ℝ × ℝ) × ℝ => toHandle (sheet ε P.1, P.2)) '' (backSet ε ∩ Tᶜ)))ᶜ)).mpr
      (hC.preimage hL).isOpen_compl
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩ ⟨P, ⟨hP, hPT⟩, he⟩
    have he' : toHandle (sheet ε P.1, P.2) =
        toHandle (sheet ε (slabPoint q).1, (slabPoint q).2) :=
      he.trans (toTorus_eq (slabPoint_mem_backSet ε q))
    have h2 := bijOn_toHandle.injOn hP.1 (slabPoint_mem_backSet ε q).1 he'
    simp only [Prod.mk.injEq] at h2
    obtain rfl : P = slabPoint q :=
      Prod.ext (Function.LeftInverse.injective (sheet_sheet ε) h2.1) h2.2
    exact hPT ⟨(slabPoint_bounds q).1, q, hq, (slabCoord_slabPoint q).symm⟩
  · intro hp
    have hb : ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ)) ∈ closedBall (0 : ℂ × ℂ) 1 := by
      rw [mem_closedBall_zero_iff, Prod.norm_mk, Circle.norm_coe]
      exact max_le (BingWhitehead.norm_fst_le p) le_rfl
    obtain ⟨z, hz, hze⟩ := bijOn_toHandle.surjOn hb
    set P : (ℝ × ℝ × ℝ) × ℝ := (sheet ε z.1, z.2) with hPdef
    have hPz : (sheet ε P.1, P.2) = z := Prod.ext (sheet_sheet ε z.1) rfl
    have hP : P ∈ backSet ε := by
      refine ⟨hPz.symm ▸ hz, ?_⟩
      rw [hPz, hze]
      exact Circle.norm_coe _
    have hPT : P ∈ T := by_contra fun h => hp ⟨P, ⟨hP, h⟩, by
      show toHandle (sheet ε P.1, P.2) = _
      rw [hPz, hze]⟩
    obtain ⟨hslab, q', hq', hqe⟩ := hPT
    obtain ⟨q, hq⟩ := exists_slabPoint_eq hP hslab
    have hqq : q' = q := hf.injective (hqe.trans (hq ▸ slabCoord_slabPoint q))
    refine ⟨q, hqq ▸ hq', ?_⟩
    have h3 := (toTorus_eq (slabPoint_mem_backSet ε q)).trans
      (show toHandle (sheet ε (slabPoint q).1, (slabPoint q).2) = _ by rw [hq, hPz, hze])
    simp only [Prod.mk.injEq] at h3
    exact Prod.ext (Subtype.ext h3.1) (AddCircle.injective_toCircle one_ne_zero (Subtype.ext h3.2))

theorem slabPoint_of_le {w : ℂ} {v : ℝ} (hw : ‖w‖ ≤ 3 / 2) (hw' : 1 / 4 ≤ ‖w‖) (hv : |v| ≤ 3 / 2) :
    slabPoint (w, v) =
      ((3 / 4 * v * chartWidth (-1 - (‖w‖ - 1 / 4) / 3), (‖w‖⁻¹ • square w).1,
        -1 - (‖w‖ - 1 / 4) / 3), (‖w‖⁻¹ • square w).2) := by
  have hz : chartHeight ‖w‖ = -1 - (‖w‖ - 1 / 4) / 3 := by
    rw [chartHeight, max_eq_left (by linarith), max_eq_right (by linarith)]
    ring
  simp only [slabPoint, chartDisc_of_le hw, max_eq_right (by linarith : (1 / 8 : ℝ) ≤ ‖w‖), hz,
    radial_of_le (show ‖v‖ ≤ 3 / 2 from hv), smul_eq_mul]
  rw [max_eq_right (by linarith : -1 - (‖w‖ - 1 / 4) / 3 ≤ -1)]
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ rfl)) rfl <;> ring

/-- A point of the shrunk section in the coordinates of the chart. -/
theorem sectionGauge_le_half_iff {s : ℂ} :
    sectionGauge s ≤ 1 / 2 ↔ |s.im| ≤ 1 / 8 ∧ |s.re| ≤ 5 / 8 - s.im := by
  simp only [sectionGauge, max_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem sectionGauge_lt_half_iff {s : ℂ} :
    sectionGauge s < 1 / 2 ↔ |s.im| < 1 / 8 ∧ |s.re| < 5 / 8 - s.im := by
  simp only [sectionGauge, max_lt_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

theorem chartWidth_of_abs_le {s : ℝ} (h : |s| ≤ 1 / 8) : chartWidth (s - 5 / 4) = 5 / 8 - s := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [chartWidth, show s - 5 / 4 + 5 / 4 = s by ring, min_eq_right h2, max_eq_right h1]

/-- A point of a component shrunk to half its section lies in the shell. -/
theorem exists_shell_eq (ε : Bool) {c b : ℂ} (hc : ‖c‖ ≤ 1 / 2) (hb : ‖b‖ = 1) :
    ∃ q ∈ shell (3 / 8) (4 / 3),
      ((sheet ε (slabPoint q).1, (slabPoint q).2) = childPoint ε (c, b)) ∧
      (‖c‖ < 1 / 2 → q ∈ openShell (3 / 8) (4 / 3)) := by
  set s := sectionPoint c with hs
  have hg : sectionGauge s = ‖c‖ := sectionGauge_sectionPoint c
  obtain ⟨h1, h2⟩ := sectionGauge_le_half_iff.1 (hg.trans_le hc)
  obtain ⟨h3, h4⟩ := abs_le.1 h1
  set ρ := 1 - 3 * s.im with hρ
  set e := square (turn ε b) with he
  have hen : ‖e‖ = 1 := by rw [he, norm_square, norm_turn, hb]
  set w := round (ρ • e) with hw
  have hwn : ‖w‖ = ρ := by
    rw [hw, norm_round, norm_smul, hen, mul_one, Real.norm_of_nonneg (by linarith)]
  have hk : 0 < 5 / 8 - s.im := by linarith
  set v := 4 / 3 * (s.re / (5 / 8 - s.im)) with hv
  have hvabs : |v| = 4 / 3 * (|s.re| / (5 / 8 - s.im)) := by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3), abs_div, abs_of_pos hk]
  have hv1 : |v| ≤ 4 / 3 := by
    rw [hvabs]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one hk).2 h2)
  refine ⟨(w, v), ⟨by rw [hwn, hρ]; exact abs_le.2 ⟨by linarith, by linarith⟩, hv1⟩, ?_,
    fun hlt => ?_⟩
  · rw [slabPoint_of_le (by rw [hwn]; linarith) (by rw [hwn]; linarith) (hv1.trans (by norm_num))]
    have hz : -1 - (‖w‖ - 1 / 4) / 3 = s.im - 5 / 4 := by rw [hwn, hρ]; ring
    have hee : ‖w‖⁻¹ • square w = e := by
      rw [hw, square_round, ← hw, hwn, inv_smul_smul₀ (by linarith : ρ ≠ 0)]
    rw [hz, hee, chartWidth_of_abs_le h1]
    simp only [childPoint, holePoint, ← hs, ← he]
    refine Prod.ext (congrArg (sheet ε) (Prod.ext ?_ rfl)) rfl
    rw [hv, show 3 / 4 * (4 / 3 * (s.re / (5 / 8 - s.im))) * (5 / 8 - s.im) =
      s.re / (5 / 8 - s.im) * (5 / 8 - s.im) by ring, div_mul_cancel₀ _ hk.ne']
  · obtain ⟨h5, h6⟩ := sectionGauge_lt_half_iff.1 (hg.trans_lt hlt)
    obtain ⟨h7, h8⟩ := abs_lt.1 h5
    refine ⟨by rw [hwn, hρ]; exact abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
    rw [hvabs]
    calc 4 / 3 * (|s.re| / (5 / 8 - s.im)) < 4 / 3 * 1 := by
          gcongr; exact (div_lt_one hk).2 h6
      _ = 4 / 3 := mul_one _

/-- A point of the shell lies in the component shrunk to half its section. -/
theorem exists_component_eq (ε : Bool) {q : ℂ × ℝ} (hq : q ∈ shell (3 / 8) (4 / 3)) :
    ∃ c b : ℂ, ‖c‖ ≤ 1 / 2 ∧ ‖b‖ = 1 ∧
      childPoint ε (c, b) = (sheet ε (slabPoint q).1, (slabPoint q).2) ∧
      (q ∈ openShell (3 / 8) (4 / 3) → ‖c‖ < 1 / 2) := by
  obtain ⟨w, v⟩ := q
  obtain ⟨hw, hv⟩ := hq
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  simp only at hw1 hw2 hv
  set s := (1 - ‖w‖) / 3 with hs
  have hs1 : |s| ≤ 1 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  set x := 3 / 4 * v * (5 / 8 - s) with hx
  have hsk : 0 < 5 / 8 - s := by linarith [(abs_le.1 hs1).2]
  have hxabs : |x| = 3 / 4 * |v| * (5 / 8 - s) := by
    rw [hx, abs_mul, abs_mul, abs_of_pos hsk, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 4)]
  obtain ⟨c, hc⟩ := exists_sectionPoint_eq (⟨x, s⟩ : ℂ)
  have hcn : ‖c‖ = sectionGauge ⟨x, s⟩ := by rw [← hc, sectionGauge_sectionPoint]
  have hwpos : ‖w‖ ≠ 0 := by linarith
  set b := turn ε (round (‖w‖⁻¹ • square w)) with hb
  have hbn : ‖b‖ = 1 := by
    rw [hb, norm_turn, norm_round, norm_smul, norm_square, norm_inv, norm_norm,
      inv_mul_cancel₀ hwpos]
  refine ⟨c, b, ?_, hbn, ?_, fun hopen => ?_⟩
  · rw [hcn, sectionGauge_le_half_iff]
    refine ⟨hs1, hxabs.trans_le ?_⟩
    show _ ≤ 5 / 8 - s
    exact mul_le_of_le_one_left hsk.le (by linarith)
  · rw [slabPoint_of_le (by linarith) (by linarith) (hv.trans (by norm_num))]
    have hz : -1 - (‖w‖ - 1 / 4) / 3 = s - 5 / 4 := by rw [hs]; ring
    rw [hz, chartWidth_of_abs_le hs1]
    simp only [childPoint, holePoint, hc, hb, turn_turn, square_round]
    rfl
  · obtain ⟨ho1, ho2⟩ := hopen
    obtain ⟨ho3, ho4⟩ := abs_lt.1 ho1
    simp only at ho2 ho3 ho4
    rw [hcn, sectionGauge_lt_half_iff]
    refine ⟨abs_lt.2 ⟨by show -(1 / 8) < s; linarith, by show s < 1 / 8; linarith⟩,
      hxabs.trans_lt ?_⟩
    show _ < 5 / 8 - s
    exact mul_lt_of_lt_one_left hsk (by linarith)

variable {n : ℕ}

/-- The solid torus onto its part over the half disc. -/
def halfTorus : C(SolidTorus ℂ, SolidTorus ℂ) where
  toFun p := (⟨(1 / 2 : ℝ) • (p.1 : ℂ), mem_closedBall_zero_iff.2 (by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [BingWhitehead.norm_fst_le p])⟩, p.2)
  continuous_toFun := by fun_prop

theorem norm_halfTorus (p : SolidTorus ℂ) : ‖((halfTorus p).1 : ℂ)‖ = ‖(p.1 : ℂ)‖ / 2 := by
  show ‖(1 / 2 : ℝ) • (p.1 : ℂ)‖ = _
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

theorem halfTorus_injective : Function.Injective halfTorus := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0)
    (congrArg Subtype.val h1))) h2

/-- The chart about a component. -/
def stageChart (n : ℕ) (i : Fin n × Bool) (q : ℂ × ℝ) : SolidTorus ℂ :=
  parallel n i.1 (slabChart i.2 q)

theorem stageChart_mem_interior (i : Fin n × Bool) (q : ℂ × ℝ) :
    stageChart n i q ∈ torusInterior ℂ :=
  parallel_mem_interior i.1 (slabChart_mem_interior i.2 q)

theorem isOpenEmbedding_stageChart (i : Fin n × Bool) : IsOpenEmbedding (stageChart n i) := by
  have h := isOpenEmbedding_slabChart i.2
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((parallel n i.1).continuous.comp h.continuous) ((parallel_injective i.1).comp h.injective)
    fun U hU => ?_
  rw [show stageChart n i = parallel n i.1 ∘ slabChart i.2 from rfl, image_comp]
  refine isOpen_image_parallel i.1 (h.isOpenMap U hU) ?_
  rintro _ ⟨q, -, rfl⟩
  exact slabChart_mem_interior _ _

theorem stageChart_eq_pattern (i : Fin n × Bool) {q : ℂ × ℝ} {p : SolidTorus ℂ}
    (h : childPoint i.2 ((p.1 : ℂ), (AddCircle.toCircle p.2 : ℂ)) =
      (sheet i.2 (slabPoint q).1, (slabPoint q).2)) :
    stageChart n i q = pattern n i p := by
  refine congrArg (parallel n i.1) (Prod.ext (Subtype.ext ?_) ?_)
  · show (toHandle _).1 = (toHandle _).1
    rw [h]
  · show angleOf (toHandle _).2 = angleOf (toHandle _).2
    rw [h]

theorem image_pattern_halfTorus (i : Fin n × Bool) :
    range ((pattern n i).comp halfTorus) = stageChart n i '' shell (3 / 8) (4 / 3) ∧
      (pattern n i).comp halfTorus '' torusInterior ℂ =
        stageChart n i '' openShell (3 / 8) (4 / 3) := by
  have forward : ∀ p, ∃ q ∈ shell (3 / 8) (4 / 3),
      stageChart n i q = pattern n i (halfTorus p) ∧
        (p ∈ torusInterior ℂ → q ∈ openShell (3 / 8) (4 / 3)) := by
    intro p
    obtain ⟨q, hq, he, hop⟩ := exists_shell_eq i.2 (c := (halfTorus p).1)
      (b := AddCircle.toCircle p.2)
      (by rw [norm_halfTorus]; linarith [BingWhitehead.norm_fst_le p]) (Circle.norm_coe _)
    refine ⟨q, hq, stageChart_eq_pattern i he.symm, fun hp => hop ?_⟩
    rw [norm_halfTorus]
    linarith [show ‖(p.1 : ℂ)‖ < 1 from hp]
  have backward : ∀ q ∈ shell (3 / 8) (4 / 3), ∃ p,
      pattern n i (halfTorus p) = stageChart n i q ∧
        (q ∈ openShell (3 / 8) (4 / 3) → p ∈ torusInterior ℂ) := by
    intro q hq
    obtain ⟨c, b, hc, hb, he, hop⟩ := exists_component_eq i.2 hq
    have h2 : ‖(2 : ℝ) • c‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]; linarith
    let p : SolidTorus ℂ := (⟨(2 : ℝ) • c, mem_closedBall_zero_iff.2 h2⟩, angleOf b)
    have hcp : ((halfTorus p).1 : ℂ) = c := by
      show (1 / 2 : ℝ) • ((2 : ℝ) • c) = c
      rw [smul_smul]; norm_num
    have hbp : (AddCircle.toCircle (halfTorus p).2 : ℂ) = b := by
      show (AddCircle.toCircle (angleOf b) : ℂ) = b
      rw [toCircle_angleOf (norm_ne_zero_iff.1 (by rw [hb]; norm_num)), hb, inv_one, one_smul]
    refine ⟨p, (stageChart_eq_pattern i ?_).symm, fun hq' => ?_⟩
    · rw [hcp, hbp]; exact he
    · show ‖(2 : ℝ) • c‖ < 1
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [hop hq']
  constructor
  · ext y
    constructor
    · rintro ⟨p, rfl⟩
      obtain ⟨q, hq, he, -⟩ := forward p
      exact ⟨q, hq, he⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, -⟩ := backward q hq
      exact ⟨p, hp⟩
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨q, -, he, hop⟩ := forward p
      exact ⟨q, hop hp, he⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨p, hp, hop⟩ := backward q (openShell_subset_shell _ _ hq)
      exact ⟨p, hop hq, hp⟩

/-- The back pattern of a stage, with the two sides of a pair on opposite sides. -/
def chartedPattern (n : ℕ) : ChartedPattern where
  Index := Fin n × Bool
  finite := inferInstance
  map i := (pattern n i).comp halfTorus
  chart := stageChart n
  thick _ := 3 / 8
  width _ := 4 / 3
  side i := i.2
  thick_pos _ := by norm_num
  thick_lt_one _ := by norm_num
  width_pos _ := by norm_num
  map_injective i := (pattern_injective i).comp halfTorus_injective
  isOpenEmbedding := isOpenEmbedding_stageChart
  chart_mem_interior := stageChart_mem_interior
  range_map i := (image_pattern_halfTorus i).1
  image_map i := (image_pattern_halfTorus i).2
  disjoint_map := fun i j h => (disjoint_pattern h).mono
    (range_comp_subset_range halfTorus (pattern n i))
    (range_comp_subset_range halfTorus (pattern n j))
  disjoint_disc := fun i j h hs => by
    have hne : i.1 ≠ j.1 := fun he => h (Prod.ext he hs)
    refine (disjoint_parallel hne).mono ?_ ?_ <;> rintro _ ⟨q, -, rfl⟩
    exacts [⟨slabChart i.2 q, rfl⟩, ⟨slabChart j.2 q, rfl⟩]

end

end StageHandle

end DiscEmbedding
