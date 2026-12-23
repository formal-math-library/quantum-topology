/-
The saddle block is a cylinder.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.SaddleBlock
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Sign.Basic

/-!
# The saddle block is a cylinder

We map the saddle block homeomorphically onto the product of the closed unit disc and `[-1, 1]`,
the unit ball of `ℂ × ℝ`, so that the bottom goes to the bottom, the top to the top and the
boundary curve of the surface at the level `t` to the circle at the height `t`, by a map of the
curve independent of `t`. The bottom is unrolled to a star-shaped planar region, the top is its
image under the symmetry, corrected by a cone on a map of the circle, and the three maps of the
boundary are extended radially.
-/

open Set Metric

namespace DiscEmbedding

namespace SaddleBlock

noncomputable section

/-- The coordinate along the bottom, unrolled. -/
def unroll (q : ℝ × ℝ × ℝ) : ℝ :=
  q.2.1 / (|q.2.1| + max (q.2.2 + 1) 0) * max 1 (-2 * q.2.2 - 1)

/-- The planar chart of the bottom. -/
def chart (q : ℝ × ℝ × ℝ) : ℂ := ⟨q.1, unroll q⟩

/-- The gauge of the image of the chart. -/
def chartGauge (c : ℂ) : ℝ := max (|c.im| / 2) (min |c.re| (2 * |c.re| - |c.im|))

theorem isGauge_chartGauge : IsGauge chartGauge := by
  refine ⟨by unfold chartGauge; fun_prop, fun r hr c => ?_, fun c hc => ?_⟩
  · simp only [chartGauge, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul,
      abs_of_nonneg hr, mul_max_of_nonneg _ _ hr, mul_min_of_nonneg _ _ hr, mul_sub]
    ring_nf
  · by_contra h
    simp only [chartGauge, lt_max_iff, lt_min_iff, not_or, not_and_or, not_lt] at h
    obtain ⟨h1, h2⟩ := h
    have hi : |c.im| = 0 := le_antisymm (by linarith) (abs_nonneg _)
    have hr : |c.re| ≤ 0 := h2.elim id fun h => by linarith
    exact hc (Complex.ext (abs_nonpos_iff.1 hr) (abs_eq_zero.1 hi))

/-- The bottom, unrolled and rescaled to the unit disc. -/
def bottomDisc (q : ℝ × ℝ × ℝ) : ℂ := cone chartGauge (fun c => ‖c‖⁻¹ • c) (chart q)

/-- The map of the boundary curve to the circle. -/
def edgeMap (p : ℝ × ℝ × ℝ) : ℂ := bottomDisc (move (-1) p)

theorem mem_faceA_iff {q : ℝ × ℝ × ℝ} : q ∈ faceA ↔
    |q.2.1| = 1 ∧ q.2.2 ∈ Icc (-3 / 2 : ℝ) (-1) ∧ |q.1| ≤ -q.2.2 := by
  simp only [faceA, mem_ofPred_eq, depth, tail, max_le_iff, ← max_add_add_left, add_zero, mem_Icc]
  exact ⟨fun ⟨h, ⟨a, b⟩, c⟩ => ⟨h, ⟨by linarith, a⟩, by linarith⟩,
    fun ⟨h, ⟨a, b⟩, c⟩ => ⟨h, ⟨b, by linarith⟩, by linarith⟩⟩

/-- The band of the bottom in coordinates: the image of the upper strip at the bottom level. -/
theorem mem_band_iff {q : ℝ × ℝ × ℝ} : q ∈ move (-1) '' (swap ⁻¹' outerA) ↔
    |q.1| ≤ 1 ∧ q.2.2 ∈ Icc (-1 : ℝ) (5 / 2) ∧ |q.2.1| ≤ q.2.2 + 2 ∧
      (|q.2.1| = q.2.2 + 2 ∨ q.2.2 = 5 / 2) := by
  have h1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  constructor
  · rintro ⟨p, hp, rfl⟩
    have e : swap (move (-1) p) = move 1 (swap p) := by rw [swap_move]; norm_num
    have ey : (move (-1) p).2.1 = (move 1 (swap p)).1 := congrArg (fun r => r.1) e
    have ex : (move (-1) p).1 = (move 1 (swap p)).2.1 := congrArg (fun r => r.2.1) e
    have ez : (move (-1) p).2.2 = -(move 1 (swap p)).2.2 := by
      rw [← e]; simp [swap]
    have hd := depth_move_of_stripA h1 hp.1
    unfold depth at hd
    have ha := (le_max_left _ _).trans hd.le
    have hb := (le_max_right _ _).trans hd.le
    rw [ex, ey, ez, move_snd_fst_of_stripA 1 hp.1]
    refine ⟨hp.1.1, ⟨by linarith [tail_nonneg (move 1 (swap p)).1], by linarith⟩,
      by linarith [sub_one_le_tail (move 1 (swap p)).1], ?_⟩
    rcases outerA_cases hp with h | h
    · have hx : 1 ≤ |(move 1 (swap p)).1| := by
        by_contra hlt
        have h3 := (abs_bend_le_one_iff (slope_pos h1)).1 (le_of_not_ge hlt)
        have h4 : (move 1 (swap p)).1 = (swap p).1 := bend_of_abs_le _ h3
        rw [h4] at hlt
        exact hlt h
      rcases max_choice ((move 1 (swap p)).2.2 + tail (move 1 (swap p)).1)
        (-2 * (move 1 (swap p)).2.2 - 4) with e | e <;> rw [e] at hd
      · rw [tail_of_le hx] at hd
        left; linarith
      · right; linarith
    · right
      rw [move_z_of_stripA 1 hp.1, h, slope]
      norm_num
  · rintro ⟨hx, ⟨hz1, hz2⟩, hyz, hor⟩
    have hd : depth (swap q) = 1 := by
      simp only [depth, tail, swap, ← max_add_add_left, add_zero]
      refine le_antisymm (max_le (max_le (by linarith) (by linarith)) (by linarith)) ?_
      rcases hor with h | h
      · exact le_max_of_le_left (le_max_of_le_right (by linarith))
      · exact le_max_of_le_right (by linarith)
    obtain ⟨r, hr, he⟩ := exists_stripA_move (q := swap q) hx (by rw [hd]; norm_num)
    rw [hd] at he
    refine ⟨swap r, ⟨?_, ?_⟩, ?_⟩
    · rwa [swap_swap]
    · rw [swap_swap]
      by_contra hlt
      have hz := z_mem_of_stripA hr
      have hrx : |r.1| < 1 := by linarith [not_le.1 hlt, hz.2]
      have hr0 : r.2.2 = 0 := by
        rcases stripA_cases hr with h | h
        · rwa [tail_eq_zero hrx.le, add_zero] at h
        · linarith [abs_nonneg r.1]
      have e1 : q.2.1 = r.1 := (congrArg Prod.fst he).symm.trans (bend_of_abs_le _ hrx.le)
      have e2 : -q.2.2 = 1 + slope 1 * r.2.2 :=
        (congrArg (fun s => s.2.2) he).symm.trans (move_z_of_stripA 1 hr)
      rw [hr0, mul_zero, add_zero] at e2
      rcases hor with h | h
      · rw [e1] at h; linarith
      · linarith
    · rw [← swap_move, he, swap_swap]

theorem one_le_den_of_mem_bottom {q : ℝ × ℝ × ℝ} (hq : q ∈ bottom) :
    1 ≤ |q.2.1| + max (q.2.2 + 1) 0 := by
  rcases hq with h | h
  · obtain ⟨-, ⟨hz1, hz2⟩, -, h | h⟩ := mem_band_iff.1 h <;>
      linarith [le_max_left (q.2.2 + 1) 0, le_max_right (q.2.2 + 1) 0, abs_nonneg q.2.1]
  · linarith [(mem_faceA_iff.1 h).1, le_max_right (q.2.2 + 1) 0]

theorem continuousOn_chart : ContinuousOn chart bottom := by
  have hu : ContinuousOn unroll bottom := by
    unfold unroll
    refine ContinuousOn.mul (ContinuousOn.div ?_ ?_ fun q hq => ?_) ?_
    · fun_prop
    · fun_prop
    · exact ne_of_gt (zero_lt_one.trans_le (one_le_den_of_mem_bottom hq))
    · fun_prop
  have h : chart = fun q => (q.1 : ℂ) + (unroll q : ℂ) * Complex.I := by
    funext q; simp [chart, Complex.ext_iff]
  rw [h]
  exact ContinuousOn.add (by fun_prop) ((Complex.continuous_ofReal.comp_continuousOn hu).mul
    continuousOn_const)

theorem unroll_band {q : ℝ × ℝ × ℝ} (hz : -1 ≤ q.2.2) :
    unroll q = q.2.1 / (|q.2.1| + (q.2.2 + 1)) := by
  rw [unroll, max_eq_left (by linarith : (0 : ℝ) ≤ q.2.2 + 1),
    max_eq_left (by linarith : -2 * q.2.2 - 1 ≤ 1), mul_one]

theorem unroll_face {q : ℝ × ℝ × ℝ} (hy : |q.2.1| = 1) (hz : q.2.2 ≤ -1) :
    unroll q = q.2.1 * (-2 * q.2.2 - 1) := by
  rw [unroll, max_eq_right (by linarith : q.2.2 + 1 ≤ 0),
    max_eq_right (by linarith : 1 ≤ -2 * q.2.2 - 1), hy, add_zero, div_one]

theorem abs_unroll_face {q : ℝ × ℝ × ℝ} (hy : |q.2.1| = 1) (hz : q.2.2 ≤ -1) :
    |unroll q| = -2 * q.2.2 - 1 := by
  rw [unroll_face hy hz, abs_mul, hy, one_mul, abs_of_nonneg (by linarith)]

theorem abs_unroll_band {q : ℝ × ℝ × ℝ} (hz : -1 ≤ q.2.2) :
    |unroll q| = |q.2.1| / (|q.2.1| + (q.2.2 + 1)) := by
  rw [unroll_band hz, abs_div, abs_of_nonneg (a := |q.2.1| + (q.2.2 + 1))
    (by linarith [abs_nonneg q.2.1])]

theorem abs_unroll_band_le_one {q : ℝ × ℝ × ℝ} (hz : -1 ≤ q.2.2) : |unroll q| ≤ 1 := by
  rw [abs_unroll_band hz]
  exact div_le_one_of_le₀ (by linarith) (by linarith [abs_nonneg q.2.1])

theorem mem_faceA_of_abs_unroll {q : ℝ × ℝ × ℝ} (hq : q ∈ bottom) (hu : 1 ≤ |unroll q|) :
    q ∈ faceA := by
  rcases hq with h | h
  · obtain ⟨hx, ⟨hz1, hz2⟩, hyz, hor⟩ := mem_band_iff.1 h
    have hd : 0 < |q.2.1| + (q.2.2 + 1) := by
      rcases hor with h | h <;> linarith [abs_nonneg q.2.1]
    rw [abs_unroll_band hz1, le_div_iff₀ hd, one_mul] at hu
    have hy : |q.2.1| = 1 := by rcases hor with h | h <;> linarith
    exact mem_faceA_iff.2 ⟨hy, ⟨by linarith, by linarith⟩, by linarith⟩
  · exact h

theorem mem_band_of_abs_unroll {q : ℝ × ℝ × ℝ} (hq : q ∈ bottom) (hu : |unroll q| < 1) :
    q ∈ move (-1) '' (swap ⁻¹' outerA) := by
  rcases hq with h | h
  · exact h
  · obtain ⟨hy, ⟨-, hz⟩, -⟩ := mem_faceA_iff.1 h
    rw [abs_unroll_face hy hz] at hu
    linarith

theorem injOn_chart : InjOn chart bottom := by
  intro q hq q' hq' he
  have hx : q.1 = q'.1 := congrArg Complex.re he
  have hu : unroll q = unroll q' := congrArg Complex.im he
  rcases lt_or_ge |unroll q| 1 with h | h
  · obtain ⟨-, ⟨hz1, hz2⟩, hyz, hor⟩ := mem_band_iff.1 (mem_band_of_abs_unroll hq h)
    obtain ⟨-, ⟨hz1', hz2'⟩, hyz', hor'⟩ := mem_band_iff.1 (mem_band_of_abs_unroll hq' (hu ▸ h))
    have hd : 0 < |q.2.1| + (q.2.2 + 1) := by
      rcases hor with h | h <;> linarith [abs_nonneg q.2.1]
    have hd' : 0 < |q'.2.1| + (q'.2.2 + 1) := by
      rcases hor' with h | h <;> linarith [abs_nonneg q'.2.1]
    rw [unroll_band hz1, unroll_band hz1', div_eq_div_iff hd.ne' hd'.ne'] at hu
    have habs := congrArg (fun r : ℝ => |r|) hu
    simp only [abs_mul, abs_of_pos hd, abs_of_pos hd'] at habs
    have hz : q.2.2 = q'.2.2 := by
      rcases hor with h1 | h1 <;> rcases hor' with h2 | h2
      · rw [h1, h2] at habs; nlinarith
      · rw [h1, h2] at habs
        rw [h2] at hyz' ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 hz1) (sub_nonneg.2 hyz'), abs_nonneg q'.2.1]
      · rw [h1, h2] at habs
        rw [h1] at hyz ⊢
        nlinarith [mul_nonneg (sub_nonneg.2 hz1') (sub_nonneg.2 hyz), abs_nonneg q.2.1]
      · linarith
    rw [← hz] at habs hd' hu
    have hay : |q.2.1| = |q'.2.1| := by
      rcases hor with h1 | h1 <;> rcases hor' with h2 | h2
      · rw [h1, h2, hz]
      all_goals nlinarith
    rw [← hay] at hu
    exact Prod.ext hx (Prod.ext (mul_right_cancel₀ hd.ne' hu) hz)
  · obtain ⟨hy, ⟨-, hz1⟩, -⟩ := mem_faceA_iff.1 (mem_faceA_of_abs_unroll hq h)
    obtain ⟨hy', ⟨-, hz1'⟩, -⟩ := mem_faceA_iff.1 (mem_faceA_of_abs_unroll hq' (hu ▸ h))
    have hz : q.2.2 = q'.2.2 := by
      have := congrArg (fun r : ℝ => |r|) hu
      simp only [abs_unroll_face hy hz1, abs_unroll_face hy' hz1'] at this
      linarith
    rw [unroll_face hy hz1, unroll_face hy' hz1', ← hz] at hu
    exact Prod.ext hx (Prod.ext (mul_right_cancel₀ (by linarith) hu) hz)

theorem chartGauge_chart_le {q : ℝ × ℝ × ℝ} (hq : q ∈ bottom) : chartGauge (chart q) ≤ 1 := by
  simp only [chartGauge, chart]
  rcases hq with h | h
  · obtain ⟨hx, ⟨hz1, -⟩, -⟩ := mem_band_iff.1 h
    exact max_le (by linarith [abs_unroll_band_le_one hz1]) (min_le_of_left_le hx)
  · obtain ⟨hy, ⟨hz1, hz2⟩, hx⟩ := mem_faceA_iff.1 h
    rw [abs_unroll_face hy hz2]
    exact max_le (by linarith) (min_le_of_right_le (by linarith))

theorem surjOn_chart : SurjOn chart bottom {c | chartGauge c ≤ 1} := by
  intro c hc
  obtain ⟨hi, hr⟩ := max_le_iff.1 (show max _ _ ≤ (1 : ℝ) from hc)
  rcases lt_or_ge 1 |c.im| with h | h
  · have hne : c.im ≠ 0 := fun h0 => by simp [h0] at h; linarith
    have hy : abs (c.im / |c.im|) = 1 := by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hne)]
    have hz : -(|c.im| + 1) / 2 ≤ -1 := by linarith
    refine ⟨(c.re, c.im / |c.im|, -(|c.im| + 1) / 2),
      Or.inr (mem_faceA_iff.2 ⟨hy, ⟨by linarith, hz⟩, ?_⟩), Complex.ext rfl ?_⟩
    · rcases min_le_iff.1 hr with h' | h' <;> linarith
    · show unroll _ = c.im
      rw [unroll_face hy hz]
      field_simp
      ring
  · have hre : |c.re| ≤ 1 := by rcases min_le_iff.1 hr with h' | h' <;> linarith
    rcases le_or_gt (9 / 16 : ℝ) |c.im| with hb | hb
    · have hpos : 0 < 2 * |c.im| - 1 := by linarith
      set w := 1 / (2 * |c.im| - 1) with hw
      have hw1 : 1 ≤ w := by rw [hw, le_div_iff₀ hpos]; linarith
      have hwa : |c.im| * w ≤ 9 / 2 := by
        rw [hw, mul_one_div, div_le_iff₀ hpos]; linarith
      have key : |c.im| * w = (w + 1) / 2 := by
        have : w * (2 * |c.im| - 1) = 1 := by rw [hw, one_div, inv_mul_cancel₀ hpos.ne']
        linarith
      have habs : |c.im * w| = |c.im| * w := by rw [abs_mul, abs_of_pos (by linarith : 0 < w)]
      refine ⟨(c.re, c.im * w, |c.im| * w - 2), Or.inl (mem_band_iff.2
        ⟨hre, ⟨by linarith, by linarith⟩, by linarith, Or.inl (by linarith)⟩),
        Complex.ext rfl ?_⟩
      show unroll _ = c.im
      rw [unroll_band (by show -1 ≤ |c.im| * w - 2; linarith)]
      simp only [habs]
      rw [show |c.im| * w + (|c.im| * w - 2 + 1) = w by linarith, mul_div_cancel_right₀]
      linarith
    · have hlt : 0 < 1 - |c.im| := by linarith
      set w := 7 / 2 / (1 - |c.im|) with hw
      have hw0 : 0 < w := by positivity
      have key : w = |c.im| * w + 7 / 2 := by rw [hw]; field_simp; ring
      have hwa : |c.im| * w ≤ 9 / 2 := by
        rw [hw, ← mul_div_assoc, div_le_iff₀ hlt]; linarith
      have habs : |c.im * w| = |c.im| * w := by rw [abs_mul, abs_of_pos hw0]
      refine ⟨(c.re, c.im * w, 5 / 2), Or.inl (mem_band_iff.2
        ⟨hre, ⟨by norm_num, le_rfl⟩, by linarith, Or.inr rfl⟩), Complex.ext rfl ?_⟩
      show unroll _ = c.im
      rw [unroll_band (by norm_num)]
      simp only [habs]
      rw [show |c.im| * w + (5 / 2 + 1) = w by linarith, mul_div_cancel_right₀ _ hw0.ne']

theorem chartGauge_eq_one_iff {q : ℝ × ℝ × ℝ} (hq : q ∈ bottom) :
    chartGauge (chart q) = 1 ↔ ∃ p ∈ edge, move (-1) p = q := by
  have hI : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  rcases hq with h | h
  · obtain ⟨hx, ⟨hz1, -⟩, -⟩ := mem_band_iff.1 h
    obtain ⟨p, hp, rfl⟩ := h
    have hu := abs_unroll_band_le_one hz1
    have hxp : (move (-1) p).1 = p.1 := bend_of_abs_le _ hp.1.1
    have hg : chartGauge (chart (move (-1) p)) = 1 ↔ |p.1| = 1 := by
      simp only [chartGauge, chart, hxp]
      rw [hxp] at hx
      constructor
      · intro h
        rcases max_choice (|unroll (move (-1) p)| / 2)
          (min |p.1| (2 * |p.1| - |unroll (move (-1) p)|)) with e | e <;> rw [e] at h
        · linarith
        · linarith [min_le_left |p.1| (2 * |p.1| - |unroll (move (-1) p)|)]
      · intro h
        rw [h, max_eq_right] <;> rw [min_eq_left (by linarith)]
        linarith
    rw [hg]
    constructor
    · exact fun h => ⟨p, Or.inr ⟨hp, h⟩, rfl⟩
    · rintro ⟨p', hp', he⟩
      obtain rfl := move_injective hI he
      rcases hp' with h' | h'
      · refine le_antisymm (hxp ▸ hx) ?_
        rcases outerA_cases h'.1 with h'' | h''
        · exact h''
        · have h3 := (z_mem_of_stripA hp.1).2
          simp only [swap] at h3
          linarith
      · exact h'.2
  · obtain ⟨hy, ⟨hz1, hz2⟩, hx⟩ := mem_faceA_iff.1 h
    have hg : chartGauge (chart q) = 1 ↔ q.2.2 = -3 / 2 ∨ |q.1| = -q.2.2 := by
      simp only [chartGauge, chart]
      rw [abs_unroll_face hy hz2]
      constructor
      · intro h
        rcases max_choice ((-2 * q.2.2 - 1) / 2) (min |q.1| (2 * |q.1| - (-2 * q.2.2 - 1)))
          with e | e <;> rw [e] at h
        · left; linarith
        · right; linarith [min_le_right |q.1| (2 * |q.1| - (-2 * q.2.2 - 1))]
      · intro h
        refine le_antisymm (max_le (by linarith) (min_le_of_right_le (by linarith))) ?_
        rcases h with h | h
        · exact le_max_of_le_left (by linarith)
        · exact le_max_of_le_right (le_min (by linarith) (by linarith))
    rw [hg]
    have hyp : ∀ {r : ℝ × ℝ × ℝ}, r ∈ stripA → move (-1) r = q → |r.2.1| = 1 := fun hr he => by
      rw [← move_snd_fst_of_stripA (-1) hr, he, hy]
    constructor
    · intro hor
      have hd : depth q = -1 := by
        refine le_antisymm h.2 ?_
        rcases hor with e | e
        · exact le_max_of_le_right (by linarith)
        · exact le_max_of_le_left (by linarith [sub_one_le_tail q.1])
      obtain ⟨r, hr, he⟩ := exists_stripA_move hy.le (by rw [hd]; exact hI)
      rw [hd] at he
      refine ⟨r, Or.inl ⟨⟨hr, ?_⟩, hyp hr he⟩, he⟩
      by_contra hlt
      have hz := z_mem_of_stripA hr
      have hrx : |r.1| < 1 := by linarith [not_le.1 hlt, hz.2]
      have hr0 : r.2.2 = 0 := by
        rcases stripA_cases hr with e | e
        · rwa [tail_eq_zero hrx.le, add_zero] at e
        · linarith [abs_nonneg r.1]
      have e1 : q.1 = r.1 := (congrArg Prod.fst he).symm.trans (bend_of_abs_le _ hrx.le)
      have e2 : q.2.2 = -1 + slope (-1) * r.2.2 :=
        (congrArg (fun s => s.2.2) he).symm.trans (move_z_of_stripA (-1) hr)
      rw [hr0, mul_zero, add_zero] at e2
      rw [e1] at hor
      rcases hor with e | e <;> linarith
    · rintro ⟨p, hp, rfl⟩
      have hpA := ((move_mem_holeA_iff hI (edge_subset_surface hp)).1 ⟨hy.le, h.2⟩).2
      have hd := depth_move_of_stripA hI hpA
      rcases hp with h' | h'
      · rcases outerA_cases h'.1 with h'' | h''
        · have hx1 : 1 ≤ |(move (-1) p).1| := by
            by_contra hlt
            have h3 := (abs_bend_le_one_iff (slope_pos hI)).1 (le_of_not_ge hlt)
            have h4 : (move (-1) p).1 = p.1 := bend_of_abs_le _ h3
            rw [h4] at hlt
            exact hlt h''
          unfold depth at hd
          rw [tail_of_le hx1] at hd
          rcases max_choice ((move (-1) p).2.2 + (|(move (-1) p).1| - 1))
            (-2 * (move (-1) p).2.2 - 4) with e | e <;> rw [e] at hd
          · right; linarith
          · left; linarith
        · left
          rw [move_z_of_stripA (-1) hpA, h'', slope]
          norm_num
      · have hz0 : p.2.2 = 0 := by
          have h1 := (z_mem_of_stripA hpA).2
          have h2 := (z_mem_of_stripA h'.1.1).2
          simp only [swap] at h2
          linarith
        have hx1 : |p.1| = 1 := h'.2
        right
        rw [show (move (-1) p).1 = p.1 from bend_of_abs_le _ hx1.le,
          move_z_of_stripA (-1) hpA, hz0, hx1]
        norm_num

theorem edge_bottom {p : ℝ × ℝ × ℝ} (hp : p ∈ edge) : move (-1) p ∈ bottom := by
  rcases hp with h | h
  · exact Or.inr ⟨(move_snd_fst_of_stripA _ h.1.1).symm ▸ h.2,
      (depth_move_of_stripA (by norm_num) h.1.1).le⟩
  · exact Or.inl (mem_image_of_mem _ h.1)

theorem isCompact_edge : IsCompact edge := by
  have h : IsClosed edgeA :=
    ((isClosed_stripA.inter (isClosed_le (continuous_snd.snd.add continuous_const)
      continuous_fst.abs)).inter (isClosed_eq continuous_snd.fst.abs continuous_const))
  exact isCompact_surface.of_isClosed_subset (h.union (h.preimage continuous_swap))
    edge_subset_surface

theorem isCompact_bottom : IsCompact bottom := by
  have hout : IsClosed outerA := isClosed_stripA.inter
    (isClosed_le (continuous_snd.snd.add continuous_const) continuous_fst.abs)
  have h1 : IsCompact (swap ⁻¹' outerA) := isCompact_surface.of_isClosed_subset
    (hout.preimage continuous_swap) fun p hp => Or.inr hp.1
  have h2 : IsCompact faceA := isCompact_holeA.of_isClosed_subset
    ((isClosed_eq continuous_snd.fst.abs continuous_const).inter
      (isClosed_le continuous_depth continuous_const)) fun q hq => ⟨hq.1.le, hq.2⟩
  exact (h1.image (continuous_move.comp (Continuous.prodMk_right (-1)))).union h2

theorem bijOn_bottomDisc : BijOn bottomDisc bottom (closedBall 0 1) :=
  (bijOn_cone isGauge_chartGauge (bijOn_normalize isGauge_chartGauge)).comp
    ⟨fun _ hq => chartGauge_chart_le hq, injOn_chart, surjOn_chart⟩

theorem continuousOn_normalize :
    ContinuousOn (fun c : ℂ => ‖c‖⁻¹ • c) {c | chartGauge c = 1} := by
  refine (continuous_norm.continuousOn.inv₀ fun c hc => ?_).smul continuousOn_id
  exact norm_ne_zero_iff.2 fun h => by simp [h, isGauge_chartGauge.zero] at hc

theorem continuousOn_bottomDisc : ContinuousOn bottomDisc bottom :=
  (continuous_cone isGauge_chartGauge (bijOn_normalize isGauge_chartGauge).mapsTo
    continuousOn_normalize).comp_continuousOn continuousOn_chart

theorem norm_bottomDisc_eq_one_iff {q : ℝ × ℝ × ℝ} (hq : q ∈ bottom) :
    ‖bottomDisc q‖ = 1 ↔ ∃ p ∈ edge, move (-1) p = q := by
  rw [bottomDisc, norm_cone isGauge_chartGauge (bijOn_normalize isGauge_chartGauge).mapsTo,
    chartGauge_eq_one_iff hq]

theorem bijOn_edgeMap : BijOn edgeMap edge (sphere 0 1) := by
  refine ⟨fun p hp => mem_sphere_zero_iff_norm.2 ?_, fun p hp p' hp' he => ?_, fun c hc => ?_⟩
  · exact (norm_bottomDisc_eq_one_iff (edge_bottom hp)).2 ⟨p, hp, rfl⟩
  · exact move_injective (by norm_num)
      (bijOn_bottomDisc.injOn (edge_bottom hp) (edge_bottom hp') he)
  · obtain ⟨q, hq, rfl⟩ := bijOn_bottomDisc.surjOn (sphere_subset_closedBall hc)
    obtain ⟨p, hp, rfl⟩ := (norm_bottomDisc_eq_one_iff hq).1 (mem_sphere_zero_iff_norm.1 hc)
    exact ⟨p, hp, rfl⟩

theorem continuousOn_edgeMap : ContinuousOn edgeMap edge :=
  continuousOn_bottomDisc.comp
    (continuous_move.comp (Continuous.prodMk_right (-1))).continuousOn fun _ hp => edge_bottom hp

/-- The saddle block is homeomorphic to the unit ball of `ℂ × ℝ`: bottom to bottom, top to top,
and the boundary curve at the level `t` to the circle at the height `t`, with one map for all
levels. -/
theorem exists_block_map :
    ∃ Φ : ℝ × ℝ × ℝ → ℂ × ℝ, Continuous Φ ∧
      BijOn Φ {q | blockGauge q ≤ 1} (closedBall 0 1) ∧
      (∀ q, ‖Φ q‖ = blockGauge q) ∧
      (∀ q ∈ bottom, (Φ q).2 = -1) ∧ (∀ q ∈ top, (Φ q).2 = 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, ∀ p ∈ edge, Φ (move t p) = (edgeMap p, t) := by
  classical
  have hI : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hI' : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  -- the correcting map of the circle
  obtain ⟨rev, hrevc, hrev, hrevv⟩ := exists_bijOn_of_graph
    (G := (fun p => (edgeMap (swap p), edgeMap p)) '' edge)
    (isCompact_edge.image_of_continuousOn
      ((continuousOn_edgeMap.comp continuous_swap.continuousOn fun _ => swap_mem_edge).prodMk
        continuousOn_edgeMap))
    (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ he
      rw [swap_injective (bijOn_edgeMap.injOn (swap_mem_edge hp) (swap_mem_edge hp') he)])
    (by
      rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ he
      rw [bijOn_edgeMap.injOn hp hp' he])
  have hfst : Prod.fst '' ((fun p => (edgeMap (swap p), edgeMap p)) '' edge) = sphere (0 : ℂ) 1 := by
    rw [image_image]
    refine Subset.antisymm ?_ fun c hc => ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact bijOn_edgeMap.mapsTo (swap_mem_edge hp)
    · obtain ⟨p, hp, rfl⟩ := bijOn_edgeMap.surjOn hc
      exact ⟨swap p, swap_mem_edge hp, by simp [swap_swap]⟩
  have hsnd : Prod.snd '' ((fun p => (edgeMap (swap p), edgeMap p)) '' edge) = sphere (0 : ℂ) 1 := by
    rw [image_image]
    exact bijOn_edgeMap.image_eq
  rw [hfst] at hrevc
  rw [hfst, hsnd] at hrev
  have hsph : {c : ℂ | ‖c‖ = 1} = sphere 0 1 := by ext; simp
  let rr : ℂ → ℂ := cone (fun c => ‖c‖) rev
  have hrrc : Continuous rr :=
    continuous_cone IsGauge.norm (hsph ▸ hrev.mapsTo) (hsph ▸ hrevc)
  have hrrb : BijOn rr (closedBall 0 1) (closedBall 0 1) := by
    have := bijOn_cone (g := fun c : ℂ => ‖c‖) IsGauge.norm (f := rev) (hsph ▸ hrev)
    rwa [show {c : ℂ | ‖c‖ ≤ 1} = closedBall 0 1 by ext; simp] at this
  have hrrn : ∀ c, ‖rr c‖ = ‖c‖ := norm_cone IsGauge.norm (hsph ▸ hrev.mapsTo)
  let topDisc : ℝ × ℝ × ℝ → ℂ := fun q => rr (bottomDisc (swap q))
  have htopedge : ∀ p ∈ edge, topDisc (move 1 p) = edgeMap p := by
    intro p hp
    simp only [topDisc, swap_move]
    have h := hrevv _ (mem_image_of_mem (fun p => (edgeMap (swap p), edgeMap p)) hp)
    simp only at h
    show cone _ rev (edgeMap (swap p)) = _
    rw [cone_of_eq_one _ _ (mem_sphere_zero_iff_norm.1 (bijOn_edgeMap.mapsTo (swap_mem_edge hp))),
      h]
  -- the graph of the boundary map
  let G : Set ((ℝ × ℝ × ℝ) × (ℂ × ℝ)) :=
    (fun q => (q, (bottomDisc q, (-1 : ℝ)))) '' bottom ∪
      (fun q => (q, (topDisc q, (1 : ℝ)))) '' top ∪
      (fun r : ℝ × (ℝ × ℝ × ℝ) => (move r.1 r.2, (edgeMap r.2, r.1))) ''
        (Icc (-1 : ℝ) 1 ×ˢ edge)
  have htopc : IsCompact top := by
    rw [top, ← image_swap]; exact isCompact_bottom.image continuous_swap
  have hG : IsCompact G := by
    refine ((isCompact_bottom.image_of_continuousOn (continuousOn_id.prodMk
      (continuousOn_bottomDisc.prodMk continuousOn_const))).union
      (htopc.image_of_continuousOn (continuousOn_id.prodMk ((hrrc.comp_continuousOn
        (continuousOn_bottomDisc.comp continuous_swap.continuousOn fun _ h => h)).prodMk
        continuousOn_const)))).union ((isCompact_Icc.prod isCompact_edge).image_of_continuousOn ?_)
    exact continuous_move.continuousOn.prodMk
      ((continuousOn_edgeMap.comp continuous_snd.continuousOn fun _ h => h.2).prodMk
        continuous_fst.continuousOn)
  have hbs : ∀ {t p}, t ∈ Icc (-1 : ℝ) 1 → p ∈ edge → move t p ∈ bottom → t = -1 := by
    intro t p ht hp hb
    rcases hb with ⟨p', hp', he⟩ | hb
    · exact (congrArg Prod.fst (injOn_move (mk_mem_prod hI (Or.inr hp'.1))
        (mk_mem_prod ht (edge_subset_surface hp)) he)).symm
    · exact ((move_mem_holeA_iff ht (edge_subset_surface hp)).1 ⟨hb.1.le, hb.2⟩).1
  have hts : ∀ {t p}, t ∈ Icc (-1 : ℝ) 1 → p ∈ edge → move t p ∈ top → t = 1 := by
    intro t p ht hp hb
    have := hbs (neg_mem_Icc ht) (swap_mem_edge hp) (by rw [← swap_move]; exact hb)
    linarith
  have hbt : ∀ q, q ∈ bottom → q ∈ top → False := by
    intro q hq hq'
    have h1 : q.2.2 ∈ Icc (-1 : ℝ) (5 / 2) ∨ q.2.2 ≤ -1 := hq.imp
      (fun h => (mem_band_iff.1 h).2.1) fun h => (mem_faceA_iff.1 h).2.1.2
    rcases hq with h | h
    · obtain ⟨p, hp, rfl⟩ := h
      rw [top_eq] at hq'
      rcases hq' with ⟨p', hp', he⟩ | hq'
      · have := congrArg Prod.fst (injOn_move (mk_mem_prod hI' (Or.inl hp'.1))
          (mk_mem_prod hI (Or.inr hp.1)) he)
        norm_num at this
      · have hm : move 1 (swap p) ∈ faceA := by
          rw [show (1 : ℝ) = -(-1) by norm_num, ← swap_move]; exact hq'.2
        have := ((move_mem_holeA_iff hI' (Or.inl hp.1)).1 ⟨hm.1.le, hm.2⟩).1
        norm_num at this
    · rw [top_eq] at hq'
      rcases hq' with ⟨p', hp', rfl⟩ | hq'
      · have := ((move_mem_holeA_iff hI' (Or.inl hp'.1)).1 ⟨h.1.le, h.2⟩).1
        norm_num at this
      · exact disjoint_left.1 disjoint_holes ⟨h.1.le, h.2⟩ hq'.1
  have htop1 : ∀ q ∈ top, ‖topDisc q‖ = 1 → ∃ p ∈ edge, move 1 p = q := by
    intro q hq h
    obtain ⟨p, hp, he⟩ := (norm_bottomDisc_eq_one_iff hq).1 ((hrrn _).symm.trans h)
    refine ⟨swap p, swap_mem_edge hp, ?_⟩
    rw [show (1 : ℝ) = -(-1) by norm_num, ← swap_move, he, swap_swap]
  have hnorm : ∀ {t p}, t ∈ Icc (-1 : ℝ) 1 → p ∈ edge → ‖edgeMap p‖ = 1 := fun _ hp =>
    mem_sphere_zero_iff_norm.1 (bijOn_edgeMap.mapsTo hp)
  have h1 : InjOn Prod.fst G := by
    rintro _ ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩) _
      ((⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩) | ⟨⟨t', p'⟩, ⟨ht', hp'⟩, rfl⟩) he <;>
      simp only at he <;> (try subst he)
    · rfl
    · exact (hbt _ hq hq').elim
    · obtain rfl := hbs ht' hp' hq
      rfl
    · exact (hbt _ hq' hq).elim
    · rfl
    · obtain rfl := hts ht' hp' hq
      simp only [htopedge _ hp']
    · obtain rfl := hbs ht hp hq'
      rfl
    · obtain rfl := hts ht hp hq'
      simp only [htopedge _ hp]
    · obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ injOn_move (mk_mem_prod ht (edge_subset_surface hp))
        (mk_mem_prod ht' (edge_subset_surface hp')) he
      rfl
  have h2 : InjOn Prod.snd G := by
    rintro _ ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩) _
      ((⟨q', hq', rfl⟩ | ⟨q', hq', rfl⟩) | ⟨⟨t', p'⟩, ⟨ht', hp'⟩, rfl⟩) he <;>
      simp only [Prod.mk.injEq] at he <;> obtain ⟨e1, e2⟩ := he
    · rw [bijOn_bottomDisc.injOn hq hq' e1]
    · norm_num at e2
    · subst e2
      rw [bijOn_bottomDisc.injOn hq (edge_bottom hp') e1]
      rfl
    · norm_num at e2
    · rw [swap_injective (bijOn_bottomDisc.injOn hq hq' (hrrb.injOn
        (bijOn_bottomDisc.mapsTo hq) (bijOn_bottomDisc.mapsTo hq') e1))]
    · subst e2
      obtain ⟨p, hp, rfl⟩ := htop1 q hq (e1 ▸ hnorm ht' hp')
      rw [htopedge p hp] at e1
      obtain rfl := bijOn_edgeMap.injOn hp hp' e1
      simp only [htopedge p hp]
    · subst e2
      rw [← bijOn_bottomDisc.injOn (edge_bottom hp) hq' e1]
      rfl
    · subst e2
      obtain ⟨p', hp'', rfl⟩ := htop1 q' hq' (e1 ▸ hnorm ht hp)
      rw [htopedge p' hp''] at e1
      obtain rfl := bijOn_edgeMap.injOn hp hp'' e1
      simp only [htopedge p hp]
    · obtain rfl : p = p' := bijOn_edgeMap.injOn hp hp' e1
      rw [e2]
  obtain ⟨f, hfc, hfb, hfv⟩ := exists_bijOn_of_graph hG h1 h2
  have hG1 : Prod.fst '' G = {q | blockGauge q = 1} := by
    simp only [G, image_union, image_image, image_id']
    rw [boundary_eq, side]
  have hG2 : Prod.snd '' G = sphere (0 : ℂ × ℝ) 1 := by
    simp only [G, image_union, image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ((⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) | ⟨⟨t, p⟩, ⟨ht, hp⟩, rfl⟩) <;>
        rw [mem_sphere_zero_iff_norm, Prod.norm_mk, Real.norm_eq_abs]
      · have := mem_closedBall_zero_iff.1 (bijOn_bottomDisc.mapsTo hq)
        rw [abs_neg, abs_one, max_eq_right this]
      · have := (hrrn _).trans_le (mem_closedBall_zero_iff.1 (bijOn_bottomDisc.mapsTo hq))
        rw [abs_one, max_eq_right this]
      · rw [hnorm ht hp, max_eq_left (abs_le.2 ht)]
    · rintro ⟨c, s⟩ hcs
      rw [mem_sphere_zero_iff_norm, Prod.norm_mk, Real.norm_eq_abs] at hcs
      have hc : ‖c‖ ≤ 1 := (le_max_left _ _).trans hcs.le
      have hs : |s| ≤ 1 := (le_max_right _ _).trans hcs.le
      rcases hs.lt_or_eq with hlt | heq
      · rcases max_choice ‖c‖ |s| with e | e <;> rw [e] at hcs
        · obtain ⟨p, hp, rfl⟩ := bijOn_edgeMap.surjOn (mem_sphere_zero_iff_norm.2 hcs)
          exact Or.inr ⟨(s, p), ⟨abs_le.1 hs, hp⟩, rfl⟩
        · linarith
      · rcases abs_choice s with e | e <;> rw [e] at heq
        · subst heq
          obtain ⟨c', hc', rfl⟩ := hrrb.surjOn (mem_closedBall_zero_iff.2 hc)
          obtain ⟨q, hq, rfl⟩ := bijOn_bottomDisc.surjOn hc'
          refine Or.inl (Or.inr ⟨swap q, by rwa [top, mem_preimage, swap_swap], ?_⟩)
          simp only [topDisc, swap_swap]
        · obtain rfl : s = -1 := by linarith
          obtain ⟨q, hq, rfl⟩ := bijOn_bottomDisc.surjOn (mem_closedBall_zero_iff.2 hc)
          exact Or.inl (Or.inl ⟨q, hq, rfl⟩)
  rw [hG1] at hfc
  rw [hG1, hG2] at hfb
  refine ⟨cone blockGauge f, continuous_cone isGauge_blockGauge hfb.mapsTo hfc,
    bijOn_cone isGauge_blockGauge hfb, norm_cone isGauge_blockGauge hfb.mapsTo, ?_, ?_, ?_⟩
  · intro q hq
    have h : blockGauge q = 1 := (boundary_eq.symm ▸ Or.inl (Or.inl hq) : q ∈ {q | blockGauge q = 1})
    rw [cone_of_eq_one _ _ h, hfv (q, _) (Or.inl (Or.inl ⟨q, hq, rfl⟩))]
  · intro q hq
    have h : blockGauge q = 1 := (boundary_eq.symm ▸ Or.inl (Or.inr hq) : q ∈ {q | blockGauge q = 1})
    rw [cone_of_eq_one _ _ h, hfv (q, _) (Or.inl (Or.inr ⟨q, hq, rfl⟩))]
  · intro t ht p hp
    have h : blockGauge (move t p) = 1 :=
      (boundary_eq.symm ▸ Or.inr ⟨(t, p), ⟨ht, hp⟩, rfl⟩ : move t p ∈ {q | blockGauge q = 1})
    rw [cone_of_eq_one _ _ h, hfv (move t p, _) (Or.inr ⟨(t, p), ⟨ht, hp⟩, rfl⟩)]

end

end SaddleBlock

end DiscEmbedding
