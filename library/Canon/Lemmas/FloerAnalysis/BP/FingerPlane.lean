/-
The three pieces of two overlapping round discs as closed discs.
-/
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic

/-!
# The pieces of two overlapping discs

The discs of radius one about `± 1 / 2` cut out the half moon, the lens and the tip.  The closure
of each is the region between two graphs over an interval of heights and so the image of the
closed unit disc, the circle going to the two round circles in two arcs.

## Main definitions

* `FloerAnalysis.BP.halfMoon`, `FloerAnalysis.BP.fingerTip`, `FloerAnalysis.BP.lensSet`: the
  three pieces.
* `FloerAnalysis.BP.graphMap`: the map of the disc onto a region between graphs.

## Main results

* `FloerAnalysis.BP.exists_halfMoon_disc`, `FloerAnalysis.BP.exists_fingerTip_disc`,
  `FloerAnalysis.BP.exists_lens_disc`: the closed discs.
-/

open Set Metric Filter Topology

noncomputable section

namespace FloerAnalysis.BP

/-- The open disc about `-1 / 2` without the closed one about `1 / 2`. -/
def halfMoon : Set ℂ :=
  ball (-(1 / 2)) 1 \ closedBall (1 / 2) 1

/-- The open disc about `1 / 2` without the closed one about `-1 / 2`. -/
def fingerTip : Set ℂ :=
  ball (1 / 2) 1 \ closedBall (-(1 / 2)) 1

/-- The intersection of the two open discs. -/
def lensSet : Set ℂ :=
  ball (-(1 / 2)) 1 ∩ ball (1 / 2) 1

/-- The map of the closed disc that takes the chord at height `v` affinely onto the segment at
height `k * v` between the graphs of `l` and `r`. -/
def graphMap (k : ℝ) (l r : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  ⟨(r ζ.im + l ζ.im) / 2 + (r ζ.im - l ζ.im) / 2 * (ζ.re / √(1 - ζ.im ^ 2)), k * ζ.im⟩

/-- A point of the closed disc by its coordinates. -/
theorem mem_closedBall_iff_coord {ζ : ℂ} :
    ζ ∈ closedBall (0 : ℂ) 1 ↔ ζ.im ∈ Icc (-1 : ℝ) 1 ∧ |ζ.re| ≤ √(1 - ζ.im ^ 2) := by
  rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
    Complex.normSq_apply]
  constructor
  · intro h
    refine ⟨⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  · rintro ⟨⟨h1, h2⟩, h⟩
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - ζ.im ^ 2 by nlinarith)
    nlinarith [mul_self_le_mul_self (abs_nonneg _) h, abs_mul_abs_self ζ.re]

/-- The quotient in the map is between minus one and one. -/
theorem abs_re_div_le {ζ : ℂ} (hζ : ζ ∈ closedBall (0 : ℂ) 1) :
    |ζ.re / √(1 - ζ.im ^ 2)| ≤ 1 := by
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact div_le_one_of_le₀ (mem_closedBall_iff_coord.1 hζ).2 (Real.sqrt_nonneg _)

variable {k : ℝ} {l r : ℝ → ℝ}

/-- The map of a region between graphs is continuous on the closed disc. -/
theorem continuousOn_graphMap (hl : Continuous l) (hr : Continuous r)
    (he : l (-1) = r (-1) ∧ l 1 = r 1) : ContinuousOn (graphMap k l r) (closedBall 0 1) := by
  intro ζ hζ
  refine (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp_continuousWithinAt
    (f := fun w : ℂ => ((r w.im + l w.im) / 2 + (r w.im - l w.im) / 2 *
      (w.re / √(1 - w.im ^ 2)), k * w.im)) ?_)
  refine ContinuousWithinAt.prodMk ?_
    ((continuous_const.mul Complex.continuous_im).continuousWithinAt)
  refine ((hr.comp Complex.continuous_im).add (hl.comp Complex.continuous_im)
    |>.div_const 2).continuousWithinAt.add ?_
  by_cases hs : √(1 - ζ.im ^ 2) = 0
  · have hh : r ζ.im - l ζ.im = 0 := by
      rw [Real.sqrt_eq_zero'] at hs
      obtain ⟨h1, h2⟩ := (mem_closedBall_iff_coord.1 hζ).1
      have : (ζ.im - 1) * (ζ.im + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · rw [sub_eq_zero.1 h, he.2, sub_self]
      · rw [eq_neg_of_add_eq_zero_left h, he.1, sub_self]
    rw [ContinuousWithinAt, hh, zero_div, zero_mul]
    refine squeeze_zero_norm' ?_ (a := fun w : ℂ => |(r w.im - l w.im) / 2|) ?_
    · filter_upwards [self_mem_nhdsWithin] with w hw
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_re_div_le hw)
    · have hc : Continuous fun w : ℂ => |(r w.im - l w.im) / 2| := by fun_prop
      simpa [hh] using (hc.tendsto ζ).mono_left (nhdsWithin_le_nhds (s := closedBall (0 : ℂ) 1))
  · exact (((hr.comp Complex.continuous_im).sub (hl.comp Complex.continuous_im)).div_const
      2).continuousWithinAt.mul
      ((Complex.continuous_re.continuousWithinAt).div
        (by fun_prop : Continuous fun w : ℂ => √(1 - w.im ^ 2)).continuousWithinAt hs)

/-- The map of a region between graphs is injective on the closed disc, and its image, that of
the open disc and that of the circle are described by the graphs. -/
theorem graphMap_spec (hk : 0 < k) (hlt : ∀ v ∈ Ioo (-1 : ℝ) 1, l v < r v)
    (he : l (-1) = r (-1) ∧ l 1 = r 1) :
    InjOn (graphMap k l r) (closedBall 0 1) ∧
      graphMap k l r '' closedBall 0 1 =
        {z | z.im / k ∈ Icc (-1 : ℝ) 1 ∧ l (z.im / k) ≤ z.re ∧ z.re ≤ r (z.im / k)} ∧
      graphMap k l r '' ball 0 1 =
        {z | z.im / k ∈ Ioo (-1 : ℝ) 1 ∧ l (z.im / k) < z.re ∧ z.re < r (z.im / k)} ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (graphMap k l r ζ).im / k = ζ.im ∧
        (0 ≤ ζ.re → (graphMap k l r ζ).re = r ζ.im) ∧
        (ζ.re ≤ 0 → (graphMap k l r ζ).re = l ζ.im) := by
  have him : ∀ ζ, (graphMap k l r ζ).im / k = ζ.im := fun ζ =>
    mul_div_cancel_left₀ _ hk.ne'
  have hs : ∀ {v : ℝ}, v ∈ Ioo (-1 : ℝ) 1 → 0 < √(1 - v ^ 2) := fun hv =>
    Real.sqrt_pos.2 (by nlinarith [hv.1, hv.2])
  have hends : ∀ {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 → v ∉ Ioo (-1 : ℝ) 1 →
      (v = -1 ∨ v = 1) ∧ l v = r v ∧ √(1 - v ^ 2) = 0 := by
    intro v hv hv'
    rcases lt_or_eq_of_le hv.1 with h | rfl
    · obtain rfl : v = 1 := le_antisymm hv.2 (not_lt.1 fun h' => hv' ⟨h, h'⟩)
      exact ⟨Or.inr rfl, he.2, by simp⟩
    · exact ⟨Or.inl rfl, he.1, by simp⟩
  have hle : ∀ {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 → l v ≤ r v := fun {v} hv => by
    by_cases h : v ∈ Ioo (-1 : ℝ) 1
    exacts [(hlt v h).le, (hends hv h).2.1.le]
  have hball : ∀ {ζ : ℂ}, ζ ∈ ball (0 : ℂ) 1 ↔
      ζ.im ∈ Ioo (-1 : ℝ) 1 ∧ |ζ.re / √(1 - ζ.im ^ 2)| < 1 := by
    intro ζ
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply]
    refine ⟨fun h => ?_, fun ⟨h1, h⟩ => ?_⟩
    · have h1 : ζ.im ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      refine ⟨h1, ?_⟩
      rw [abs_div, abs_of_pos (hs h1), div_lt_one (hs h1), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith)
    · rw [abs_div, abs_of_pos (hs h1), div_lt_one (hs h1)] at h
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - ζ.im ^ 2 by nlinarith [h1.1, h1.2])
      nlinarith [mul_self_lt_mul_self (abs_nonneg _) h, abs_mul_abs_self ζ.re]
  refine ⟨fun ζ hζ η hη h => ?_, ?_, ?_, fun ζ hζ => ⟨him ζ, ?_, ?_⟩⟩
  · have hi : ζ.im = η.im := by rw [← him ζ, ← him η, h]
    refine Complex.ext ?_ hi
    obtain ⟨hζi, hζr⟩ := mem_closedBall_iff_coord.1 hζ
    obtain ⟨hηi, hηr⟩ := mem_closedBall_iff_coord.1 hη
    by_cases hv : ζ.im ∈ Ioo (-1 : ℝ) 1
    · have hre := congrArg Complex.re h
      simp only [graphMap, ← hi, add_right_inj] at hre
      have h2 : (r ζ.im - l ζ.im) / 2 ≠ 0 := by linarith [hlt _ hv]
      exact (div_left_inj' (hs hv).ne').1 (mul_left_cancel₀ h2 hre)
    · have h0 := (hends hζi hv).2.2
      rw [← hi] at hηr
      rw [h0] at hζr hηr
      rw [abs_nonpos_iff.1 hζr, abs_nonpos_iff.1 hηr]
  · ext z
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨hi, -⟩ := mem_closedBall_iff_coord.1 hζ
      obtain ⟨h1, h2⟩ := abs_le.1 (abs_re_div_le hζ)
      simp only [mem_ofPred_eq, him]
      refine ⟨hi, ?_, ?_⟩ <;> simp only [graphMap] <;>
        nlinarith [hle hi]
    · rintro ⟨hi, hl', hr'⟩
      set v := z.im / k
      rcases Classical.em (v ∈ Ioo (-1 : ℝ) 1) with hv | hv
      · have hd : 0 < r v - l v := by linarith [hlt v hv]
        refine ⟨⟨(2 * z.re - (r v + l v)) / (r v - l v) * √(1 - v ^ 2), v⟩,
          mem_closedBall_iff_coord.2 ⟨hi, ?_⟩, Complex.ext ?_ ?_⟩
        · rw [abs_mul, abs_of_pos (hs hv)]
          refine mul_le_of_le_one_left (hs hv).le (abs_le.2 ⟨?_, ?_⟩)
          · rw [le_div_iff₀ hd]; linarith
          · rw [div_le_one hd]; linarith
        · simp only [graphMap]
          rw [mul_div_cancel_right₀ _ (hs hv).ne']
          field_simp
          ring
        · simp only [graphMap, v]
          field_simp
      · obtain ⟨-, h0, hs0⟩ := hends hi hv
        refine ⟨⟨0, v⟩, mem_closedBall_iff_coord.2 ⟨hi, by simp⟩, Complex.ext ?_ ?_⟩
        · simp only [graphMap, zero_div, mul_zero, add_zero]
          linarith
        · simp only [graphMap, v]
          field_simp
  · ext z
    constructor
    · rintro ⟨ζ, hζ, rfl⟩
      obtain ⟨hi, hq⟩ := hball.1 hζ
      obtain ⟨h1, h2⟩ := abs_lt.1 hq
      simp only [mem_ofPred_eq, him]
      refine ⟨hi, ?_, ?_⟩ <;> simp only [graphMap] <;>
        nlinarith [hlt _ hi]
    · rintro ⟨hv, hl', hr'⟩
      set v := z.im / k
      have hd : 0 < r v - l v := by linarith [hlt v hv]
      refine ⟨⟨(2 * z.re - (r v + l v)) / (r v - l v) * √(1 - v ^ 2), v⟩,
        hball.2 ⟨hv, ?_⟩, Complex.ext ?_ ?_⟩
      · rw [mul_div_cancel_right₀ _ (hs hv).ne']
        exact abs_lt.2 ⟨by rw [lt_div_iff₀ hd]; linarith, by rw [div_lt_one hd]; linarith⟩
      · simp only [graphMap]
        rw [mul_div_cancel_right₀ _ (hs hv).ne']
        field_simp
        ring
      · simp only [graphMap, v]
        field_simp
  all_goals
    intro hre
    have hn : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hζ, one_pow]
    have hsq : √(1 - ζ.im ^ 2) = |ζ.re| := by
      rw [show 1 - ζ.im ^ 2 = ζ.re ^ 2 by nlinarith, Real.sqrt_sq_eq_abs]
    rcases eq_or_ne ζ.re 0 with h0 | h0
    · have hv : ζ.im = -1 ∨ ζ.im = 1 := by
        rw [h0] at hn
        rcases mul_eq_zero.1 (show (ζ.im - 1) * (ζ.im + 1) = 0 by nlinarith) with h | h
        exacts [Or.inr (sub_eq_zero.1 h), Or.inl (eq_neg_of_add_eq_zero_left h)]
      simp only [graphMap, h0, zero_div, mul_zero, add_zero]
      rcases hv with h | h <;> rw [h] <;> linarith [he.1, he.2]
  · rw [graphMap, hsq, abs_of_nonneg hre, div_self h0]
    ring
  · rw [graphMap, hsq, abs_of_nonpos hre, div_neg, div_self h0]
    ring

/-- A point of a disc about a real point, by its coordinates. -/
theorem mem_balls_real {c : ℝ} {z : ℂ} :
    (z ∈ ball (c : ℂ) 1 ↔ (z.re - c) ^ 2 + z.im ^ 2 < 1) ∧
      (z ∈ closedBall (c : ℂ) 1 ↔ (z.re - c) ^ 2 + z.im ^ 2 ≤ 1) ∧
      (z ∈ sphere (c : ℂ) 1 ↔ (z.re - c) ^ 2 + z.im ^ 2 = 1) := by
  have h : ‖z - c‖ ^ 2 = (z.re - c) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_ball_iff_norm, ← h, sq_lt_one_iff₀ (norm_nonneg _)]
  · rw [mem_closedBall_iff_norm, ← h, sq_le_one_iff₀ (norm_nonneg _)]
  · rw [mem_sphere_iff_norm, ← h, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- **The half moon as a closed disc**, the part of the circle with real part at most `1 / 2`
going to the circle about `-1 / 2` and the rest to the other. -/
theorem exists_halfMoon_disc :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = halfMoon ∧
      E '' closedBall 0 1 = closedBall (-(1 / 2)) 1 \ ball (1 / 2) 1 ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (E ζ ∈ sphere (-(1 / 2)) 1 ↔ ζ.re ≤ 1 / 2) ∧
        (E ζ ∈ sphere (1 / 2) 1 ↔ 1 / 2 ≤ ζ.re) := by
  set s : ℝ → ℝ := fun v => √(1 - v ^ 2) with hs
  set l : ℝ → ℝ := fun v => -(1 / 2) - s v with hl
  set r : ℝ → ℝ := fun v => min (-(1 / 2) + s v) (1 / 2 - s v) with hr
  have hs1 : ∀ v, s v ≤ 1 := fun v => Real.sqrt_le_one.2 (by nlinarith)
  have hpos : ∀ v ∈ Ioo (-1 : ℝ) 1, 0 < s v := fun v hv =>
    Real.sqrt_pos.2 (by nlinarith [hv.1, hv.2])
  have hlt : ∀ v ∈ Ioo (-1 : ℝ) 1, l v < r v := fun v hv =>
    lt_min (by simp only [hl]; linarith [hpos v hv]) (by simp only [hl]; linarith)
  have he : l (-1) = r (-1) ∧ l 1 = r 1 := by norm_num [hl, hr, hs]
  obtain ⟨hi, hcl, hop, hsp⟩ := graphMap_spec (k := 1) one_pos hlt he
  have e1 : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  refine ⟨_, continuousOn_graphMap (by fun_prop) (by fun_prop) he, hi, ?_, ?_, fun ζ hζ => ?_⟩
  · rw [hop, halfMoon, e1, e2]
    ext z
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_balls_real, div_one, hl, hr, lt_min_iff]
    constructor
    · rintro ⟨hv, h1, h2, h3⟩
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z.im ^ 2 by nlinarith [hv.1, hv.2])
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      have hv : z.im ∈ Ioo (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z.im ^ 2 by nlinarith [hv.1, hv.2])
      have := hpos _ hv
      exact ⟨hv, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [hcl, e1, e2]
    ext z
    simp only [mem_ofPred_eq, Set.mem_sdiff, mem_balls_real, div_one, hl, hr, le_min_iff]
    constructor
    · rintro ⟨hv, h1, h2, h3⟩
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z.im ^ 2 by nlinarith [hv.1, hv.2])
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      have hv : z.im ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z.im ^ 2 by nlinarith [hv.1, hv.2])
      have := Real.sqrt_nonneg (1 - z.im ^ 2)
      exact ⟨hv, by nlinarith, by nlinarith, by nlinarith⟩
  · obtain ⟨him, hp, hn⟩ := hsp ζ hζ
    rw [div_one] at him
    have hz : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hζ, one_pow]
    have hsv : s ζ.im = |ζ.re| := by
      simp only [hs]
      rw [← Real.sqrt_sq_eq_abs]; congr 1; nlinarith
    rw [e1, e2]
    simp only [mem_balls_real, him]
    rcases le_total ζ.re 0 with h | h
    · rw [hn h]
      simp only [hl, hsv, abs_of_nonpos h]
      exact ⟨⟨fun _ => by linarith, fun _ => by nlinarith⟩,
        ⟨fun h' => by nlinarith, fun h' => by linarith⟩⟩
    · rw [hp h]
      simp only [hr, hsv, abs_of_nonneg h]
      rcases le_total ζ.re (1 / 2) with h' | h'
      · rw [min_eq_left (by linarith)]
        exact ⟨⟨fun _ => h', fun _ => by nlinarith⟩,
          ⟨fun e => by nlinarith, fun e => by nlinarith⟩⟩
      · rw [min_eq_right (by linarith)]
        exact ⟨⟨fun e => by nlinarith, fun e => by nlinarith⟩,
          ⟨fun _ => h', fun _ => by nlinarith⟩⟩

/-- **The tip as a closed disc**: the half moon turned by half a turn. -/
theorem exists_fingerTip_disc :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = fingerTip ∧
      E '' closedBall 0 1 = closedBall (1 / 2) 1 \ ball (-(1 / 2)) 1 ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (E ζ ∈ sphere (-(1 / 2)) 1 ↔ 1 / 2 ≤ ζ.re) ∧
        (E ζ ∈ sphere (1 / 2) 1 ↔ ζ.re ≤ 1 / 2) := by
  obtain ⟨E, hc, hi, hop, hcl, hsp⟩ := exists_halfMoon_disc
  have hd : ∀ z c : ℂ, dist (-z) c = dist z (-c) := fun z c => by
    rw [← dist_neg_neg, neg_neg]
  refine ⟨fun ζ => -E ζ, hc.neg, fun a ha b hb h => hi ha hb (neg_inj.1 h), ?_, ?_,
    fun ζ hζ => ?_⟩
  · rw [← image_image, hop, image_neg_eq_neg, fingerTip, halfMoon]
    ext z
    simp only [Set.mem_neg, Set.mem_sdiff, mem_ball, mem_closedBall, hd, neg_neg]
  · rw [← image_image, hcl, image_neg_eq_neg]
    ext z
    simp only [Set.mem_neg, Set.mem_sdiff, mem_ball, mem_closedBall, hd, neg_neg]
  · obtain ⟨h1, h2⟩ := hsp ζ hζ
    simp only [mem_sphere_iff_norm] at h1 h2 ⊢
    rw [show -E ζ - -(1 / 2) = -(E ζ - 1 / 2) by ring, norm_neg,
      show -E ζ - 1 / 2 = -(E ζ - -(1 / 2)) by ring, norm_neg]
    exact ⟨h2, h1⟩

/-- **The lens as a closed disc**, the right half of the circle going to the circle about
`-1 / 2` and the left half to the other. -/
theorem exists_lens_disc :
    ∃ E : ℂ → ℂ, ContinuousOn E (closedBall 0 1) ∧ InjOn E (closedBall 0 1) ∧
      E '' ball 0 1 = lensSet ∧
      E '' closedBall 0 1 = closedBall (-(1 / 2)) 1 ∩ closedBall (1 / 2) 1 ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, (E ζ ∈ sphere (-(1 / 2)) 1 ↔ 0 ≤ ζ.re) ∧
        (E ζ ∈ sphere (1 / 2) 1 ↔ ζ.re ≤ 0) := by
  set q : ℝ → ℝ := fun v => √(1 - 3 / 4 * v ^ 2) with hq
  set l : ℝ → ℝ := fun v => 1 / 2 - q v with hl
  set r : ℝ → ℝ := fun v => -(1 / 2) + q v with hr
  have hgt : ∀ v ∈ Ioo (-1 : ℝ) 1, 1 / 2 < q v := fun v hv =>
    (Real.lt_sqrt (by norm_num)).2 (by nlinarith [hv.1, hv.2])
  have hlt : ∀ v ∈ Ioo (-1 : ℝ) 1, l v < r v := fun v hv => by
    simp only [hl, hr]; linarith [hgt v hv]
  have he : l (-1) = r (-1) ∧ l 1 = r 1 := by
    have h : √(1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hl, hr, hq, h]
  have hk : (0 : ℝ) < √3 / 2 := by positivity
  obtain ⟨hi, hcl, hop, hsp⟩ := graphMap_spec hk hlt he
  have hdiv : ∀ y : ℝ, 3 / 4 * (y / (√3 / 2)) ^ 2 = y ^ 2 := fun y => by
    rw [div_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
  have e1 : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by norm_num
  have e2 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  refine ⟨_, continuousOn_graphMap (by fun_prop) (by fun_prop) he, hi, ?_, ?_, fun ζ hζ => ?_⟩
  · rw [hop, lensSet, e1, e2]
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_balls_real, hl, hr, hq, hdiv]
    constructor
    · rintro ⟨hv, h1, h2⟩
      have := hgt _ hv
      simp only [hq, hdiv] at this
      have := Real.sq_sqrt (show (0 : ℝ) ≤ 1 - z.im ^ 2 by
        nlinarith [hdiv z.im, sq_nonneg (z.im / (√3 / 2)), hv.1, hv.2])
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      have h0 : (0 : ℝ) ≤ 1 - z.im ^ 2 := by nlinarith
      have hs := Real.sq_sqrt h0
      have := Real.sqrt_nonneg (1 - z.im ^ 2)
      have hv : z.im / (√3 / 2) ∈ Ioo (-1 : ℝ) 1 := by
        rw [mem_Ioo, ← abs_lt, ← sq_lt_one_iff_abs_lt_one]
        nlinarith [hdiv z.im, sq_nonneg z.re]
      exact ⟨hv, by nlinarith, by nlinarith⟩
  · rw [hcl, e1, e2]
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_balls_real, hl, hr, hq, hdiv]
    constructor
    · rintro ⟨hv, h1, h2⟩
      have h0 : (0 : ℝ) ≤ 1 - z.im ^ 2 := by
        nlinarith [hdiv z.im, sq_nonneg (z.im / (√3 / 2)), hv.1, hv.2]
      have := Real.sq_sqrt h0
      have := Real.sqrt_nonneg (1 - z.im ^ 2)
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      have h0 : (0 : ℝ) ≤ 1 - z.im ^ 2 := by nlinarith
      have hs := Real.sq_sqrt h0
      have := Real.sqrt_nonneg (1 - z.im ^ 2)
      have hv : z.im / (√3 / 2) ∈ Icc (-1 : ℝ) 1 := by
        rw [mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]
        nlinarith [hdiv z.im, sq_nonneg z.re]
      exact ⟨hv, by nlinarith, by nlinarith⟩
  · obtain ⟨him, hp, hn⟩ := hsp ζ hζ
    have hz : ζ.re * ζ.re + ζ.im * ζ.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.1 hζ, one_pow]
    have hy : (graphMap (√3 / 2) l r ζ).im ^ 2 = 3 / 4 * ζ.im ^ 2 := by
      rw [← hdiv, him]
    have hq0 : (0 : ℝ) ≤ 1 - 3 / 4 * ζ.im ^ 2 := by nlinarith
    have hs := Real.sq_sqrt hq0
    have hge : 1 / 2 ≤ q ζ.im := Real.le_sqrt_of_sq_le (by nlinarith)
    have hqq : q ζ.im ^ 2 = 1 - 3 / 4 * ζ.im ^ 2 := hs
    have key : (q ζ.im - 1) ^ 2 + 3 / 4 * ζ.im ^ 2 = 1 ↔ ζ.re = 0 := by
      constructor
      · intro h'
        have h1 : q ζ.im = 1 / 2 := by linarith
        rw [h1] at hqq
        exact mul_self_eq_zero.1 (by linarith)
      · intro h'
        rw [h'] at hz
        have h1 : q ζ.im = 1 / 2 := by
          simp only [hq]
          rw [show 1 - 3 / 4 * ζ.im ^ 2 = (1 / 2) ^ 2 by linarith, Real.sqrt_sq (by norm_num)]
        rw [h1]; linarith
    rw [e1, e2]
    simp only [mem_balls_real, hy]
    rcases le_total 0 ζ.re with h | h
    · rw [hp h]
      simp only [hr]
      refine ⟨⟨fun _ => h, fun _ => by linarith⟩, ?_⟩
      rw [show -(1 / 2) + q ζ.im - 1 / 2 = q ζ.im - 1 by ring, key]
      exact ⟨fun e => e.le, fun e => le_antisymm e h⟩
    · rw [hn h]
      simp only [hl]
      refine ⟨?_, ⟨fun _ => h, fun _ => by linarith⟩⟩
      rw [show (1 / 2 - q ζ.im - -(1 / 2)) ^ 2 = (q ζ.im - 1) ^ 2 by ring, key]
      exact ⟨fun e => e.ge, fun e => le_antisymm h e⟩

end FloerAnalysis.BP
