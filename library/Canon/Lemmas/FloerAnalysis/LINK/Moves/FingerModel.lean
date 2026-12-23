/-
A line of space bent into a curve with three crossings of the horizontal plane.
-/
import Canon.Lemmas.Analysis.IncreasingExtend
import Canon.Lemmas.Analysis.RayMap
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The model of a finger across a surface

In `ℂ × ℝ` the vertical line is bent by a compactly supported isotopy into the curve
`t ↦ (-t χ t, t - β t (2 t - t ³))`, which crosses the plane at `-1`, `0` and `1` and has one
short arc below the plane, one above and two long ones.  A continuous injective map of space,
the identity outside a ball, keeps the lower half space, carries the lower half of the line onto
the long lower arc and misses the short one.

## Main definitions and results

* `FloerAnalysis.Link.Finger.curve`: the bent line, `FloerAnalysis.Link.Finger.exists_family`.
* `FloerAnalysis.Link.Finger.carry`: the map of the lower half space.
* `FloerAnalysis.Link.Finger.curve_ne_cap`: the short arc is under a cap off the curve.
-/

noncomputable section

open Set Filter Function Metric Real Topology
open scoped ContDiff NNReal

namespace FloerAnalysis.Link.Finger

/-- The cut off of the bend. -/
def bend (t : ℝ) : ℝ := smoothTransition ((49 / 25 - t ^ 2) / (24 / 25))

/-- The cut off of the shift, one up to `7` and zero from `8` on. -/
def window : ContDiffBump (0 : ℝ) := ⟨7, 8, by norm_num, by norm_num⟩

/-- The horizontal position along the bent line. -/
def offset (t : ℝ) : ℝ := -t * window t

/-- The height along the bent line. -/
def height (t : ℝ) : ℝ := t - bend t * (2 * t - t ^ 3)

/-- The bent line. -/
def curve (t : ℝ) : ℂ × ℝ := (offset t, height t)

theorem bend_of_abs_le_one {t : ℝ} (h : |t| ≤ 1) : bend t = 1 :=
  smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_abs t, abs_nonneg t])

theorem bend_of_le_abs {t : ℝ} (h : 7 / 5 ≤ |t|) : bend t = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs t]) (by norm_num))

theorem bend_mem (t : ℝ) : bend t ∈ Icc (0 : ℝ) 1 :=
  ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩

theorem bend_neg (t : ℝ) : bend (-t) = bend t := by simp [bend]

theorem height_neg (t : ℝ) : height (-t) = -height t := by
  simp only [height, bend_neg]; ring

theorem offset_neg (t : ℝ) : offset (-t) = -offset t := by
  simp only [offset, window.neg]
  ring

theorem offset_of_abs_le {t : ℝ} (h : |t| ≤ 7) : offset t = -t := by
  simp [offset, window.one_of_mem_closedBall (show t ∈ closedBall (0 : ℝ) window.rIn by
    simpa [window] using h)]

theorem offset_of_le_abs {t : ℝ} (h : 8 ≤ |t|) : offset t = 0 := by
  simp [offset, window.zero_of_le_dist (show window.rOut ≤ dist t 0 by simpa [window] using h)]

theorem height_of_le_abs {t : ℝ} (h : 7 / 5 ≤ |t|) : height t = t := by
  simp [height, bend_of_le_abs h]

theorem height_of_abs_le_one {t : ℝ} (h : |t| ≤ 1) : height t = t ^ 3 - t := by
  simp [height, bend_of_abs_le_one h]; ring

theorem continuous_height : Continuous height := by
  unfold height bend; fun_prop

theorem continuous_offset : Continuous offset :=
  continuous_id.neg.mul window.continuous

theorem strictMonoOn_height : StrictMonoOn height (Ici 1) := by
  intro v hv u hu hvu
  simp only [mem_Ici] at hv hu
  have hb : bend u ≤ bend v :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by nlinarith) (by norm_num))
  have hp : ∀ x, 1 ≤ x → bend x ≠ 0 → 0 ≤ 2 * x - x ^ 3 := fun x hx hne => by
    have : |x| < 7 / 5 := not_le.1 fun h => hne (bend_of_le_abs h)
    rw [abs_of_pos (by linarith)] at this
    nlinarith [show x ^ 2 < 2 by nlinarith]
  rcases eq_or_ne (bend u) 0 with h0 | h0
  · have h1 : 0 ≤ bend v * (2 * v - v ^ 3) := by
      rcases eq_or_ne (bend v) 0 with h | h
      · simp [h]
      · exact mul_nonneg (bend_mem v).1 (hp v hv h)
    simp only [height, h0, zero_mul, sub_zero]
    linarith
  · have hpu := hp u hu h0
    have hdec : 2 * u - u ^ 3 ≤ 2 * v - v ^ 3 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hvu.le) (show 0 ≤ u ^ 2 + u * v + v ^ 2 - 2 by nlinarith)]
    have := mul_le_mul hb hdec hpu (bend_mem v).1
    simp only [height]
    linarith

theorem height_one : height 1 = 0 := by rw [height_of_abs_le_one (by simp)]; norm_num

theorem height_pos_of_one_lt {t : ℝ} (h : 1 < t) : 0 < height t :=
  height_one ▸ strictMonoOn_height self_mem_Ici h.le h

theorem height_neg_of_mem {t : ℝ} (h : t ∈ Ioo (0 : ℝ) 1) : height t < 0 := by
  rw [height_of_abs_le_one (abs_le.2 ⟨by linarith [h.1], h.2.le⟩)]
  nlinarith [h.1, h.2, mul_pos h.1 (sub_pos.2 h.2)]

theorem neg_half_lt_height {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : -(1 / 2) < height t := by
  rw [height_of_abs_le_one (abs_le.2 ⟨by linarith [h.1], h.2⟩)]
  nlinarith [h.1, h.2, sq_nonneg (t - 3 / 5), mul_nonneg h.1 (sub_nonneg.2 h.2)]

theorem height_eq_zero_iff {t : ℝ} : height t = 0 ↔ t = -1 ∨ t = 0 ∨ t = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · rcases le_or_gt |t| 1 with h1 | h1
    · rw [height_of_abs_le_one h1] at h
      rcases mul_eq_zero.1 (show t * ((t - 1) * (t + 1)) = 0 by linarith) with h | h
      · exact .inr (.inl h)
      · rcases mul_eq_zero.1 h with h | h
        · exact .inr (.inr (by linarith))
        · exact .inl (by linarith)
    · rcases lt_abs.1 h1 with h1 | h1
      · linarith [height_pos_of_one_lt h1]
      · linarith [height_pos_of_one_lt h1, height_neg t]
  · rintro (rfl | rfl | rfl)
    · rw [height_neg, height_one, neg_zero]
    · simp [height]
    · exact height_one

theorem height_neg_iff {t : ℝ} : height t < 0 ↔ t < -1 ∨ t ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · by_contra! hne
    simp only [mem_Ioo, not_and, not_lt] at hne
    rcases le_or_gt t 0 with h0 | h0
    · rcases hne.1.eq_or_lt with h1 | h1
      · linarith [(height_eq_zero_iff (t := t)).2 (.inl h1.symm)]
      · rcases h0.eq_or_lt with h2 | h2
        · linarith [(height_eq_zero_iff (t := t)).2 (.inr (.inl h2))]
        · linarith [height_neg t, height_neg_of_mem (t := -t) ⟨by linarith, by linarith⟩]
    · rcases (hne.2 h0).eq_or_lt with h1 | h1
      · linarith [(height_eq_zero_iff (t := t)).2 (.inr (.inr h1.symm))]
      · linarith [height_pos_of_one_lt h1]
  · rintro (h | h)
    · linarith [height_pos_of_one_lt (t := -t) (by linarith), height_neg t]
    · exact height_neg_of_mem h

theorem height_nonpos_iff {t : ℝ} : height t ≤ 0 ↔ t ≤ -1 ∨ t ∈ Icc (0 : ℝ) 1 := by
  rw [le_iff_lt_or_eq, height_neg_iff, height_eq_zero_iff, mem_Icc, mem_Ioo]
  constructor
  · rintro ((h | h) | h | h | h)
    exacts [.inl h.le, .inr ⟨h.1.le, h.2.le⟩, .inl h.le, .inr ⟨h.ge, by linarith⟩,
      .inr ⟨by linarith, h.le⟩]
  · rintro (h | ⟨h0, h1⟩)
    · rcases h.lt_or_eq with h | h
      exacts [.inl (.inl h), .inr (.inl h)]
    · rcases h0.lt_or_eq with h0 | h0
      · rcases h1.lt_or_eq with h1 | h1
        exacts [.inl (.inr ⟨h0, h1⟩), .inr (.inr (.inr h1))]
      · exact .inr (.inr (.inl h0.symm))

/-- The bend is the end of an isotopy with support in a ball. -/
theorem exists_family : ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ,
    Manifold.IsSupportedFamily (ball (0 : ℂ × ℝ) 50) Θ ∧ ∀ t, Θ 1 (0, t) = curve t := by
  let κ : ContDiffBump (0 : ℂ) := ⟨9, 10, by norm_num, by norm_num⟩
  let ρ : ContDiffBump (0 : ℝ) := ⟨5, 6, by norm_num, by norm_num⟩
  let v : ℂ × ℝ → ℂ × ℝ := fun p => ((((window p.2 * -p.2) * κ p.1 : ℝ) : ℂ), 0)
  let g : ℝ → ℝ := fun x => bend x * (2 * x - x ^ 3)
  let u : ℂ × ℝ → ℂ × ℝ := fun p => (0, g p.1.re * (ρ p.2 * κ p.1))
  have hw : ∀ t : ℝ, 8 ≤ |t| → window t = 0 := fun t ht =>
    window.zero_of_le_dist (by simpa [window] using ht)
  have hbig : ∀ p : ℂ × ℝ, p ∉ closedBall (0 : ℂ × ℝ) 20 → v p = 0 ∧ u p = 0 := fun p hp => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le] at hp
    rcases hp with hp | hp
    · have : κ p.1 = 0 := κ.zero_of_le_dist (show (10 : ℝ) ≤ dist p.1 0 by
        rw [dist_zero_right]; linarith)
      simp [v, u, this]
    · rw [Real.norm_eq_abs] at hp
      have h1 : ρ p.2 = 0 := ρ.zero_of_le_dist (show (6 : ℝ) ≤ dist p.2 0 by simp; linarith)
      simp [v, u, h1, hw p.2 (by linarith)]
  have hv : ContDiff ℝ ∞ v :=
    (Complex.ofRealCLM.contDiff.comp (((window.contDiff.comp contDiff_snd).mul contDiff_snd.neg).mul
      (κ.contDiff.comp contDiff_fst))).prodMk contDiff_const
  have hu : ContDiff ℝ ∞ u := by
    refine contDiff_const.prodMk (ContDiff.mul ?_
      ((ρ.contDiff.comp contDiff_snd).mul (κ.contDiff.comp contDiff_fst)))
    have h : ContDiff ℝ ∞ g :=
      ((smoothTransition.contDiff.comp
        ((contDiff_const.sub (contDiff_id.pow 2)).div_const _))).mul
        ((contDiff_const.mul contDiff_id).sub (contDiff_id.pow 3))
    exact h.comp (Complex.reCLM.contDiff.comp contDiff_fst)
  have hvc : HasCompactSupport v :=
    HasCompactSupport.intro (isCompact_closedBall _ _) fun p hp => (hbig p hp).1
  have huc : HasCompactSupport u :=
    HasCompactSupport.intro (isCompact_closedBall _ _) fun p hp => (hbig p hp).2
  -- the time one maps on straight orbits
  have hflow : ∀ {w : ℂ × ℝ → ℂ × ℝ}, ContDiff ℝ ∞ w → HasCompactSupport w →
      (∀ p ∉ closedBall (0 : ℂ × ℝ) 20, w p = 0) →
      ∃ Θ : ℝ → ℂ × ℝ → ℂ × ℝ, Manifold.IsSupportedFamily (ball (0 : ℂ × ℝ) 50) Θ ∧
        ∀ p, (∀ s ∈ Icc (0 : ℝ) 1, w (p + s • w p) = w p) → Θ 1 p = p + w p := by
    intro w hw1 hw2 hw0
    obtain ⟨Θ, hΘ, h0, hd, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hw1 hw2
    refine ⟨Θ, ⟨hΘ, h0, ⟨fun t => Θ (-t), hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd),
      fun t x => ⟨by show Θ (-t) (Θ t x) = x; rw [← hadd, neg_add_cancel, h0],
        by show Θ t (Θ (-t) x) = x; rw [← hadd, add_neg_cancel, h0]⟩⟩,
      closedBall 0 20, isCompact_closedBall _ _, closedBall_subset_ball (by norm_num),
      fun t x hx => hfix t x (hw0 x hx)⟩, fun p hp => ?_⟩
    obtain ⟨C, hC⟩ : ∃ C, LipschitzWith C w :=
      ContDiff.lipschitzWith_of_hasCompactSupport hw2 (hw1.of_le (by simp)) one_ne_zero
    have h1 := ODE_solution_unique (v := fun _ => w) (fun _ => hC)
      (f := fun s => Θ s p) (g := fun s => p + s • w p) (a := 0) (b := 1)
      (continuous_iff_continuousAt.2 fun s => (hd s p).continuousAt).continuousOn
      (fun s _ => (hd s p).hasDerivWithinAt)
      (Continuous.continuousOn (by fun_prop))
      (fun s hs => by
        rw [hp s (Ico_subset_Icc_self hs)]
        simpa using (((hasDerivAt_id s).smul_const (w p)).const_add p).hasDerivWithinAt)
      (by simp [h0]) (right_mem_Icc.2 zero_le_one)
    simpa using h1
  obtain ⟨Θ₁, hΘ₁, hv1⟩ := hflow hv hvc fun p hp => (hbig p hp).1
  obtain ⟨Θ₂, hΘ₂, hu1⟩ := hflow hu huc fun p hp => (hbig p hp).2
  refine ⟨fun t x => Θ₂ t (Θ₁ t x), hΘ₂.comp hΘ₁, fun t => ?_⟩
  have ha : |offset t| ≤ 8 := by
    rcases le_or_gt 8 |t| with h | h
    · simp [offset_of_le_abs h]
    · rw [offset, abs_mul, abs_neg, abs_of_nonneg window.nonneg]
      exact le_trans (mul_le_of_le_one_right (abs_nonneg t) window.le_one) h.le
  have hκ : ∀ x : ℝ, |x| ≤ 9 → κ ((x : ℝ) : ℂ) = 1 := fun x hx =>
    κ.one_of_mem_closedBall (show (x : ℂ) ∈ closedBall (0 : ℂ) 9 by simpa using hx)
  have e1 : v (0, t) = ((offset t : ℂ), 0) := by
    simp [v, offset, κ.one_of_mem_closedBall (show (0 : ℂ) ∈ closedBall (0 : ℂ) 9 by simp),
      mul_comm]
  have h1 : Θ₁ 1 (0, t) = ((offset t : ℂ), t) := by
    rw [hv1 _ fun s hs => ?_, e1]
    · simp
    · have hs' : |s * offset t| ≤ 9 := by
        rw [abs_mul, abs_of_nonneg hs.1]; nlinarith [abs_nonneg (offset t), hs.2]
      rw [e1]
      have e : (0 : ℂ) + s • (offset t : ℂ) = ((s * offset t : ℝ) : ℂ) := by simp [Complex.real_smul]
      simp only [v, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, e, hκ _ hs', mul_one]
      simp [offset, mul_comm]
  show Θ₂ 1 (Θ₁ 1 (0, t)) = _
  rw [h1]
  have hg : ∀ x : ℝ, g (-x) = -g x := fun x => by simp only [g, bend_neg]; ring
  by_cases ht : |t| < 7 / 5
  · have hoff := offset_of_abs_le (t := t) (by linarith)
    have hκt : κ (-(t : ℂ)) = 1 := by
      rw [← Complex.ofReal_neg]
      exact hκ _ (by rw [abs_neg]; linarith)
    have e2 : u ((offset t : ℂ), t) = (0, -g t) := by
      simp [u, hκt, hoff, hg,
        ρ.one_of_mem_closedBall (show t ∈ closedBall (0 : ℝ) 5 by simp; linarith)]
    rw [hu1 _ fun s hs => ?_, e2]
    · simp [curve, height, g]; ring
    · have hb : |g t| ≤ 3 := by
        have h2 : |2 * t - t ^ 3| ≤ 3 := by
          have := abs_lt.1 ht
          have h3 : |2 - t ^ 2| ≤ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
          rw [show 2 * t - t ^ 3 = t * (2 - t ^ 2) by ring, abs_mul]
          nlinarith [abs_nonneg t, abs_nonneg (2 - t ^ 2)]
        rw [abs_mul, abs_of_nonneg (bend_mem t).1]
        nlinarith [abs_nonneg (2 * t - t ^ 3), (bend_mem t).2, (bend_mem t).1]
      have hρ : ρ (t + s * -g t) = 1 := ρ.one_of_mem_closedBall (by
        show t + s * -g t ∈ closedBall (0 : ℝ) 5
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_neg, abs_of_nonneg hs.1]
        nlinarith [abs_nonneg (g t), hs.2])
      rw [e2]
      have hρ' : ρ (t + -(s * g t)) = 1 := by rw [← mul_neg]; exact hρ
      simp [u, hκt, hoff, hg, hρ']
  · have ht' := not_lt.1 ht
    have hz : u ((offset t : ℂ), t) = 0 := by
      rcases le_or_gt |t| 7 with h7 | h7
      · have : g (offset t) = 0 := by
          simp [g, offset_of_abs_le h7, bend_neg, bend_of_le_abs ht']
        simp [u, this]
      · simp [u, ρ.zero_of_le_dist (show (6 : ℝ) ≤ dist t 0 by simp; linarith)]
    rw [hu1 _ fun s _ => by simp [hz], hz]
    simp [curve, height_of_le_abs ht']

/-- The heights of the long lower arc, extended to an increasing bijection of the line. -/
private def lineHeight (t : ℝ) : ℝ := if t ≤ 0 then height (t - 1) else t

private theorem strictMono_lineHeight : StrictMono lineHeight := by
  intro s t hst
  have hlow : ∀ x : ℝ, x ≤ 0 → height (x - 1) = -height (1 - x) ∧ (1 : ℝ) ≤ 1 - x :=
    fun x hx => ⟨by rw [← height_neg, neg_sub], by linarith⟩
  simp only [lineHeight]
  split_ifs with h1 h2 h2
  · rw [(hlow s h1).1, (hlow t h2).1]
    exact neg_lt_neg (strictMonoOn_height (hlow t h2).2 (hlow s h1).2 (by linarith))
  · exact lt_of_le_of_lt (height_nonpos_iff.2 (.inl (by linarith))) (not_le.1 h2)
  · linarith
  · exact hst

private theorem continuous_lineHeight : Continuous lineHeight :=
  Continuous.if_le (continuous_height.comp (continuous_id.sub continuous_const)) continuous_id
    continuous_id continuous_const fun x hx => by
      show height (x - 1) = x
      rw [show x = 0 from hx, zero_sub, height_neg, height_one, neg_zero]

private theorem surjective_lineHeight : Surjective lineHeight := by
  refine continuous_lineHeight.surjective ?_ ?_
  · refine tendsto_id.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp [lineHeight, not_le.2 hx]
  · refine (tendsto_atBot_add_const_right _ (-1) tendsto_id).congr' ?_
    filter_upwards [eventually_le_atBot (-1 : ℝ)] with x hx
    simp only [lineHeight, if_pos (by linarith : x ≤ 0)]
    rw [height_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith)]
    simp [sub_eq_add_neg]

/-- The parameter of the long lower arc at a height. -/
def param (t : ℝ) : ℝ :=
  (strictMono_lineHeight.orderIsoOfSurjective _ surjective_lineHeight).symm t - 1

theorem continuous_param : Continuous param :=
  ((strictMono_lineHeight.orderIsoOfSurjective _
    surjective_lineHeight).symm.continuous).sub continuous_const

theorem param_of_nonpos {t : ℝ} (ht : t ≤ 0) : param t ≤ -1 ∧ height (param t) = t := by
  set x := (strictMono_lineHeight.orderIsoOfSurjective _ surjective_lineHeight).symm t with hx
  have he : lineHeight x = t :=
    (strictMono_lineHeight.orderIsoOfSurjective _ surjective_lineHeight).apply_symm_apply t
  have h0 : x ≤ 0 := by
    by_contra h
    rw [lineHeight, if_neg h] at he
    linarith
  rw [lineHeight, if_pos h0] at he
  exact ⟨by simp only [param, ← hx]; linarith, he⟩

theorem param_height {t : ℝ} (ht : t ≤ -1) : param (height t) = t := by
  have h : lineHeight (t + 1) = height t := by
    rw [lineHeight, if_pos (by linarith), add_sub_cancel_right]
  rw [param, ← h]
  exact sub_eq_of_eq_add ((strictMono_lineHeight.orderIsoOfSurjective _
    surjective_lineHeight).symm_apply_apply (t + 1))

theorem param_of_pos {t : ℝ} (ht : 0 < t) : param t = t - 1 := by
  have h : lineHeight t = t := by rw [lineHeight, if_neg (not_le.2 ht)]
  have := (strictMono_lineHeight.orderIsoOfSurjective _ surjective_lineHeight).symm_apply_apply t
  rw [StrictMono.coe_orderIsoOfSurjective, h] at this
  rw [param, this]

/-- The horizontal push at the height `t`. -/
def push (t : ℝ) (z : ℂ) : ℂ := z + ((offset (param t) * max 0 (min 1 (2 - ‖z‖ / 20)) : ℝ) : ℂ)

/-- The depth to which the surface is dented under a horizontal point. -/
def depth (w : ℂ) : ℝ :=
  max 0 (1 / 2 - 2 * infDist w ((fun x : ℝ => (x : ℂ)) '' Icc (-1) 0))

/-- The pushed surface dented down to the fraction `s` of the full depth. -/
def dent (s : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (push p.2 p.1, p.2 - s * depth (push p.2 p.1) * max 0 (1 - |p.2| / 2))

/-- The map of the lower half space onto the complement of the short arc. -/
def carry (p : ℂ × ℝ) : ℂ × ℝ := dent 1 p

theorem continuous_dent : Continuous fun a : ℝ × (ℂ × ℝ) => dent a.1 a.2 := by
  have h1 : Continuous fun a : ℝ × (ℂ × ℝ) => push a.2.2 a.2.1 :=
    (continuous_fst.comp continuous_snd).add (Complex.continuous_ofReal.comp
      (((continuous_offset.comp (continuous_param.comp (continuous_snd.comp continuous_snd)))).mul
        (by fun_prop)))
  exact h1.prodMk ((continuous_snd.comp continuous_snd).sub ((continuous_fst.mul
    ((continuous_const.max (continuous_const.sub
      (continuous_const.mul (continuous_infDist_pt _)))).comp h1)).mul (by fun_prop)))

theorem dent_of_snd_eq_zero (s : ℝ) (z : ℂ) :
    dent s (z, 0) = (push 0 z, -(s * depth (push 0 z))) := by simp [dent]

theorem abs_offset_le (t : ℝ) : |offset t| ≤ 8 := by
  rcases le_or_gt 8 |t| with h | h
  · simp [offset_of_le_abs h]
  · rw [offset, abs_mul, abs_neg, abs_of_nonneg window.nonneg]
    exact le_trans (mul_le_of_le_one_right (abs_nonneg t) window.le_one) h.le

theorem push_injective (t : ℝ) : Injective (push t) := by
  intro z z' h
  have hd : ‖z - z'‖ ≤ 8 * (‖z - z'‖ / 20) := by
    have h' : z - z' = ((offset (param t) * (max 0 (min 1 (2 - ‖z'‖ / 20)) -
        max 0 (min 1 (2 - ‖z‖ / 20))) : ℝ) : ℂ) := by
      simp only [push] at h
      push_cast at h ⊢
      linear_combination h
    conv_lhs => rw [h', Complex.norm_real, Real.norm_eq_abs, abs_mul]
    gcongr
    · exact abs_offset_le _
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    simp only [sub_self, abs_zero, sub_sub_sub_cancel_left]
    rw [max_eq_right (abs_nonneg _), ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 20)]
    exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le z z') (by norm_num)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))

theorem depth_mem (w : ℂ) : depth w ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨le_max_left _ _, max_le (by norm_num)
    (sub_le_self _ (mul_nonneg zero_le_two infDist_nonneg))⟩

theorem re_lt_of_depth_pos {w : ℂ} (h : 0 < depth w) : w.re < 1 / 4 := by
  have h1 : infDist w ((fun x : ℝ => (x : ℂ)) '' Icc (-1) 0) < 1 / 4 := by
    by_contra! h2
    rw [depth, max_eq_left (by linarith)] at h
    exact lt_irrefl _ h
  obtain ⟨_, ⟨x, hx, rfl⟩, hd⟩ := (infDist_lt_iff
    ((nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)).image _)).1 h1
  rw [dist_eq_norm] at hd
  have := (Complex.abs_re_le_norm (w - (x : ℂ))).trans_lt hd
  rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at this
  linarith [hx.2]

theorem depth_eq_of_mem {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 0) : depth (x : ℂ) = 1 / 2 := by
  rw [depth, infDist_zero_of_mem (mem_image_of_mem (fun x : ℝ => (x : ℂ)) hx)]
  norm_num

theorem carry_injective : Injective carry := by
  rintro ⟨z, t⟩ ⟨z', t'⟩ h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [carry, dent, one_mul] at h1 h2
  rw [← h1] at h2
  have hd := depth_mem (push t z)
  have hl : |max 0 (1 - |t| / 2) - max 0 (1 - |t'| / 2)| ≤ |t - t'| / 2 := by
    rw [max_comm 0, max_comm 0]
    refine (abs_max_sub_max_le_abs _ _ _).trans ?_
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_two]
    exact div_le_div_of_nonneg_right
      ((abs_abs_sub_abs_le_abs_sub t' t).trans_eq (abs_sub_comm _ _)) two_pos.le
  have ht : t = t' := by
    have h3 : |t - t'| ≤ 1 / 2 * (|t - t'| / 2) := by
      conv_lhs => rw [show t - t' = depth (push t z) *
        (max 0 (1 - |t| / 2) - max 0 (1 - |t'| / 2)) by linarith]
      rw [abs_mul, abs_of_nonneg hd.1]
      exact mul_le_mul hd.2 hl (abs_nonneg _) (by norm_num)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))
  subst ht
  rw [push_injective t h1]

theorem dent_snd_le {s : ℝ} (hs : 0 ≤ s) (p : ℂ × ℝ) : (dent s p).2 ≤ p.2 :=
  sub_le_self _ (mul_nonneg (mul_nonneg hs (depth_mem _).1) (le_max_left _ _))

/-- The maps are the identity outside the ball of radius fifty. -/
theorem dent_of_notMem {p : ℂ × ℝ} (h : p ∉ closedBall (0 : ℂ × ℝ) 50) (s : ℝ) :
    dent s p = p := by
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, not_and_or, not_le, not_le,
    Real.norm_eq_abs] at h
  rcases h with h | h
  · have hp : push p.2 p.1 = p.1 := by
      rw [push, max_eq_left ((min_le_right _ _).trans (by linarith))]
      simp
    have hd : depth p.1 = 0 := by
      refine max_eq_left ?_
      have h1 : ‖p.1‖ - 1 ≤ infDist p.1 ((fun x : ℝ => (x : ℂ)) '' Icc (-1) 0) := by
        refine (le_infDist ((nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 0)).image _)).2 ?_
        rintro _ ⟨x, hx, rfl⟩
        have : ‖(x : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        linarith [norm_le_norm_add_norm_sub' p.1 (x : ℂ), dist_eq_norm p.1 (x : ℂ)]
      linarith
    simp [dent, hp, hd]
  · have hs : max 0 (1 - |p.2| / 2) = 0 := max_eq_left (by linarith)
    have ha : offset (param p.2) = 0 := by
      rcases le_or_gt p.2 0 with h0 | h0
      · obtain ⟨h1, h2⟩ := param_of_nonpos h0
        refine offset_of_le_abs ?_
        by_contra! h3
        rw [abs_of_nonpos (by linarith)] at h3
        rcases le_or_gt (7 / 5) (-param p.2) with h4 | h4
        · rw [height_of_le_abs (by rwa [abs_of_nonpos (by linarith)])] at h2
          rw [abs_of_nonpos h0] at h
          linarith
        · have h5 := strictMonoOn_height (show (1 : ℝ) ≤ -param p.2 by linarith)
            (show (1 : ℝ) ≤ 7 / 5 by norm_num) h4
          rw [height_neg, h2, height_of_le_abs (by norm_num [abs_of_pos])] at h5
          rw [abs_of_nonpos h0] at h
          linarith
      · rw [param_of_pos h0]
        refine offset_of_le_abs ?_
        rw [abs_of_pos h0] at h
        exact le_trans (by linarith) (le_abs_self _)
    simp [dent, push, hs, ha]

/-- The maps keep the box of radius sixty one. -/
theorem dent_mapsTo {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    MapsTo (dent s) (ball (0 : ℂ × ℝ) 61) (ball (0 : ℂ × ℝ) 61) := by
  intro p hp
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp ⊢
  by_cases hb : p ∈ closedBall (0 : ℂ × ℝ) 50
  · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hb
    have h1 : ‖(dent s p).1‖ ≤ ‖p.1‖ + 8 := by
      refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_offset_le _)
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    have h2 : |(dent s p).2| ≤ |p.2| + 1 := by
      refine (abs_sub _ _).trans (add_le_add_right ?_ _)
      have hd := depth_mem (push p.2 p.1)
      have hm : max 0 (1 - |p.2| / 2) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg p.2])
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hs.1 hd.1) (le_max_left _ _))]
      exact mul_le_one₀ (mul_le_one₀ hs.2 hd.1 (by linarith [hd.2])) (le_max_left _ _) hm
    rw [Real.norm_eq_abs] at hb ⊢
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · rw [dent_of_notMem hb]
    exact hp

theorem param_zero : param 0 = -1 := by
  have h := param_height (t := -1) le_rfl
  rwa [height_neg, height_one, neg_zero] at h

theorem push_zero_zero : push 0 0 = 1 := by
  simp [push, param_zero, offset_of_abs_le]

/-- Near the long arc the surface is not dented. -/
theorem one_le_offset {t : ℝ} (h : t ≤ -1) (h' : -2 ≤ height t) : 1 ≤ offset t := by
  have h2 : -2 ≤ t := by
    by_contra! h2
    rw [height_of_le_abs (by rw [abs_of_neg (by linarith)]; linarith)] at h'
    linarith
  rw [offset_of_abs_le (by rw [abs_of_neg (by linarith)]; linarith)]
  linarith

/-- The lower half of the line goes onto the long lower arc. -/
theorem carry_axis {t : ℝ} (ht : t ≤ 0) : carry (0, t) = curve (param t) := by
  obtain ⟨h1, h2⟩ := param_of_nonpos ht
  have hp : push t 0 = (offset (param t) : ℂ) := by simp [push]
  refine Prod.ext (by simp [carry, dent, curve, hp]) ?_
  simp only [carry, dent, one_mul, curve, hp, h2]
  rcases le_or_gt (-2) t with h | h
  · have : depth (offset (param t) : ℂ) = 0 := by
      refine le_antisymm (not_lt.1 fun hd => ?_) (depth_mem _).1
      have := re_lt_of_depth_pos hd
      rw [Complex.ofReal_re] at this
      linarith [one_le_offset h1 (h2.symm ▸ h)]
    rw [this, zero_mul, sub_zero]
  · rw [max_eq_left (by rw [abs_of_neg (by linarith)]; linarith), mul_zero, sub_zero]

/-- The map misses the short lower arc. -/
theorem carry_ne_curve {p : ℂ × ℝ} (hp : p.2 ≤ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    carry p ≠ curve t := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [carry, dent, one_mul, curve] at h1 h2
  rw [offset_of_abs_le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)] at h1
  rw [h1, depth_eq_of_mem ⟨by linarith [ht.2], by linarith [ht.1]⟩, abs_of_nonpos hp] at h2
  have := neg_half_lt_height ht
  rcases le_total (1 - -p.2 / 2) 0 with h3 | h3
  · rw [max_eq_left h3] at h2; linarith
  · rw [max_eq_right h3] at h2; linarith

/-- A vertical segment from the pushed surface down to the dented one misses the lower arcs. -/
theorem segment_ne_curve {z : ℂ} (hz : z ≠ 0)
    (hseg : push 0 z ∉ (fun x : ℝ => (x : ℂ)) '' Icc (-1) 0) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : height t ≤ 0) : (push 0 z, -(s * depth (push 0 z))) ≠ curve t := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [curve] at h1 h2
  have hd := depth_mem (push 0 z)
  rcases height_nonpos_iff.1 ht with ht' | ht'
  · rcases hd.1.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, neg_zero] at h2
      rcases height_eq_zero_iff.1 h2.symm with rfl | rfl | rfl
      · refine hz (push_injective 0 ?_)
        rw [push_zero_zero, h1, offset_of_abs_le (by norm_num)]
        norm_num
      all_goals linarith
    · have := re_lt_of_depth_pos h0
      rw [h1, Complex.ofReal_re] at this
      linarith [one_le_offset ht' (by nlinarith [hs.1, hs.2, hd.1, hd.2])]
  · refine hseg ⟨-t, ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, ?_⟩
    rw [h1, offset_of_abs_le (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)]

/-- The straight homotopy to the short arc meets the curve only at its end. -/
theorem shrink_ne_curve {s t u : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Ico (0 : ℝ) 1) :
    (((-t : ℝ) : ℂ), s * height t) ≠ curve u := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [curve, Complex.ofReal_inj] at h1 h2
  have hneg := height_neg_of_mem ht
  rcases le_or_gt |u| 7 with h7 | h7
  · rw [offset_of_abs_le h7] at h1
    obtain rfl : u = t := by linarith
    nlinarith [hs.2]
  · rw [height_of_le_abs (t := u) (by linarith)] at h2
    have h3 := neg_half_lt_height (Ioo_subset_Icc_self ht)
    rcases lt_abs.1 h7 with h | h <;> nlinarith [hs.1, hs.2]

/-- The cap under the lower small circle misses the curve. -/
theorem curve_ne_cap {t : ℝ} {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) :
    curve t ≠ (-(1 / 2 : ℂ) + ζ, -(1 - ‖ζ‖ ^ 2)) := by
  intro h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only [curve] at h1 h2
  have hn : 0 ≤ 1 - ‖ζ‖ ^ 2 := by nlinarith [norm_nonneg ζ]
  rcases height_nonpos_iff.1 (h2.le.trans (neg_nonpos.2 hn)) with ht | ht
  · have hre : ζ.re ≤ 1 := (le_abs_self _).trans ((Complex.abs_re_le_norm ζ).trans hζ)
    have := congrArg Complex.re h1
    simp at this
    linarith [one_le_offset ht (by rw [h2]; nlinarith [sq_nonneg ‖ζ‖])]
  · have hoff := offset_of_abs_le (t := t) (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hζ' : ζ = ((1 / 2 - t : ℝ) : ℂ) := by
      rw [hoff] at h1
      push_cast at h1 ⊢
      linear_combination -h1
    rw [hζ', Complex.norm_real, Real.norm_eq_abs, sq_abs,
      height_of_abs_le_one (abs_le.2 ⟨by linarith [ht.1], ht.2⟩)] at h2
    nlinarith [ht.1, ht.2, mul_nonneg ht.1 (sub_nonneg.2 ht.2), sq_nonneg t]

/-- A change of the horizontal coordinate along the rays: the identity on the disc of radius two,
it carries the disc of radius sixty one into that of radius `R`. -/
theorem exists_squeeze {R : ℝ} (hR : 2 < R) : ∃ h : ℂ → ℂ, Injective h ∧ ContDiff ℝ ∞ h ∧
    (∀ z, ∃ L : ℂ ≃L[ℝ] ℂ, HasFDerivAt h (L : ℂ →L[ℝ] ℂ) z) ∧ (∀ z, ‖z‖ ≤ 2 → h z = z) ∧
    (∀ z, ‖z‖ ≤ 61 → ‖h z‖ < R) ∧ ∀ z, ∃ c : ℝ, 0 < c ∧ h z = c • z := by
  have hid : ∀ t : ℝ, deriv (fun x : ℝ => x) t = 1 := fun t => deriv_id t
  obtain ⟨T, hT, hT', hTid, hT61⟩ := exists_increasing_join (f := fun x : ℝ => x)
    (g := fun x => (2 + R) / 2 + (R - 2) / 4 * (x - 61)) (p := -3) (q := 3) (p' := 60) (q' := 64)
    (a₀ := -2) (a := 2) (b := 61) (b₀ := 63) contDiffOn_id (fun t _ => by simp [hid])
    (contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)))
    (fun t _ => by
      have h : HasDerivAt (fun x : ℝ => (2 + R) / 2 + (R - 2) / 4 * (x - 61)) ((R - 2) / 4 * 1) t :=
        (((hasDerivAt_id t).sub_const 61).const_mul ((R - 2) / 4)).const_add ((2 + R) / 2)
      rw [h.deriv]
      linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by simp; linarith)
  have h61 : T 61 < R := by
    rw [hT61 61 ⟨le_rfl, by norm_num⟩]; linarith
  have hmono := strictMono_of_deriv_pos hT'
  set g : ℂ → ℝ := fun z => (T ‖z‖ - ‖z‖) / ‖z‖ with hg
  have hg0 : ∀ z : ℂ, ‖z‖ ≤ 2 → g z = 0 := fun z hz => by
    simp [hg, hTid _ ⟨by linarith [norm_nonneg z], hz⟩]
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun z => by
    rcases lt_or_ge ‖z‖ 2 with hz | hz
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
      exact hg0 w (le_of_lt hw)
    · have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
      exact ((hT.contDiffAt.comp z (contDiffAt_norm ℝ hz0)).sub (contDiffAt_norm ℝ hz0)).div
        (contDiffAt_norm ℝ hz0) (norm_ne_zero_iff.2 hz0)
  have hray : RayMap.IsRayIncreasing g := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · refine ⟨1, one_pos, ?_⟩
      have : (fun s : ℝ => s * (1 + g (s • (0 : ℂ)))) = id := by
        funext s; simp [hg]
      rw [this]
      exact hasDerivAt_id 1
    have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    refine ⟨deriv T ‖z‖, hT' _, ?_⟩
    have h1 : HasDerivAt (fun s : ℝ => T (s * ‖z‖) / ‖z‖) (deriv T ‖z‖ * ‖z‖ / ‖z‖) 1 := by
      have := ((hT.differentiable (by simp)).differentiableAt (x := ‖z‖)).hasDerivAt
      have h2 : HasDerivAt T (deriv T ‖z‖) (1 * ‖z‖) := by rwa [one_mul]
      exact (h2.comp 1 (hasDerivAt_mul_const ‖z‖)).div_const _
    rw [mul_div_cancel_right₀ _ hn.ne'] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds zero_lt_one] with s hs
    have hs0 : 0 < s := hs
    simp only [hg, norm_smul, Real.norm_eq_abs, abs_of_pos hs0]
    field_simp
    ring
  refine ⟨RayMap.rayMap g, hray.injective hgs.continuous, (contDiff_const.add hgs).smul contDiff_id,
    fun z => hray.exists_hasFDerivAt hgs.continuous (hgs.differentiable (by simp) z),
    fun z hz => RayMap.rayMap_of_eq_zero (hg0 z hz), fun z hz => ?_,
    fun z => ⟨_, hray.one_add_pos hgs.continuous z, rfl⟩⟩
  rcases eq_or_ne z 0 with rfl | hz0
  · simp; linarith
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hT0 : 0 ≤ T ‖z‖ := by
    rw [← hTid 0 ⟨by norm_num, by norm_num⟩]
    exact hmono.monotone hn.le
  rw [RayMap.rayMap, norm_smul, show 1 + g z = T ‖z‖ / ‖z‖ by simp [hg]; field_simp; ring,
    Real.norm_eq_abs, abs_of_nonneg (div_nonneg hT0 hn.le), div_mul_cancel₀ _ hn.ne']
  exact (hmono.monotone hz).trans_lt h61

end FloerAnalysis.Link.Finger

end
