import Canon.Lemmas.DiscEmbedding.Grope.PairTube.LoopModel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The band of the way back between two feet

In the sheet with the feet the way back of a tube is a band round the segment between them.  Its
half width grows monotonically with its parameter across, over each point of the segment, and it
keeps its distance from the two feet.

## Main results

* `DiscEmbedding.StageEmbedding.abs_im_sheetBand_le`: the band is thicker further out.
* `DiscEmbedding.StageEmbedding.injOn_sheetBand`: the band is embedded.
-/

open Set Complex
open scoped Real

noncomputable section

namespace DiscEmbedding.StageEmbedding

open PairTube

/-- The place in the sheet of the point at `q.1` along and `q.2` across the way back. -/
def sheetBand (ε l : ℝ) (q : ℝ × ℝ) : ℂ :=
  (loopModel ε l ((q.1 : ℂ) + (q.2 : ℂ) * I, 0)).1

/-- How far the way back is from the feet. -/
def bandReach (ε s : ℝ) : ℝ := (1 - blend s) * rightRadius ε s + blend s * leftRadius ε s

/-- The parameters of the band. -/
def bandBox : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (-(1 / 64)) (1 / 64)

theorem re_sheetBand (ε l : ℝ) (q : ℝ × ℝ) : (sheetBand ε l q).re =
    (1 - 2 * blend q.1) * l + (blend q.1 * leftRadius ε q.1 -
      (1 - blend q.1) * rightRadius ε q.1) * Real.cos (2 * π * q.2) := by
  simp only [sheetBand, loopModel, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  ring

theorem im_sheetBand (ε l : ℝ) (q : ℝ × ℝ) :
    (sheetBand ε l q).im = -(bandReach ε q.1) * Real.sin (2 * π * q.2) := by
  simp only [sheetBand, loopModel, bandReach, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]

theorem continuous_sheetBand (ε l : ℝ) : Continuous (sheetBand ε l) :=
  ((contDiff_loopModel ε l).continuous.comp (by fun_prop)).fst

theorem blend_mem (s : ℝ) : blend s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

variable {ε l s t : ℝ} {q q' : ℝ × ℝ}

theorem cos_mem_of_abs_le (ht : |t| ≤ 1 / 64) :
    Real.cos (2 * π * t) ∈ Icc (7 / 8 : ℝ) 1 ∧ |Real.sin (2 * π * t)| ≤ 1 / 10 := by
  have hx : |2 * π * t| ≤ 1 / 10 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    nlinarith [Real.pi_lt_d2, Real.pi_pos, abs_nonneg t]
  refine ⟨⟨?_, Real.cos_le_one _⟩, (Real.abs_sin_le_abs (x := 2 * π * t)).trans hx⟩
  nlinarith [Real.one_sub_sq_div_two_le_cos (x := 2 * π * t), sq_abs (2 * π * t),
    abs_nonneg (2 * π * t)]

theorem abs_sub_blend_le (hε : 0 < ε) (s : ℝ) :
    |blend s * leftRadius ε s - (1 - blend s) * rightRadius ε s| ≤ bandReach ε s := by
  have h1 := blend_mem s
  have hR : 0 ≤ rightRadius ε s := mul_nonneg hε.le (by positivity)
  have hL : 0 ≤ leftRadius ε s := mul_nonneg hε.le (by positivity)
  rw [abs_le, bandReach]
  constructor <;>
    nlinarith [mul_nonneg h1.1 hL, mul_nonneg (sub_nonneg.2 h1.2) hR]

/-- The reach is between one and twenty six radii of the tube at its middle. -/
theorem bandReach_mem (hε : 0 < ε) (hs : s ∈ Icc (0 : ℝ) 1) :
    bandReach ε s ∈ Icc ε (26 * ε) := by
  have h1 := blend_mem s
  have hR : ε ≤ rightRadius ε s := le_mul_of_one_le_right hε.le (by nlinarith [sq_nonneg (8 * s)])
  have hL : ε ≤ leftRadius ε s :=
    le_mul_of_one_le_right hε.le (by nlinarith [sq_nonneg (8 * (s - 1))])
  refine ⟨by simp only [bandReach]; nlinarith [mul_le_mul_of_nonneg_left hL h1.1,
    mul_le_mul_of_nonneg_left hR (sub_nonneg.2 h1.2)], ?_⟩
  have e1 : (1 - blend s) * rightRadius ε s ≤ (1 - blend s) * (26 * ε) := by
    rcases le_or_gt s (5 / 8) with h | h
    · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h1.2)
      rw [rightRadius]
      nlinarith [hs.1, mul_le_mul h h hs.1 (by norm_num : (0 : ℝ) ≤ 5 / 8)]
    · simp [blend_eq_one h.le]
  have e2 : blend s * leftRadius ε s ≤ blend s * (26 * ε) := by
    rcases le_or_gt (3 / 8) s with h | h
    · refine mul_le_mul_of_nonneg_left ?_ h1.1
      rw [leftRadius]
      nlinarith [hs.2, mul_le_mul (show 1 - s ≤ 5 / 8 by linarith)
        (show 1 - s ≤ 5 / 8 by linarith) (sub_nonneg.2 hs.2) (by norm_num : (0 : ℝ) ≤ 5 / 8)]
    · simp [blend_eq_zero h.le]
  simp only [bandReach]
  linarith

theorem reach_mul_cos_le (hε : 0 < ε) (hl : 26 * ε < l) (hq : q ∈ bandBox) :
    bandReach ε q.1 * Real.cos (2 * π * q.2) ≤ l - (sheetBand ε l q).re ∧
      bandReach ε q.1 * Real.cos (2 * π * q.2) ≤ l + (sheetBand ε l q).re := by
  obtain ⟨hs, ht⟩ := hq
  obtain ⟨hC, -⟩ := cos_mem_of_abs_le (abs_le.2 ht)
  have h1 := blend_mem q.1
  have h2 := bandReach_mem hε hs
  have hR : 0 ≤ (1 - blend q.1) * rightRadius ε q.1 :=
    mul_nonneg (sub_nonneg.2 h1.2) (mul_nonneg hε.le (by positivity))
  have hL : 0 ≤ blend q.1 * leftRadius ε q.1 := mul_nonneg h1.1 (mul_nonneg hε.le (by positivity))
  have e1 : blend q.1 * leftRadius ε q.1 ≤ blend q.1 * (26 * ε) := by
    rcases le_or_gt (3 / 8) q.1 with h | h
    · refine mul_le_mul_of_nonneg_left ?_ h1.1
      rw [leftRadius]
      nlinarith [hs.2, mul_le_mul (show 1 - q.1 ≤ 5 / 8 by linarith)
        (show 1 - q.1 ≤ 5 / 8 by linarith) (sub_nonneg.2 hs.2) (by norm_num : (0 : ℝ) ≤ 5 / 8)]
    · simp [blend_eq_zero h.le]
  have e2 : (1 - blend q.1) * rightRadius ε q.1 ≤ (1 - blend q.1) * (26 * ε) := by
    rcases le_or_gt q.1 (5 / 8) with h | h
    · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 h1.2)
      rw [rightRadius]
      nlinarith [hs.1, mul_le_mul h h hs.1 (by norm_num : (0 : ℝ) ≤ 5 / 8)]
    · simp [blend_eq_one h.le]
  have e3 := mul_le_of_le_one_right hR hC.2
  have e4 := mul_le_of_le_one_right hL hC.2
  have e5 := mul_le_mul_of_nonneg_left hl.le h1.1
  have e6 := mul_le_mul_of_nonneg_left hl.le (sub_nonneg.2 h1.2)
  rw [re_sheetBand, bandReach]
  constructor <;> linarith

/-- The band keeps off both feet by its reach. -/
theorem bandReach_le_norm (hε : 0 < ε) (hl : 26 * ε < l) (hq : q ∈ bandBox) :
    bandReach ε q.1 ≤ ‖sheetBand ε l q - l‖ ∧ bandReach ε q.1 ≤ ‖sheetBand ε l q + l‖ := by
  obtain ⟨h1, h2⟩ := reach_mul_cos_le hε hl hq
  obtain ⟨hC, -⟩ := cos_mem_of_abs_le (abs_le.2 hq.2)
  have h0 : 0 ≤ bandReach ε q.1 := hε.le.trans (bandReach_mem hε hq.1).1
  have hsum := Real.sin_sq_add_cos_sq (2 * π * q.2)
  have key : ∀ x : ℝ, bandReach ε q.1 * Real.cos (2 * π * q.2) ≤ x →
      bandReach ε q.1 ≤ ‖(x : ℂ) + (sheetBand ε l q).im * I‖ := fun x hx => by
    rw [norm_add_mul_I, ← Real.sqrt_sq h0]
    refine Real.sqrt_le_sqrt ?_
    have : (bandReach ε q.1 * Real.cos (2 * π * q.2)) ^ 2 ≤ x ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h0 (by linarith [hC.1])) hx 2
    rw [im_sheetBand]
    nlinarith
  constructor
  · rw [← norm_neg, show -(sheetBand ε l q - l) = ((l - (sheetBand ε l q).re : ℝ) : ℂ) -
      (sheetBand ε l q).im * I from Complex.ext (by simp) (by simp), ← RCLike.norm_conj]
    simpa [sub_eq_add_neg] using key _ h1
  · rw [show sheetBand ε l q + l = ((l + (sheetBand ε l q).re : ℝ) : ℂ) +
      (sheetBand ε l q).im * I from Complex.ext (by simp; ring) (by simp)]
    exact key _ h2

/-- The derivative of the place along the segment. -/
theorem hasDerivAt_re_sheetBand (ε l s t : ℝ) :
    HasDerivAt (fun x => (sheetBand ε l (x, t)).re)
      (deriv blend s * (-2 * l + (leftRadius ε s + rightRadius ε s) * Real.cos (2 * π * t)) +
        (blend s * (128 * ε * (s - 1)) - (1 - blend s) * (128 * ε * s)) *
          Real.cos (2 * π * t)) s := by
  simp only [re_sheetBand]
  have hb := ((contDiff_blend.differentiable (by simp)) s).hasDerivAt
  refine ((((hb.const_mul 2).const_sub 1).mul_const l).add
    (((hb.mul (hasDerivAt_leftRadius ε s)).sub
      ((hb.const_sub 1).mul (hasDerivAt_rightRadius ε s))).mul_const _)).congr_deriv ?_
  ring

theorem hasDerivAt_bandReach (ε s : ℝ) : HasDerivAt (bandReach ε)
    (deriv blend s * (leftRadius ε s - rightRadius ε s) + (1 - blend s) * (128 * ε * s) +
      blend s * (128 * ε * (s - 1))) s := by
  have hb := ((contDiff_blend.differentiable (by simp)) s).hasDerivAt
  refine (((hb.const_sub 1).mul (hasDerivAt_rightRadius ε s)).add
    (hb.mul (hasDerivAt_leftRadius ε s))).congr_deriv ?_
  ring

theorem deriv_sheetBand_bounds (hε : 0 < ε) (hl : 26 * ε < l) (ht : |t| ≤ 1 / 64) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    deriv (fun x => (sheetBand ε l (x, t)).re) s < 0 ∧
      |deriv (bandReach ε) s| ≤ -2 * deriv (fun x => (sheetBand ε l (x, t)).re) s := by
  obtain ⟨⟨hC, hC'⟩, -⟩ := cos_mem_of_abs_le ht
  rw [(hasDerivAt_re_sheetBand ε l s t).deriv, (hasDerivAt_bandReach ε s).deriv]
  set C := Real.cos (2 * π * t)
  have h1 := blend_mem s
  set u := (1 - blend s) * (128 * ε * s) with hu
  set v := blend s * (128 * ε * (1 - s)) with hv
  have hu0 : 0 ≤ u := mul_nonneg (sub_nonneg.2 h1.2) (by nlinarith [hs.1])
  have hv0 : 0 ≤ v := mul_nonneg h1.1 (by nlinarith [hs.2])
  have huv : 0 < u + v := by
    rcases le_or_gt (blend s) (1 / 2) with h | h
    · have : 0 < u := mul_pos (by linarith) (by nlinarith [hs.1])
      linarith
    · have : 0 < v := mul_pos (by linarith) (by nlinarith [hs.2])
      linarith
  rw [show blend s * (128 * ε * (s - 1)) = -v by rw [hv]; ring]
  set d := deriv blend s with hd
  have hd0 : 0 ≤ d := monotone_blend.deriv_nonneg
  set R := rightRadius ε s
  set L := leftRadius ε s
  have key : d * (-2 * l + (L + R) * C) ≤ -(d * (16 * ε)) ∧ |d * (L - R)| ≤ d * (16 * ε) := by
    by_cases hc : s < 3 / 8 ∨ 5 / 8 < s
    · simp [hd, deriv_blend_eq_zero hc]
    · simp only [not_or, not_lt] at hc
      have e1 : L + R ≤ 36 * ε ∧ |L - R| ≤ 16 * ε := by
        simp only [L, R, leftRadius, rightRadius]
        rw [abs_le]
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith [mul_nonneg (sub_nonneg.2 hc.1) (sub_nonneg.2 hc.2)]
      have hLR : (0 : ℝ) ≤ L + R := by simp only [L, R, leftRadius, rightRadius]; positivity
      refine ⟨by nlinarith [mul_le_of_le_one_right hLR hC'], ?_⟩
      rw [abs_mul, abs_of_nonneg hd0]
      exact mul_le_mul_of_nonneg_left e1.2 hd0
  obtain ⟨k1, k2⟩ := key
  have hd16 : 0 ≤ d * (16 * ε) := mul_nonneg hd0 (by positivity)
  have hw := mul_le_mul_of_nonneg_right hC huv.le
  obtain ⟨k3, k4⟩ := abs_le.1 k2
  refine ⟨by linarith, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith

theorem strictAntiOn_re_sheetBand (hε : 0 < ε) (hl : 26 * ε < l) (ht : |t| ≤ 1 / 64) :
    StrictAntiOn (fun x => (sheetBand ε l (x, t)).re) (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun x _ => (hasDerivAt_re_sheetBand ε l x t).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Icc] at hx
  exact (deriv_sheetBand_bounds hε hl ht hx).1

/-- Along a line of the band the reach changes at most twice as fast as the place. -/
theorem abs_bandReach_sub_le (hε : 0 < ε) (hl : 26 * ε < l) (ht : |t| ≤ 1 / 64) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |bandReach ε a - bandReach ε b| ≤
      2 * |(sheetBand ε l (a, t)).re - (sheetBand ε l (b, t)).re| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (sheetBand ε l (a, t)).re]
    exact this hb ha (not_le.1 hab).le
  set f : ℝ → ℝ := fun x => (sheetBand ε l (x, t)).re
  have hd : ∀ σ : ℝ, |σ| = 1 → AntitoneOn (fun x => 2 * f x + σ * bandReach ε x) (Icc 0 1) := by
    intro σ hσ
    have hf : ∀ x, HasDerivAt (fun x => 2 * f x + σ * bandReach ε x)
        (2 * deriv f x + σ * deriv (bandReach ε) x) x := fun x =>
      ((hasDerivAt_re_sheetBand ε l x t).differentiableAt.hasDerivAt.const_mul 2).add
        ((hasDerivAt_bandReach ε x).differentiableAt.hasDerivAt.const_mul σ)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x _ => (hf x).continuousAt.continuousWithinAt)
      (fun x _ => (hf x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hf x).deriv]
    obtain ⟨-, h⟩ := deriv_sheetBand_bounds hε hl ht hx
    have := le_abs_self (σ * deriv (bandReach ε) x)
    rw [abs_mul, hσ, one_mul] at this
    linarith
  have h1 := hd 1 abs_one ha hb hab
  have h2 := hd (-1) (by simp) ha hb hab
  have h3 : f b ≤ f a := (strictAntiOn_re_sheetBand hε hl ht).antitoneOn ha hb hab
  show _ ≤ 2 * |f a - f b|
  rw [abs_of_nonneg (sub_nonneg.2 h3), abs_le]
  dsimp only at h1 h2
  constructor <;> linarith

theorem reach_growth {K K' B C C' S S' : ℝ} (hK : 0 ≤ K) (hS : 0 ≤ S) (hSS : S ≤ S')
    (hS' : S' ≤ 1 / 10) (hC : 7 / 8 ≤ C) (hC' : 7 / 8 ≤ C') (hsum : S ^ 2 + C ^ 2 = 1)
    (hsum' : S' ^ 2 + C' ^ 2 = 1) (hB : |B| ≤ K) (hgap : |K - K'| ≤ 2 * |B * (C' - C)|) :
    K * S + K * (S' - S) / 2 ≤ K' * S' := by
  have e : (C - C') * (C + C') = S' ^ 2 - S ^ 2 := by linear_combination hsum - hsum'
  have h0 : 0 ≤ S' ^ 2 - S ^ 2 := by nlinarith only [hS, hSS]
  have h1 : 0 ≤ C - C' := by
    by_contra! h
    have h' := mul_neg_of_neg_of_pos h (show 0 < C + C' by linarith)
    linarith
  have h2 : C - C' ≤ S' ^ 2 - S ^ 2 := by
    rw [← e]
    exact le_mul_of_one_le_right h1 (by linarith)
  rw [abs_mul, abs_of_nonpos (by linarith : C' - C ≤ 0), neg_sub] at hgap
  have h3 : |B| * (C - C') ≤ K * (S' ^ 2 - S ^ 2) := mul_le_mul hB h2 h1 hK
  have h4 : K * (1 - 2 * (S' ^ 2 - S ^ 2)) ≤ K' := by linarith [(abs_le.1 hgap).2]
  have h5 := mul_le_mul_of_nonneg_right h4 (hS.trans hSS)
  have h6 : S' * (S' + S) ≤ 1 / 50 := by nlinarith only [hS, hSS, hS']
  have h7 : 0 ≤ K * ((S' - S) * (1 / 2 - 2 * (S' * (S' + S)))) :=
    mul_nonneg hK (mul_nonneg (sub_nonneg.2 hSS) (by linarith))
  linear_combination h5 + h7

/-- **The band is thicker further out.** -/
theorem abs_im_sheetBand_le (hε : 0 < ε) (hl : 26 * ε < l) (hq : q ∈ bandBox) (hq' : q' ∈ bandBox)
    (hre : (sheetBand ε l q).re = (sheetBand ε l q').re) (htt : |q.2| ≤ |q'.2|) :
    |(sheetBand ε l q).im| ≤ |(sheetBand ε l q').im| ∧
      (|q.2| < |q'.2| → |(sheetBand ε l q).im| < |(sheetBand ε l q').im|) := by
  obtain ⟨hs, ht⟩ := hq
  obtain ⟨hs', ht'⟩ := hq'
  replace ht : |q.2| ≤ 1 / 64 := abs_le.2 ht
  replace ht' : |q'.2| ≤ 1 / 64 := abs_le.2 ht'
  obtain ⟨⟨hC, -⟩, hS⟩ := cos_mem_of_abs_le ht
  obtain ⟨⟨hC', -⟩, hS'⟩ := cos_mem_of_abs_le ht'
  obtain ⟨hK, -⟩ := bandReach_mem hε hs
  obtain ⟨hK', -⟩ := bandReach_mem hε hs'
  have habs : ∀ x : ℝ, |x| ≤ 1 / 64 →
      |Real.sin (2 * π * x)| = Real.sin (2 * π * |x|) := fun x hx => by
    have h0 : 0 ≤ Real.sin (2 * π * |x|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.two_pi_pos.le (abs_nonneg x))
        (by nlinarith [Real.pi_pos])
    rcases abs_choice x with e | e <;> rw [e] at h0 ⊢
    · exact abs_of_nonneg h0
    · rw [mul_neg, Real.sin_neg] at h0 ⊢
      exact abs_of_nonpos (by linarith)
  have hmem : ∀ x : ℝ, |x| ≤ 1 / 64 → 2 * π * |x| ∈ Icc (-(π / 2)) (π / 2) := fun x hx => by
    constructor <;> nlinarith [Real.pi_pos, abs_nonneg x]
  have hsin : |Real.sin (2 * π * q.2)| ≤ |Real.sin (2 * π * q'.2)| ∧
      (|q.2| < |q'.2| → |Real.sin (2 * π * q.2)| < |Real.sin (2 * π * q'.2)|) := by
    rw [habs _ ht, habs _ ht']
    exact ⟨Real.strictMonoOn_sin.monotoneOn (hmem _ ht) (hmem _ ht')
        (mul_le_mul_of_nonneg_left htt Real.two_pi_pos.le),
      fun h => Real.strictMonoOn_sin (hmem _ ht) (hmem _ ht')
        (mul_lt_mul_of_pos_left h Real.two_pi_pos)⟩
  have hgap := abs_bandReach_sub_le (l := l) hε hl ht' hs hs'
  rw [show (sheetBand ε l (q.1, q'.2)).re - (sheetBand ε l (q'.1, q'.2)).re =
      (blend q.1 * leftRadius ε q.1 - (1 - blend q.1) * rightRadius ε q.1) *
        (Real.cos (2 * π * q'.2) - Real.cos (2 * π * q.2)) by
    rw [← hre, re_sheetBand, re_sheetBand]; ring] at hgap
  have hmain := reach_growth (hε.le.trans hK) (abs_nonneg (Real.sin (2 * π * q.2))) hsin.1 hS' hC
    hC'
    (by rw [sq_abs]; exact Real.sin_sq_add_cos_sq _)
    (by rw [sq_abs]; exact Real.sin_sq_add_cos_sq _) (abs_sub_blend_le hε q.1) hgap
  rw [im_sheetBand, im_sheetBand, neg_mul, neg_mul, abs_neg, abs_neg, abs_mul, abs_mul,
    abs_of_pos (hε.trans_le hK), abs_of_pos (hε.trans_le hK')]
  refine ⟨by nlinarith [mul_nonneg (hε.le.trans hK) (sub_nonneg.2 hsin.1)], fun h => ?_⟩
  nlinarith [mul_pos (hε.trans_le hK) (sub_pos.2 (hsin.2 h))]

/-- **The band is embedded.** -/
theorem injOn_sheetBand (hε : 0 < ε) (hl : 26 * ε < l) : InjOn (sheetBand ε l) bandBox := by
  intro q hq q' hq' he
  have h1 : |q.2| = |q'.2| := by
    rcases lt_trichotomy |q.2| |q'.2| with h | h | h
    · exact absurd (congrArg (fun z : ℂ => |z.im|) he)
        ((abs_im_sheetBand_le hε hl hq hq' (congrArg re he) h.le).2 h).ne
    · exact h
    · exact absurd (congrArg (fun z : ℂ => |z.im|) he).symm
        ((abs_im_sheetBand_le hε hl hq' hq (congrArg re he).symm h.le).2 h).ne
  have h2 : q.2 = q'.2 := by
    rcases abs_eq_abs.1 h1 with h | h
    · exact h
    · by_contra hne
      have hne' : q'.2 ≠ 0 := fun h0 => hne (by rw [h, h0, neg_zero])
      have hsin : Real.sin (2 * π * q'.2) ≠ 0 := by
        intro hz
        have hx : |2 * π * q'.2| < π := by
          rw [abs_mul, abs_of_pos Real.two_pi_pos]
          nlinarith [Real.pi_pos, abs_le.2 hq'.2, abs_nonneg q'.2]
        exact mul_ne_zero Real.two_pi_pos.ne' hne'
          ((Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.1 hx).1 (abs_lt.1 hx).2).1 hz)
      have h3 := congrArg Complex.im he
      rw [im_sheetBand, im_sheetBand, h, mul_neg, Real.sin_neg] at h3
      have h4 : (bandReach ε q.1 + bandReach ε q'.1) * Real.sin (2 * π * q'.2) = 0 := by
        linear_combination h3
      rcases mul_eq_zero.1 h4 with h5 | h5
      · linarith [(bandReach_mem hε hq.1).1, (bandReach_mem hε hq'.1).1]
      · exact hsin h5
  refine Prod.ext ((strictAntiOn_re_sheetBand hε hl (abs_le.2 hq.2)).injOn hq.1 hq'.1 ?_) h2
  show (sheetBand ε l (q.1, q.2)).re = (sheetBand ε l (q'.1, q.2)).re
  rw [Prod.mk.eta, h2, Prod.mk.eta, he]

theorem sheetBand_of_le (ε l : ℝ) (hq : q.1 ≤ 3 / 8) :
    sheetBand ε l q = (l : ℂ) + polarPoint (rightRadius ε q.1, 1 / 2 + q.2) := by
  rw [sheetBand, loopModel_of_le _ _ (by simpa using hq)]
  simp

theorem sheetBand_of_ge (ε l : ℝ) (hq : 5 / 8 ≤ q.1) :
    sheetBand ε l q = -(l : ℂ) + polarPoint (leftRadius ε q.1, -q.2) := by
  rw [sheetBand, loopModel_of_ge _ _ (by simpa using hq)]
  simp

/-- Only its two ends come as near to a foot as three radii. -/
theorem end_of_norm_le (hε : 0 < ε) (hl : 26 * ε < l) (hq : q ∈ bandBox) :
    (‖sheetBand ε l q - l‖ ≤ 3 * ε → q.1 ≤ 1 / 4) ∧
      (‖sheetBand ε l q + l‖ ≤ 3 * ε → 3 / 4 ≤ q.1) := by
  obtain ⟨h1, h2⟩ := bandReach_le_norm hε hl hq
  obtain ⟨hC, -⟩ := cos_mem_of_abs_le (abs_le.2 hq.2)
  have hbig : q.1 ∈ Ioo (1 / 4 : ℝ) (3 / 4) → 4 * ε < bandReach ε q.1 := fun hs => by
    have hR : 4 * ε < rightRadius ε q.1 := by
      rw [rightRadius]
      nlinarith [mul_self_le_mul_self two_pos.le (show 2 ≤ 8 * q.1 by linarith [hs.1])]
    have hL : 4 * ε < leftRadius ε q.1 := by
      rw [leftRadius]
      nlinarith [mul_self_le_mul_self two_pos.le (show 2 ≤ 8 * (1 - q.1) by linarith [hs.2])]
    obtain ⟨b0, b1⟩ := blend_mem q.1
    rw [bandReach]
    rcases le_or_gt (blend q.1) (1 / 2) with h | h <;>
      nlinarith [mul_le_mul_of_nonneg_left hL.le b0,
        mul_le_mul_of_nonneg_left hR.le (sub_nonneg.2 b1)]
  constructor
  · intro h
    by_contra! hs
    rcases lt_or_ge q.1 (3 / 4) with h' | h'
    · linarith [hbig ⟨hs, h'⟩]
    · have hre := abs_re_le_norm (sheetBand ε l q - l)
      have hK := (bandReach_mem hε hq.1).2
      rw [bandReach, blend_eq_one (by linarith)] at hK
      have hL : 0 ≤ leftRadius ε q.1 := mul_nonneg hε.le (by positivity)
      rw [sub_re, ofReal_re, re_sheetBand, blend_eq_one (by linarith), abs_le] at hre
      nlinarith [mul_le_of_le_one_right hL hC.2]
  · intro h
    by_contra! hs
    rcases lt_or_ge (1 / 4) q.1 with h' | h'
    · linarith [hbig ⟨h', hs⟩]
    · have hre := abs_re_le_norm (sheetBand ε l q + l)
      have hK := (bandReach_mem hε hq.1).2
      rw [bandReach, blend_eq_zero (by linarith)] at hK
      have hR : 0 ≤ rightRadius ε q.1 := mul_nonneg hε.le (by positivity)
      rw [add_re, ofReal_re, re_sheetBand, blend_eq_zero (by linarith), abs_le] at hre
      nlinarith [mul_le_of_le_one_right hR hC.2]

end DiscEmbedding.StageEmbedding
