/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A spider with a bend

The screen looks at the page against the imaginary axis, a little from the side: across runs the
real part with a twentieth of the imaginary part, and of two points seen at one place the lower
one is in front.  The points of the page lie in three flat bands far above each other, of
half-height one at the levels `-1`, `0` and `1`, so the screen shows them band after band, and
each band from left to right.

After the bend the legs of a spider run straight from a weighted mean of their ends, with almost
all the weight in one band.  A leg that stays in this band meets nothing; one that leaves it
passes in front of exactly those it meets whose band is above the middle of its way.

## Main definitions

* `DefectTQFT.SurgeryHQFT.BendTransfer.across`: the place across the screen.
* `DefectTQFT.SurgeryHQFT.BendTransfer.InBand`: the bands.
* `DefectTQFT.SurgeryHQFT.BendTransfer.IsBend`: a spider with its spectators.

## Main results

* `IsBend.across_lt_iff`: the mean is on the side of the legs that stay.
* `IsBend.across_short_ne`: a leg that stays meets nothing.
* `IsBend.in_front_iff`: who is in front where the leg that leaves meets a spectator.
-/

open Finset

noncomputable section

namespace DefectTQFT.SurgeryHQFT.BendTransfer

/-- The place of a point of the page across the screen. -/
def across (z : ℂ) : ℝ :=
  z.re + z.im / 20

/-- The band at the level `ℓ` of a page of half-height `H` with middle `m`. -/
def InBand (m H : ℝ) (ℓ : ℤ) (z : ℂ) : Prop :=
  |z.re - m| ≤ H / 200 ∧ |z.im - ℓ * (H / 3)| ≤ 1

variable {m H : ℝ} {ℓ ℓ' : ℤ} {z z' : ℂ}

/-- Of two points of a band the right one is on the right of the screen. -/
theorem InBand.across_lt_of_re (h : InBand m H ℓ z) (h' : InBand m H ℓ z')
    (hre : z.re + 1 / 8 ≤ z'.re) : across z < across z' := by
  have h₁ := abs_le.1 h.2
  have h₂ := abs_le.1 h'.2
  simp only [across]
  linarith

/-- The higher band is on the right of the screen. -/
theorem InBand.across_lt_of_level (hH : 1000 ≤ H) (h : InBand m H ℓ z) (h' : InBand m H ℓ' z')
    (hl : ℓ < ℓ') : across z < across z' := by
  have h₀ : (ℓ : ℝ) + 1 ≤ ℓ' := by exact_mod_cast hl
  have h₁ := abs_le.1 h.1
  have h₂ := abs_le.1 h'.1
  have h₃ := abs_le.1 h.2
  have h₄ := abs_le.1 h'.2
  have h₅ := mul_le_mul_of_nonneg_right h₀ (show (0 : ℝ) ≤ H / 3 by linarith)
  simp only [across]
  linarith

/-- The place across the screen is affine. -/
theorem across_segment (O E : ℂ) (τ : ℝ) :
    across ((1 - τ) • O + τ • E) = (1 - τ) * across O + τ * across E := by
  simp only [across, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

/-- A segment beside a point does not meet it. -/
theorem across_segment_lt {O E p : ℂ} {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hO : across O < across p) (hE : across E < across p) :
    across ((1 - τ) • O + τ • E) < across p := by
  rw [across_segment]
  exact convex_Iio (across p) hO hE (by linarith [hτ.2]) hτ.1 (by ring)

/-- A segment beside a point does not meet it. -/
theorem lt_across_segment {O E p : ℂ} {τ : ℝ} (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hO : across p < across O) (hE : across p < across E) :
    across p < across ((1 - τ) • O + τ • E) := by
  rw [across_segment]
  exact convex_Ioi (across p) hO hE (by linarith [hτ.2]) hτ.1 (by ring)

/-- **A segment that meets a point** near the horizontal through its first end and goes steeply
away passes it on the side it is going to. -/
theorem meet_steep {O E p : ℂ} {τ : ℝ} (hτ : 0 ≤ τ) (hu : 20 * |(E - O).re| < |(E - O).im|)
    (hv : |(p - O).im| < 20 * |(p - O).re|)
    (hmeet : across ((1 - τ) • O + τ • E) = across p) :
    0 < (E - O).im * (((1 - τ) • O + τ • E).im - p.im) := by
  set u := E - O with hu_def
  set v := p - O with hv_def
  have hw : ((1 - τ) • O + τ • E).im - p.im = τ * u.im - v.im := by
    simp [hu_def, hv_def]
    ring
  have hm : τ * (u.re + u.im / 20) = v.re + v.im / 20 := by
    have := hmeet
    rw [across_segment] at this
    simp only [across, hu_def, hv_def, Complex.sub_re, Complex.sub_im] at this ⊢
    linear_combination this
  rw [hw]
  -- the across part of the leg has the sign of its height, that of the point the sign of its abscissa
  have hu1 : 0 < u.im * (u.re + u.im / 20) := by
    rcases abs_cases u.re with h₁ | h₁ <;> rcases abs_cases u.im with h₂ | h₂ <;>
      nlinarith [h₁.1, h₂.1]
  have hv1 : 0 < v.re * (v.re + v.im / 20) := by
    rcases abs_cases v.re with h₁ | h₁ <;> rcases abs_cases v.im with h₂ | h₂ <;>
      nlinarith [h₁.1, h₂.1]
  have hne : v.re + v.im / 20 ≠ 0 := fun e => by
    rw [e, mul_zero] at hv1
    exact lt_irrefl _ hv1
  have hτ' : 0 < τ := hτ.lt_of_ne fun e => hne (by rw [← hm, ← e, zero_mul])
  have hsame : 0 < u.im * v.re := by
    have : 0 < (u.im * v.re) * (τ * (u.re + u.im / 20)) ^ 2 := by
      have h := mul_pos (mul_pos hτ' hu1) hv1
      rw [← hm] at h
      linear_combination h
    exact pos_of_mul_pos_left this (sq_nonneg _)
  have hdom : |v.im * u.re| < u.im * v.re := by
    rw [← abs_of_pos hsame, abs_mul, abs_mul]
    have h₁ : 0 < |v.re| := abs_pos.2 (right_ne_zero_of_mul hsame.ne')
    nlinarith [mul_le_mul hv.le le_rfl (abs_nonneg u.re) (by positivity),
      mul_lt_mul_of_pos_right hu h₁]
  have hpos : 0 < u.im * v.re - v.im * u.re := by linarith [le_abs_self (v.im * u.re)]
  have key : u.im * (τ * u.im - v.im) * (u.im * (u.re + u.im / 20)) =
      u.im ^ 2 * (u.im * v.re - v.im * u.re) := by
    linear_combination u.im ^ 3 * hm
  by_contra hcon
  push Not at hcon
  have hu2 : 0 < u.im ^ 2 := lt_of_le_of_ne (sq_nonneg _) (fun e => by
    rw [eq_comm, sq_eq_zero_iff] at e
    rw [e, zero_mul] at hsame
    exact lt_irrefl _ hsame)
  linarith [mul_pos hu2 hpos, mul_nonpos_of_nonpos_of_nonneg hcon hu1.le, key]

variable {ι : Type*} [Fintype ι]

/-- **A spider with a bend**: the ends of its legs in their bands, weights with little outside the
band `ℓ`, and a spectator in a band, in which it is apart from the ends on one side. -/
structure IsBend (m H : ℝ) (μ : ι → ℝ) (E : ι → ℂ) (L : ι → ℤ) (ℓ : ℤ) (p : ℂ) (k : ℤ) :
    Prop where
  high : 1000 ≤ H
  nonneg : ∀ j, 0 ≤ μ j
  total : ∑ j, μ j = 1
  small : (∑ j ∈ univ.filter (fun j => L j ≠ ℓ), μ j) * H ≤ 1 / 10
  level : ∀ j, |L j| ≤ 1
  spectator_level : |k| ≤ 1
  ends : ∀ j, InBand m H (L j) (E j)
  spectator : InBand m H k p
  apart : (∀ j, L j = k → (E j).re + 1 / 8 ≤ p.re) ∨ ∀ j, L j = k → p.re + 1 / 8 ≤ (E j).re

namespace IsBend

variable {μ : ι → ℝ} {E : ι → ℂ} {L : ι → ℤ} {p : ℂ} {k : ℤ}

/-- A weighted sum over the legs is bounded by its bounds in and outside the band. -/
theorem sum_le (h : IsBend m H μ E L ℓ p k) (f : ι → ℝ) {a b : ℝ} (hb : 0 ≤ b)
    (hin : ∀ j, L j = ℓ → f j ≤ a) (hout : ∀ j, f j ≤ b * H) :
    ∑ j, μ j * f j ≤ a + (b / 10 + |a| / 10000) := by
  set δ := ∑ j ∈ univ.filter (fun j => L j ≠ ℓ), μ j with hδ
  have hδ0 : 0 ≤ δ := sum_nonneg fun j _ => h.nonneg j
  have hδ1 : δ ≤ 1 / 10000 := by
    nlinarith [h.small, h.high, mul_le_mul_of_nonneg_left h.high hδ0]
  have hsplit : ∀ g : ι → ℝ, ∑ j, g j =
      (∑ j ∈ univ.filter (fun j => L j = ℓ), g j) +
        ∑ j ∈ univ.filter (fun j => L j ≠ ℓ), g j := fun g =>
    (sum_filter_add_sum_filter_not univ _ g).symm
  have hin' : ∑ j ∈ univ.filter (fun j => L j = ℓ), μ j = 1 - δ := by
    linarith [hsplit μ, h.total]
  have h₁ : ∑ j ∈ univ.filter (fun j => L j = ℓ), μ j * f j ≤ (1 - δ) * a := by
    rw [← hin', sum_mul]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hin j (mem_filter.1 hj).2) (h.nonneg j)
  have h₂ : ∑ j ∈ univ.filter (fun j => L j ≠ ℓ), μ j * f j ≤ δ * (b * H) := by
    rw [hδ, sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hout j) (h.nonneg j)
  have h₃ : δ * (b * H) ≤ b / 10 := by
    calc δ * (b * H) = b * (δ * H) := by ring
      _ ≤ b * (1 / 10) := mul_le_mul_of_nonneg_left h.small hb
      _ = b / 10 := by ring
  have h₄ : -(δ * a) ≤ |a| / 10000 :=
    (neg_le_abs _).trans (by
      rw [abs_mul, abs_of_nonneg hδ0]
      exact (mul_le_mul_of_nonneg_right hδ1 (abs_nonneg a)).trans_eq (by ring))
  linarith [hsplit fun j => μ j * f j]

/-- The mean is affine in the ends. -/
theorem sub_mean (h : IsBend m H μ E L ℓ p k) (z : ℂ) :
    (z - ∑ j, μ j • E j).re = ∑ j, μ j * (z - E j).re ∧
      (z - ∑ j, μ j • E j).im = ∑ j, μ j * (z - E j).im := by
  simp [mul_sub, sum_sub_distrib, ← sum_mul, h.total]

/-- Two points in bands are not far apart. -/
theorem band_bounds (h : IsBend m H μ E L ℓ p k) {i j : ℤ} {x y : ℂ} (hi : |i| ≤ 1) (hj : |j| ≤ 1)
    (hx : InBand m H i x) (hy : InBand m H j y) :
    |(x - y).re| ≤ H / 100 ∧ |(x - y).im| ≤ H := by
  have hi' : |(i : ℝ)| ≤ 1 := by exact_mod_cast hi
  have hj' : |(j : ℝ)| ≤ 1 := by exact_mod_cast hj
  have h₁ := abs_le.1 hx.1
  have h₂ := abs_le.1 hy.1
  have h₃ := abs_le.1 hx.2
  have h₄ := abs_le.1 hy.2
  have hH := h.high
  have h₅ := abs_le.1 hi'
  have h₆ := abs_le.1 hj'
  constructor <;> rw [abs_le] <;> simp only [Complex.sub_re, Complex.sub_im] <;>
    constructor <;> nlinarith

/-- The place across is that of the weighted places. -/
theorem across_mean_sub (h : IsBend m H μ E L ℓ p k) (z : ℂ) :
    across z - across (∑ j, μ j • E j) = ∑ j, μ j * (across z - across (E j)) := by
  have e₁ : across z - across (∑ j, μ j • E j) =
      (z - ∑ j, μ j • E j).re + (z - ∑ j, μ j • E j).im / 20 := by
    simp only [across, Complex.sub_re, Complex.sub_im]
    ring
  rw [e₁, (h.sub_mean z).1, (h.sub_mean z).2, sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by simp only [across, Complex.sub_re, Complex.sub_im]; ring

/-- Beside the band of the spectator the mean is like the legs that stay. -/
theorem flat (h : IsBend m H μ E L ℓ p k) (hk : k = ℓ) :
    |(p - ∑ j, μ j • E j).im| < 20 * |(p - ∑ j, μ j • E j).re| := by
  obtain ⟨er, ei⟩ := h.sub_mean p
  have hH := h.high
  have hb := fun j => h.band_bounds h.spectator_level (h.level j) h.spectator (h.ends j)
  have him : |∑ j, μ j * (p - E j).im| ≤ 22 / 10 := by
    have key : ∀ j, L j = ℓ → |(p - E j).im| ≤ 2 := fun j hj => by
      have h₁ := abs_le.1 h.spectator.2
      have h₂ := abs_le.1 (h.ends j).2
      rw [hk] at h₁
      rw [hj] at h₂
      rw [abs_le, Complex.sub_im]
      constructor <;> linarith
    have u := h.sum_le (fun j => (p - E j).im) zero_le_one
      (fun j hj => le_of_abs_le (key j hj)) fun j => by
        rw [one_mul]; exact le_of_abs_le (hb j).2
    have l := h.sum_le (fun j => -(p - E j).im) zero_le_one
      (fun j hj => (neg_le_abs _).trans (key j hj)) fun j => by
        rw [one_mul]; exact (neg_le_abs _).trans (hb j).2
    simp only [mul_neg, sum_neg_distrib] at l
    simp only [abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at u l
    rw [abs_le]
    constructor <;> linarith
  have hre : 12 / 100 ≤ |∑ j, μ j * (p - E j).re| := by
    rcases h.apart with ha | ha
    · have l := h.sum_le (fun j => -(p - E j).re) (show (0 : ℝ) ≤ 1 / 100 by norm_num)
        (a := -(1 / 8)) (fun j hj => by
          have := ha j (hj.trans hk.symm); simp only [Complex.sub_re]; linarith)
        fun j => by linarith [neg_le_abs (p - E j).re, (hb j).1]
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at l
      simp only [mul_neg, sum_neg_distrib] at l
      exact le_trans (by linarith) (le_abs_self _)
    · have u := h.sum_le (fun j => (p - E j).re) (show (0 : ℝ) ≤ 1 / 100 by norm_num)
        (a := -(1 / 8)) (fun j hj => by
          have := ha j (hj.trans hk.symm); simp only [Complex.sub_re]; linarith)
        fun j => by linarith [le_abs_self (p - E j).re, (hb j).1]
      rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at u
      exact le_trans (by linarith) (neg_le_abs _)
  rw [er, ei]
  linarith

/-- The mean is left of what all legs that stay are clearly left of. -/
theorem across_mean_lt (h : IsBend m H μ E L ℓ p k)
    (hs : ∀ j, L j = ℓ → (E j).re + 1 / 8 ≤ p.re ∧ k = ℓ ∨ ℓ < k) :
    across (∑ j, μ j • E j) < across p := by
  have hH := h.high
  have hb := fun j => h.band_bounds h.spectator_level (h.level j) h.spectator (h.ends j)
  have u := h.sum_le (fun j => across (E j) - across p) (show (0 : ℝ) ≤ 3 / 50 by norm_num)
    (a := -(1 / 40))
    (fun j hj => by
      have h₁ := abs_le.1 (h.ends j).2
      have h₂ := abs_le.1 h.spectator.2
      have h₃ := abs_le.1 (h.ends j).1
      have h₄ := abs_le.1 h.spectator.1
      rw [hj] at h₁
      rcases hs j hj with ⟨hr, hk⟩ | hl
      · rw [hk] at h₂
        simp only [across]
        linarith
      · have h₀ : (ℓ : ℝ) + 1 ≤ k := by exact_mod_cast hl
        have h₅ := mul_le_mul_of_nonneg_right h₀ (show (0 : ℝ) ≤ H / 3 by linarith)
        simp only [across]
        linarith)
    fun j => by
      have h₁ := abs_le.1 (hb j).1
      have h₂ := abs_le.1 (hb j).2
      simp only [across, Complex.sub_re, Complex.sub_im] at h₁ h₂ ⊢
      linarith
  have e := h.across_mean_sub p
  rw [show ∑ j, μ j * (across (E j) - across p) = -∑ j, μ j * (across p - across (E j)) by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun j _ => by ring, ← e] at u
  rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)] at u
  linarith

/-- The mean is right of what all legs that stay are clearly right of. -/
theorem lt_across_mean (h : IsBend m H μ E L ℓ p k)
    (hs : ∀ j, L j = ℓ → p.re + 1 / 8 ≤ (E j).re ∧ k = ℓ ∨ k < ℓ) :
    across p < across (∑ j, μ j • E j) := by
  have hH := h.high
  have hb := fun j => h.band_bounds h.spectator_level (h.level j) h.spectator (h.ends j)
  have u := h.sum_le (fun j => across p - across (E j)) (show (0 : ℝ) ≤ 3 / 50 by norm_num)
    (a := -(1 / 40))
    (fun j hj => by
      have h₁ := abs_le.1 (h.ends j).2
      have h₂ := abs_le.1 h.spectator.2
      have h₃ := abs_le.1 (h.ends j).1
      have h₄ := abs_le.1 h.spectator.1
      rw [hj] at h₁
      rcases hs j hj with ⟨hr, hk⟩ | hl
      · rw [hk] at h₂
        simp only [across]
        linarith
      · have h₀ : (k : ℝ) + 1 ≤ ℓ := by exact_mod_cast hl
        have h₅ := mul_le_mul_of_nonneg_right h₀ (show (0 : ℝ) ≤ H / 3 by linarith)
        simp only [across]
        linarith)
    fun j => by
      have h₁ := abs_le.1 (hb j).1
      have h₂ := abs_le.1 (hb j).2
      simp only [across, Complex.sub_re, Complex.sub_im] at h₁ h₂ ⊢
      linarith
  rw [← h.across_mean_sub p, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 40)] at u
  linarith

/-- **The mean is on the side of the legs that stay.** -/
theorem across_lt_iff (h : IsBend m H μ E L ℓ p k) {j : ι} (hj : L j = ℓ) :
    (across p < across (∑ i, μ i • E i) ↔ across p < across (E j)) ∧
      across p ≠ across (∑ i, μ i • E i) ∧ across p ≠ across (E j) := by
  have hjl : InBand m H ℓ (E j) := hj ▸ h.ends j
  rcases lt_trichotomy ℓ k with hl | hl | hl
  · have a := h.across_mean_lt fun _ _ => Or.inr hl
    have b := hjl.across_lt_of_level h.high h.spectator hl
    exact ⟨iff_of_false a.not_gt b.not_gt, a.ne', b.ne'⟩
  · rcases h.apart with ha | ha
    · have a := h.across_mean_lt fun i hi => Or.inl ⟨ha i (hi.trans hl), hl.symm⟩
      have b := hjl.across_lt_of_re (hl ▸ h.spectator) (ha j (hj.trans hl))
      exact ⟨iff_of_false a.not_gt b.not_gt, a.ne', b.ne'⟩
    · have a := h.lt_across_mean fun i hi => Or.inl ⟨ha i (hi.trans hl), hl.symm⟩
      have b := (hl ▸ h.spectator).across_lt_of_re hjl (ha j (hj.trans hl))
      exact ⟨iff_of_true a b, a.ne, b.ne⟩
  · have a := h.lt_across_mean fun _ _ => Or.inr hl
    have b := h.spectator.across_lt_of_level h.high hjl hl
    exact ⟨iff_of_true a b, a.ne, b.ne⟩

/-- **A leg that stays meets no spectator.** -/
theorem across_short_ne (h : IsBend m H μ E L ℓ p k) {j : ι} (hj : L j = ℓ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    across ((1 - τ) • (∑ i, μ i • E i) + τ • E j) ≠ across p := by
  obtain ⟨hiff, ho, he⟩ := h.across_lt_iff hj
  rcases lt_or_gt_of_ne ho with a | a
  · exact (lt_across_segment hτ a (hiff.1 a)).ne'
  · exact (across_segment_lt hτ a
      (lt_of_le_of_ne (not_lt.1 fun b => a.not_gt (hiff.2 b)) he.symm)).ne

/-- **No end of a leg stands across where a spectator does.** -/
theorem across_end_ne (h : IsBend m H μ E L ℓ p k) (j : ι) : across (E j) ≠ across p := by
  rcases lt_trichotomy (L j) k with hl | hl | hl
  · exact ((h.ends j).across_lt_of_level h.high h.spectator hl).ne
  · rcases h.apart with ha | ha
    · exact ((hl ▸ h.ends j).across_lt_of_re h.spectator (ha j hl)).ne
    · exact (h.spectator.across_lt_of_re (hl ▸ h.ends j) (ha j hl)).ne'
  · exact (h.spectator.across_lt_of_level h.high (h.ends j) hl).ne'

/-- The leg that leaves goes steeply to its band. -/
theorem steep (h : IsBend m H μ E L ℓ p k) {j : ι} (hj : L j ≠ ℓ) :
    20 * |(E j - ∑ i, μ i • E i).re| < |(E j - ∑ i, μ i • E i).im| ∧
      (0 < (E j - ∑ i, μ i • E i).im ↔ ℓ < L j) := by
  obtain ⟨er, ei⟩ := h.sub_mean (E j)
  have hH := h.high
  have hb := fun i => h.band_bounds (h.level j) (h.level i) (h.ends j) (h.ends i)
  have hre : |∑ i, μ i * (E j - E i).re| ≤ H / 100 :=
    calc |∑ i, μ i * (E j - E i).re| ≤ ∑ i, μ i * (H / 100) :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
            rw [abs_mul, abs_of_nonneg (h.nonneg i)]
            exact mul_le_mul_of_nonneg_left (hb i).1 (h.nonneg i))
      _ = H / 100 := by rw [← sum_mul, h.total, one_mul]
  have h₂ := abs_le.1 (h.ends j).2
  rw [er, ei]
  rcases lt_or_gt_of_ne hj with hl | hl
  · have h₀ : (L j : ℝ) + 1 ≤ ℓ := by exact_mod_cast hl
    have u := h.sum_le (fun i => (E j - E i).im) zero_le_one (a := 2 - H / 3)
      (fun i hi => by
        have h₁ := abs_le.1 (h.ends i).2
        rw [hi] at h₁
        simp only [Complex.sub_im]
        nlinarith)
      fun i => by rw [one_mul]; exact le_of_abs_le (hb i).2
    rw [abs_of_nonpos (show (2 : ℝ) - H / 3 ≤ 0 by linarith)] at u
    refine ⟨?_, iff_of_false (by linarith) hl.not_gt⟩
    rw [abs_of_nonpos (show ∑ i, μ i * (E j - E i).im ≤ 0 by linarith)]
    linarith
  · have h₀ : (ℓ : ℝ) + 1 ≤ L j := by exact_mod_cast hl
    have u := h.sum_le (fun i => -(E j - E i).im) zero_le_one (a := 2 - H / 3)
      (fun i hi => by
        have h₁ := abs_le.1 (h.ends i).2
        rw [hi] at h₁
        simp only [Complex.sub_im]
        nlinarith)
      fun i => by rw [one_mul]; exact (neg_le_abs _).trans (hb i).2
    rw [abs_of_nonpos (show (2 : ℝ) - H / 3 ≤ 0 by linarith)] at u
    simp only [mul_neg, sum_neg_distrib] at u
    refine ⟨?_, iff_of_true (by linarith) hl⟩
    rw [abs_of_nonneg (show 0 ≤ ∑ i, μ i * (E j - E i).im by linarith)]
    linarith

/-- **Where a leg that leaves for the next band meets a spectator** it is in front exactly if the
band of the spectator is above the middle of the way of the leg. -/
theorem in_front_iff (h : IsBend m H μ E L ℓ p k) {j : ι} (hnext : |L j - ℓ| = 1) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hmeet : across ((1 - τ) • (∑ i, μ i • E i) + τ • E j) = across p) :
    (((1 - τ) • (∑ i, μ i • E i) + τ • E j).im < p.im ↔ ℓ + L j < 2 * k) ∧
      ((1 - τ) • (∑ i, μ i • E i) + τ • E j).im ≠ p.im := by
  have hj : L j ≠ ℓ := fun e => by simp [e] at hnext
  set O := ∑ i, μ i • E i with hO
  set S := (1 - τ) • O + τ • E j with hS
  obtain ⟨hsteep, hup⟩ := h.steep hj
  have hne : (E j - O).im ≠ 0 := fun e => by
    rw [e, abs_zero] at hsteep
    linarith [abs_nonneg (E j - O).re]
  by_cases hk : k = ℓ
  · -- a spectator of the band the leg leaves
    have hm := meet_steep hτ.1 hsteep (h.flat hk) hmeet
    have e : ((1 - τ) • O + τ • E j).im - p.im ≠ 0 := fun e => by
      rw [e, mul_zero] at hm; exact lt_irrefl _ hm
    refine ⟨?_, fun e' => e (by rw [e', sub_self])⟩
    subst hk
    by_cases hl : k < L j
    · have := hup.2 hl
      exact iff_of_false (by nlinarith) (by omega)
    · have : (E j - O).im < 0 := lt_of_le_of_ne (not_lt.1 fun a => hl (hup.1 a)) hne
      exact iff_of_true (by nlinarith) (by omega)
  by_cases hk' : k = L j
  · -- a spectator of the band it goes to
    have hflat : |(p - E j).im| < 20 * |(p - E j).re| := by
      have h₁ := abs_le.1 h.spectator.2
      have h₂ := abs_le.1 (h.ends j).2
      rw [hk'] at h₁
      have him : |(p - E j).im| ≤ 2 := by
        rw [abs_le, Complex.sub_im]; constructor <;> linarith
      have hre : 1 / 8 ≤ |(p - E j).re| := by
        rcases h.apart with ha | ha <;> have := ha j hk'.symm <;> rw [Complex.sub_re]
        · exact le_trans (by linarith) (le_abs_self _)
        · exact le_trans (by linarith) (neg_le_abs _)
      linarith
    have hs : (1 - (1 - τ)) • E j + (1 - τ) • O = S := by
      rw [hS, sub_sub_cancel]; exact add_comm _ _
    have hm := meet_steep (O := E j) (E := O) (τ := 1 - τ) (by linarith [hτ.2])
      (by rwa [← neg_sub (E j) O, Complex.neg_re, Complex.neg_im, abs_neg, abs_neg]) hflat
      (by rw [hs]; exact hmeet)
    rw [hs, ← neg_sub (E j) O, Complex.neg_im] at hm
    refine ⟨?_, fun e => by rw [e, sub_self, mul_zero] at hm; exact lt_irrefl _ hm⟩
    subst hk'
    by_cases hl : ℓ < L j
    · have := hup.2 hl
      exact iff_of_true (by nlinarith) (by omega)
    · have : (E j - O).im < 0 := lt_of_le_of_ne (not_lt.1 fun a => hl (hup.1 a)) hne
      exact iff_of_false (by nlinarith) (by omega)
  · -- the third band is not reached
    exfalso
    have lj := abs_le.1 hnext.le
    rcases lt_or_gt_of_ne hk with a | a
    · by_cases b : k < L j
      · exact (lt_across_segment hτ (h.lt_across_mean fun _ _ => Or.inr a)
          (h.spectator.across_lt_of_level h.high (h.ends j) b)).ne' hmeet
      · omega
    · by_cases b : L j < k
      · exact (across_segment_lt hτ (h.across_mean_lt fun _ _ => Or.inr a)
          ((h.ends j).across_lt_of_level h.high h.spectator b)).ne hmeet
      · omega

end IsBend

end DefectTQFT.SurgeryHQFT.BendTransfer

end
