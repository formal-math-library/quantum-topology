/-
Diffeomorphisms of the circle with given values on an arc.
-/
import Canon.Lemmas.ConformalNet.Dual.CircleDiffeo
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Diffeomorphisms of the circle affine on an arc

A smooth increasing function that is affine with one slope near both ends of a segment can have
any increasing values at the ends; a function that commutes with the turn near one point spreads
to a diffeomorphism of the circle. Together they extend an affine map of an arc.

## Main results

* `ConformalNet.exists_interpolation`: affine germs with one slope are joined.
* `ConformalNet.IsCircleDiffeo.exists_periodisation`: a lift from one window.
* `ConformalNet.IsCircleDiffeo.exists_affine_extension`: affine maps of arcs extend.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace ConformalNet

/-- **Affine germs with one slope are joined** by a smooth function with positive derivative. -/
theorem exists_interpolation {p q P Q a : ℝ} (hpq : p < q) (hPQ : P < Q) (ha : 0 < a) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ ∃ ε > (0 : ℝ),
      (∀ t, t < p + ε → f t = P + a * (t - p)) ∧ ∀ t, q - ε < t → f t = Q + a * (t - q) := by
  set L := q - p with hL
  set u := max (L - (Q - P) / a) (L / 2) with hu
  have hLpos : 0 < L := sub_pos.2 hpq
  have huL : u < L := max_lt (by linarith [div_pos (sub_pos.2 hPQ) ha]) (by linarith)
  have hu0 : 0 < u := (half_pos hLpos).trans_le (le_max_right _ _)
  let b : ContDiffBump ((p + q) / 2) :=
    ⟨(u + L) / 4, (u + 3 * L) / 8, by linarith, by linarith⟩
  have hc : Continuous fun t => b t := b.continuous
  set δ := (L - u) / 8 with hδ
  have hδpos : 0 < δ := by linarith
  have hzero : ∀ t, t ≤ p + δ ∨ q - δ ≤ t → b t = 0 := fun t ht => by
    refine b.zero_of_le_dist ?_
    rw [Real.dist_eq]
    rcases ht with h | h
    · exact le_trans (by show (u + 3 * L) / 8 ≤ -(t - (p + q) / 2); linarith) (neg_le_abs _)
    · exact le_trans (by show (u + 3 * L) / 8 ≤ t - (p + q) / 2; linarith) (le_abs_self _)
  set I : ℝ := ∫ t in p..q, b t with hI
  have hII : (u + L) / 2 ≤ I := by
    have h := intervalIntegral.integral_mono_interval (μ := volume)
      (a := (p + q) / 2 - (u + L) / 4) (b := (p + q) / 2 + (u + L) / 4) (c := p) (d := q)
      (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun t => b.nonneg) (hc.intervalIntegrable _ _)
    have hone : ∫ t in ((p + q) / 2 - (u + L) / 4)..((p + q) / 2 + (u + L) / 4), b t =
        (u + L) / 2 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) fun t ht => ?_]
      · rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      · rw [Set.uIcc_of_le (by linarith)] at ht
        refine b.one_of_mem_closedBall ?_
        rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
        show -((u + L) / 4) ≤ _ ∧ _ ≤ (u + L) / 4
        constructor <;> linarith [ht.1, ht.2]
    rwa [hone] at h
  have hIpos : 0 < I := by linarith
  set κ : ℝ := (Q - P - a * L) / I with hκ
  let F : ℝ → ℝ := fun s => ∫ t in p..s, b t
  have hF : ∀ s, HasDerivAt F (b s) s := fun s => hc.integral_hasStrictDerivAt _ s |>.hasDerivAt
  let f : ℝ → ℝ := fun s => P + a * (s - p) + κ * F s
  have hf : ∀ s, HasDerivAt f (a * 1 + κ * b s) s := fun s =>
    ((((hasDerivAt_id s).sub_const p).const_mul a).const_add P).add ((hF s).const_mul κ)
  have hpos : ∀ s, 0 < a * 1 + κ * b s := fun s => by
    rw [mul_one]
    rcases le_or_gt 0 κ with h | h
    · linarith [mul_nonneg h (b.nonneg (x := s))]
    · have h1 : κ ≤ κ * b s := le_mul_of_le_one_right h.le b.le_one
      have h2 : -a < κ := by
        rw [hκ, lt_div_iff₀ hIpos]
        have h3 : a * (L - (Q - P) / a) ≤ a * u :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le
        have h4 : a * ((Q - P) / a) = Q - P := mul_div_cancel₀ _ ha.ne'
        nlinarith [mul_lt_mul_of_pos_left (show u < I by linarith) ha]
      linarith
  refine ⟨f, ?_, fun s => by rw [(hf s).deriv]; exact hpos s, δ, hδpos, fun s hs => ?_,
    fun s hs => ?_⟩
  · refine contDiff_infty_iff_deriv.2 ⟨fun s => (hf s).differentiableAt, ?_⟩
    rw [funext fun s => (hf s).deriv]
    exact contDiff_const.add (contDiff_const.mul b.contDiff)
  · have h0 : F s = 0 := by
      refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
      refine hzero t (Or.inl ?_)
      rcases Set.mem_uIcc.1 ht with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
    show P + a * (s - p) + κ * F s = P + a * (s - p)
    rw [h0, mul_zero, add_zero]
  · have h0 : F s = I := by
      have h := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hc.intervalIntegrable p q) (hc.intervalIntegrable q s)
      have hz : ∫ t in q..s, b t = 0 := by
        refine (intervalIntegral.integral_congr fun t ht => ?_).trans intervalIntegral.integral_zero
        refine hzero t (Or.inr ?_)
        rcases Set.mem_uIcc.1 ht with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      rw [hz, add_zero, ← hI] at h
      exact h.symm
    show P + a * (s - p) + κ * F s = Q + a * (s - q)
    rw [h0, hκ, div_mul_cancel₀ _ hIpos.ne', hL]
    ring

namespace IsCircleDiffeo

/-- **A lift from one window.** A smooth function with positive derivative that commutes with the
turn near `m` agrees with a diffeomorphism of the circle from just before `m` to just after
`m + 4`. -/
theorem exists_periodisation {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : ∀ t, 0 < deriv f t)
    {m δ : ℝ} (hδ : 0 < δ) (hm : ∀ t, |t - m| < δ → f (t + 4) = f t + 4) :
    ∃ G, IsCircleDiffeo G ∧ ∃ η > (0 : ℝ), ∀ t, m - η < t → t < m + 4 + η → G t = f t := by
  set η := min δ 1 with hη
  have hη0 : 0 < η := lt_min hδ one_pos
  have hηδ : η ≤ δ := min_le_left _ _
  have hη1 : η ≤ 1 := min_le_right _ _
  let G : ℝ → ℝ := fun x => f (x - 4 * (⌊(x - m) / 4⌋ : ℤ)) + 4 * (⌊(x - m) / 4⌋ : ℤ)
  have hloc : ∀ x, ∀ k : ℤ, m - η < x - 4 * (k : ℝ) → x - 4 * (k : ℝ) < m + 4 + η →
      G x = f (x - 4 * (k : ℝ)) + 4 * (k : ℝ) := fun x k h₁ h₂ => by
    show f (x - 4 * (⌊(x - m) / 4⌋ : ℤ)) + 4 * (⌊(x - m) / 4⌋ : ℤ) = _
    have f₁ := Int.floor_le ((x - m) / 4)
    have f₂ := Int.lt_floor_add_one ((x - m) / 4)
    generalize ⌊(x - m) / 4⌋ = n at f₁ f₂ ⊢
    have e₁ : (k : ℝ) < ((n + 2 : ℤ) : ℝ) := by push_cast; linarith
    have e₂ : (n : ℝ) < ((k + 2 : ℤ) : ℝ) := by push_cast; linarith
    rcases (show n = k ∨ n = k + 1 ∨ n + 1 = k by
      have := Int.cast_lt.1 e₁; have := Int.cast_lt.1 e₂; omega) with e | e | e
    · rw [e]
    · subst e
      push_cast at f₁ f₂ ⊢
      have h := hm (x - 4 * ((k : ℝ) + 1)) (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [show x - 4 * (k : ℝ) = x - 4 * ((k : ℝ) + 1) + 4 by ring, h]
      ring
    · subst e
      push_cast at f₁ f₂ h₁ h₂ ⊢
      have h := hm (x - 4 * ((n : ℝ) + 1)) (abs_lt.2 ⟨by linarith, by linarith⟩)
      rw [show x - 4 * (n : ℝ) = x - 4 * ((n : ℝ) + 1) + 4 by ring, h]
      ring
  have hev : ∀ x, ∃ k : ℤ, G =ᶠ[𝓝 x] fun y => f (y - 4 * (k : ℝ)) + 4 * (k : ℝ) := fun x => by
    refine ⟨⌊(x - m) / 4⌋, ?_⟩
    have f₁ := Int.floor_le ((x - m) / 4)
    have f₂ := Int.lt_floor_add_one ((x - m) / 4)
    filter_upwards [eventually_gt_nhds (show x - η < x by linarith),
      eventually_lt_nhds (show x < x + η by linarith)] with y hy hy'
    exact hloc y _ (by linarith) (by linarith)
  refine ⟨G, ⟨contDiff_iff_contDiffAt.2 fun x => ?_, fun x => ?_, fun x => ?_⟩, η, hη0,
    fun t h₁ h₂ => ?_⟩
  · obtain ⟨k, hk⟩ := hev x
    exact ((hf.comp (contDiff_id.sub contDiff_const)).add
      contDiff_const).contDiffAt.congr_of_eventuallyEq hk
  · obtain ⟨k, hk⟩ := hev x
    rw [hk.deriv_eq, deriv_add_const, deriv_comp_sub_const]
    exact hd _
  · show f (x + 4 - 4 * (⌊(x + 4 - m) / 4⌋ : ℤ)) + _ = _
    rw [show (x + 4 - m) / 4 = (x - m) / 4 + 1 by ring, Int.floor_add_one]
    push_cast
    rw [show x + 4 - 4 * ((⌊(x - m) / 4⌋ : ℝ) + 1) = x - 4 * (⌊(x - m) / 4⌋ : ℝ) by ring]
    simp only [G]
    ring
  · have h := hloc t 0 (by push_cast; linarith) (by push_cast; linarith)
    rw [Int.cast_zero, mul_zero, sub_zero, add_zero] at h
    exact h

/-- **Affine maps of arcs extend.** An increasing affine map of an arc onto a shorter one than
the circle is the restriction of a diffeomorphism of the circle, near both ends too. -/
theorem exists_affine_extension {p q P a : ℝ} (hpq : p < q) (hq : q < p + 4) (ha : 0 < a)
    (hlen : a * (q - p) < 4) :
    ∃ G, IsCircleDiffeo G ∧ ∃ ε > (0 : ℝ), ∀ t, p - ε < t → t < q + ε →
      G t = P + a * (t - p) := by
  obtain ⟨f, hf, hd, δ, hδ, hlo, hhi⟩ :=
    exists_interpolation (p := q) (q := p + 4) (P := P + a * (q - p)) (Q := P + 4) (a := a)
      hq (by linarith) ha
  have hm : ∀ t, |t - (p + q) / 2| < (q - p) / 2 → f (t + 4) = f t + 4 := fun t ht => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 ht
    rw [hlo t (by linarith), hhi (t + 4) (by linarith)]
    ring
  obtain ⟨G, hG, η, hη, hGf⟩ := exists_periodisation hf hd (half_pos (sub_pos.2 hpq)) hm
  refine ⟨G, hG, min δ ((q - p) / 4), lt_min hδ (by linarith), fun t h₁ h₂ => ?_⟩
  have h₃ : min δ ((q - p) / 4) ≤ δ := min_le_left _ _
  have h₄ : min δ ((q - p) / 4) ≤ (q - p) / 4 := min_le_right _ _
  rcases lt_or_ge t ((p + q) / 2) with h | h
  · have e := hG.map_add_four t
    rw [hGf (t + 4) (by linarith) (by linarith), hhi (t + 4) (by linarith)] at e
    linarith
  · rw [hGf t (by linarith) (by linarith), hlo t (by linarith)]
    ring

end IsCircleDiffeo

end ConformalNet
