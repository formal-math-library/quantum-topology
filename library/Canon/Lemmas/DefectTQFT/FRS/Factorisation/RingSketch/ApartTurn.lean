/-
The line of `V'` and the middle leg of a picture of the ring, with their turns.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.RingSketch.Apart

/-!
# The two ribbons with turns

The line of `V'` and the middle leg of a picture of the ring stay apart from each other and from
themselves in the comparison with the ring column, and their velocities do not become depthwise.
So all the ribbons stay apart.

## Main results

* `DefectTQFT.FRS.IsRingPicture.apart`: the ribbons stay apart.
* `DefectTQFT.FRS.IsRingPicture.steep`: the velocities do not become depthwise.
-/

open Set Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- A function with positive slopes on an interval increases there. -/
theorem strictMonoOn_of_slope {f : ℝ → ℝ} {a b : ℝ} (h : ∀ s ∈ Icc a b, 0 < deriv f s) :
    StrictMonoOn f (Icc a b) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun s hs => (differentiableAt_of_deriv_ne_zero (h s hs).ne').continuousAt.continuousWithinAt)
    fun s hs => h s (interior_subset hs)

/-- A function with negative slopes on an interval decreases there. -/
theorem strictAntiOn_of_slope {f : ℝ → ℝ} {a b : ℝ} (h : ∀ s ∈ Icc a b, deriv f s < 0) :
    StrictAntiOn f (Icc a b) :=
  strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s hs => (differentiableAt_of_deriv_ne_zero (h s hs).ne).continuousAt.continuousWithinAt)
    fun s hs => h s (interior_subset hs)

/-- Between two times on different sides of a turn a falling function falls strictly. -/
theorem lt_of_turn {p : ℝ → ℝ} {a e s t : ℝ} (ha : AntitoneOn p (Icc 0 1))
    (hp : StrictAntiOn p (Icc a e)) (h0 : 0 ≤ a) (hae : a < e) (h1 : e ≤ 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) (hse : s < e) (hat : a < t) :
    p t < p s := by
  have hlt : max s a < min t e := lt_min (max_lt hst hat) (max_lt hse hae)
  have m1 : max s a ∈ Icc a e := ⟨le_max_right _ _, max_le hse.le hae.le⟩
  have m2 : min t e ∈ Icc a e := ⟨le_min hat.le hae.le, min_le_right _ _⟩
  calc p t ≤ p (min t e) :=
        ha ⟨h0.trans m2.1, m2.2.trans h1⟩ ht (min_le_left _ _)
    _ < p (max s a) := hp m1 m2 hlt
    _ ≤ p s := ha hs ⟨h0.trans m1.1, m1.2.trans h1⟩ (le_max_left _ _)

/-- The place of the line of `V'` falls across its turn. -/
theorem ringX_core_lt {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t)
    (hs' : s < 7 / 8) (ht' : 4 / 5 < t) : ringX 1 t < ringX 1 s := by
  obtain ⟨et, -⟩ : ringX 1 t = 5 / 2 - smoothStep (13 / 20) (19 / 20) t ∧ True :=
    ⟨(place_top (show (13 / 20 : ℝ) ≤ t by linarith) ht.2), trivial⟩
  have h : StrictMonoOn (smoothStep (13 / 20) (19 / 20)) (Icc (13 / 20) (19 / 20)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (contDiff_smoothStep _ _).continuous.continuousOn
      fun x hx => deriv_smoothStep_pos (by norm_num) (by rwa [interior_Icc] at hx)
  have key : smoothStep (13 / 20) (19 / 20) s < smoothStep (13 / 20) (19 / 20) t := by
    rcases lt_or_ge s (13 / 20) with h' | h'
    · exact smoothStep_lt (c := 3 / 4) (by norm_num) (by norm_num) (by linarith) (by linarith)
    · calc smoothStep (13 / 20) (19 / 20) s < smoothStep (13 / 20) (19 / 20) (min t (19 / 20)) :=
            h ⟨h', by linarith⟩ ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩
              (lt_min hst (by linarith))
        _ ≤ _ := monotone_smoothStep (by norm_num) (min_le_left _ _)
  rcases core_cases hs with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · linarith [smoothStep_nonneg (13 / 20) (19 / 20) t]
  · linarith [e.1, smoothStep_nonneg (13 / 20) (19 / 20) t]
  · linarith

/-- The place of the middle leg falls across its turn. -/
theorem ringX_middle_lt {s t : ℝ} (hst : s < t) (hs : s < 13 / 19) (ht : 12 / 19 < t) :
    ringX 3 t < ringX 3 s := by
  obtain ⟨-, -, ys, -⟩ := ringColumnHeight_values s
  obtain ⟨-, -, yt, -⟩ := ringColumnHeight_values t
  simp only [ringX, ringColumnTurn_of_ne (show (3 : Fin 8) ≠ 1 by decide), sub_zero, ys, yt]
  show 7 / 2 - 3 / 2 * smoothStep (27 / 5) (33 / 5) (2 + 19 * t) -
      2 * smoothStep 14 15 (2 + 19 * t) <
    7 / 2 - 3 / 2 * smoothStep (27 / 5) (33 / 5) (2 + 19 * s) - 2 * smoothStep 14 15 (2 + 19 * s)
  have h1 := monotone_smoothStep (show (27 / 5 : ℝ) < 33 / 5 by norm_num)
    (show 2 + 19 * s ≤ 2 + 19 * t by linarith)
  obtain ⟨c, hc1, hc2⟩ := exists_between (max_lt_iff.2 ⟨lt_min (show 2 + 19 * s < 15 by linarith)
    (show 2 + 19 * s < 2 + 19 * t by linarith), lt_min (show (14 : ℝ) < 15 by norm_num)
      (show (14 : ℝ) < 2 + 19 * t by linarith)⟩)
  obtain ⟨c1, c2⟩ := max_lt_iff.1 hc1
  obtain ⟨c3, c4⟩ := lt_min_iff.1 hc2
  linarith [smoothStep_lt (show (14 : ℝ) < 15 by norm_num) ⟨c2, c3⟩ c1 c4.le]

namespace IsRingPicture

variable {γ : Fin 8 → ℝ → ℝ × ℝ × ℝ} {κ : Fin 5 → ℝ × ℝ → ℝ × ℝ × ℝ} {Q Z : Fin 5 → ℝ → ℝ}
  {P₀ M z₀ : ℝ} (h : IsRingPicture γ κ Q Z P₀ M z₀)
include h

/-- The line of `V'` at two times. -/
theorem apart_core_self {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s < t) :
    StageApart (γ 1 s) (ringColumnStrand 1 s) (γ 1 t) (ringColumnStrand 1 t) := by
  obtain ⟨hup, hturn, hdown⟩ := h.core_turn
  rcases le_or_gt t (4 / 5) with h1 | h1
  · refine apart_level (strictMonoOn_of_slope hup ⟨hs.1, by linarith⟩ ⟨ht.1, h1⟩ hst) ?_
    rw [ringColumnHeight_one, ringColumnHeight_one]
    nlinarith
  rcases le_or_gt (7 / 8) s with h2 | h2
  · refine (apart_level (strictAntiOn_of_slope hdown ⟨h2, hs.2⟩ ⟨by linarith, ht.2⟩ hst) ?_).symm
    rw [ringColumnHeight_one, ringColumnHeight_one]
    nlinarith
  exact (apart_side (lt_of_turn h.core_antitone.1 (strictAntiOn_of_slope hturn) (by norm_num)
    (by norm_num) (by norm_num) hs ht hst h2 h1) (ringX_core_lt hs ht hst h2 h1)).symm

/-- The middle leg at two times. -/
theorem apart_middle_self {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hst : s < t) :
    StageApart (γ 3 s) (ringColumnStrand 3 s) (γ 3 t) (ringColumnStrand 3 t) := by
  obtain ⟨hanti, a, e, ha, hae, he, hup, -, hstrict, hup'⟩ := h.middle_turn
  have hY := (ringColumnHeight_rising (show (3 : Fin 8) ≠ 1 by decide)).1 hst
  rcases le_or_gt t a with h1 | h1
  · exact apart_level (strictMonoOn_of_slope hup ⟨hs.1, by linarith⟩ ⟨ht.1, h1⟩ hst) hY
  rcases le_or_gt e s with h2 | h2
  · exact apart_level (strictMonoOn_of_slope hup' ⟨h2, hs.2⟩ ⟨by linarith, ht.2⟩ hst) hY
  exact (apart_side (lt_of_turn hanti hstrict (by linarith) hae (by linarith) hs ht hst h2 h1)
    (ringX_middle_lt hst (by linarith) (by linarith))).symm

/-- The line of `V'` and the middle leg. -/
theorem apart_core_middle {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    StageApart (γ 1 s) (ringColumnStrand 1 s) (γ 3 t) (ringColumnStrand 3 t) := by
  obtain ⟨hlow, hhigh, hmid⟩ := h.middle_below
  have hx := DefectTQFT.FRS.middle_mem t
  -- at the top of its turn the line of `V'` is at the place `2`
  have htop : ringX 1 s = 2 → s = 4 / 5 := fun e => by
    rcases core_cases hs with ⟨e', -⟩ | ⟨e', -⟩ | ⟨e', -⟩
    · linarith
    · linarith [e'.1]
    · rw [e', smoothStep] at e
      have e'' : Real.smoothTransition ((s - 13 / 20) / (19 / 20 - 13 / 20)) = 1 / 2 := by linarith
      rw [Real.smoothTransition_eq_half_iff, div_eq_iff (by norm_num)] at e''
      linarith
  by_cases hH : (γ 1 s).2.2 = (γ 3 t).2.2
  · have hne : ¬ (ringX 1 s = 2 ∧ ringColumnHeight 3 t ≤ 14) := fun ⟨e, hy⟩ => by
      have h2 := hhigh t ht hy
      rw [← htop e] at h2
      exact h2.ne' hH
    rcases h.core_middle s hs t ht hH with ⟨hp, h4, hy⟩ | ⟨hd, hy⟩ | ⟨hp, h5, hy⟩
    · refine (apart_side hp ?_).symm
      rcases core_cases hs with ⟨e, -⟩ | ⟨e, -, h', -⟩ | ⟨e, -, h'⟩
      · linarith [hx.2]
      · have := middle_place_lt (hy.resolve_left (by linarith [h'.1]))
        linarith [e.1]
      · have hX : ringX 1 s = 5 / 2 ∨ (2 ≤ ringX 1 s ∧ ringX 1 s < 5 / 2) := by
          have := monotone_smoothStep (show (13 / 20 : ℝ) < 19 / 20 by norm_num) h4
          rw [show smoothStep (13 / 20 : ℝ) (19 / 20) (4 / 5) = 1 / 2 by
            rw [smoothStep, show ((4 / 5 : ℝ) - 13 / 20) / (19 / 20 - 13 / 20) = 1 / 2 by norm_num,
              Real.smoothTransition_half]] at this
          rcases eq_or_lt_of_le (smoothStep_nonneg (13 / 20) (19 / 20) s) with h0 | h0
          · left; linarith
          · right; constructor <;> linarith
        rcases hX with e2 | ⟨e2, e3⟩
        · rw [e2]
          exact middle_place_lt (hy.resolve_left (by linarith))
        · rcases middle_cases t with ⟨-, -, h''⟩ | ⟨e', -, h''⟩ | ⟨e', -, h''⟩ | ⟨e', -, h''⟩ |
            ⟨e', -, h''⟩
          · have := hy.resolve_left (by linarith)
            linarith
          · -- it would be below the line of `V'`
            exfalso
            have h13 : 13 / 20 ≤ s := le_of_not_gt fun hn => by
              rw [e, smoothStep_of_le (by norm_num) hn.le] at e3
              linarith
            exact (hmid s ⟨by linarith, h4⟩ t ht h''.2.le).ne hH.symm
          · rcases eq_or_lt_of_le e2 with e4 | e4
            · exact absurd ⟨e4.symm, h''.2⟩ hne
            · linarith
          · linarith [smoothStep_nonneg 14 15 (ringColumnHeight 3 t),
              (smoothStep_mem_unit h'').1]
          · linarith
    · by_cases hX : ringX 1 s = ringX 3 t
      · rcases hy with hy | ⟨hlt, hy⟩
        · exfalso
          rcases core_cases hs with ⟨e, -⟩ | ⟨-, -, h', -⟩ | ⟨-, -, h'⟩
          · linarith [hx.2]
          · linarith [h'.1]
          · linarith
        · refine apart_front hlt ?_
          rcases core_cases hs with ⟨-, -, h', -⟩ | ⟨-, -, h', -⟩ | ⟨e, d, -⟩
          · linarith
          · linarith [h'.2]
          rcases middle_cases t with ⟨e', -⟩ | ⟨-, d', -⟩ | ⟨e', -, h'⟩ | ⟨-, d', -⟩ | ⟨e', -⟩
          · linarith [smoothStep_nonneg (13 / 20) (19 / 20) s]
          · linarith
          · exact absurd ⟨hX.trans e', h'.2⟩ hne
          · linarith
          · linarith [(core_mem hs).1]
      · exact apart_off hX (.inl hd)
    · refine apart_side hp ?_
      have hXs : ringX 1 s ≤ 37 / 20 := by
        have := monotone_smoothStep (show (13 / 20 : ℝ) < 19 / 20 by norm_num) h5
        have e5 : smoothStep (13 / 20) (19 / 20) (5 / 6) = Real.smoothTransition (11 / 18) := by
          rw [smoothStep]; norm_num
        have := Real.smoothTransition.monotone (show (3 / 5 : ℝ) ≤ 11 / 18 by norm_num)
        rw [show ringX 1 s = _ from place_top (show (13 / 20 : ℝ) ≤ s by linarith) hs.2]
        linarith [smoothTransition_bounds.2]
      linarith [middle_place_le hy]
  by_cases hX : ringX 1 s = ringX 3 t
  · by_cases hD : ringD 1 s = ringD 3 t
    · rcases core_cases hs with ⟨e, -⟩ | ⟨e, d, h', h4⟩ | ⟨e, d, h'⟩
      · linarith [hx.2]
      · -- both are moving: the lifts agree at one place only
        rcases middle_cases t with ⟨-, d', -⟩ | ⟨e', -, hm⟩ | ⟨-, d', -⟩ | ⟨e', -, -⟩ |
          ⟨-, d', -⟩
        · linarith
        · have hs' : s < 13 / 20 := by linarith
          simp only [ringX, ringD, ringColumnTurn_one,
            smoothStep_of_le (show (13 / 20 : ℝ) < 19 / 20 by norm_num) hs'.le,
            ringColumnTurn_of_ne (show (3 : Fin 8) ≠ 1 by decide), sub_zero] at hX hD
          simp only [ringIndex, RingRibbon.place, RingRibbon.depth, moveLift,
            smoothStep_of_le (show (14 : ℝ) < 15 by norm_num)
              (show ringColumnHeight 3 t ≤ 14 by linarith [hm.2])] at hX hD
          obtain ⟨k0, k1⟩ := smoothStep_mem_unit h'
          obtain ⟨g0, g1⟩ := smoothStep_mem_unit hm
          set k := smoothStep (37 / 5) (43 / 5) (ringColumnHeight 1 s)
          set g := smoothStep (27 / 5) (33 / 5) (ringColumnHeight 3 t)
          have hk : k = 3 / 4 ∧ g = 1 / 4 := by
            have : (k - g) * (1 - k - g) = 0 := by linarith
            rcases mul_eq_zero.1 this with h0 | h0 <;> constructor <;> linarith
          have h8 : 8 < ringColumnHeight 1 s := lt_of_not_ge fun hn => by
            have := monotone_smoothStep (show (37 / 5 : ℝ) < 43 / 5 by norm_num) hn
            rw [show smoothStep (37 / 5 : ℝ) (43 / 5) 8 = Real.smoothTransition (1 / 2) by
              rw [smoothStep]; norm_num, Real.smoothTransition_half] at this
            linarith [hk.1]
          have h58 : ringColumnHeight 3 t < 147 / 25 := lt_of_not_ge fun hn => by
            have := monotone_smoothStep (show (27 / 5 : ℝ) < 33 / 5 by norm_num) hn
            rw [show smoothStep (27 / 5 : ℝ) (33 / 5) (147 / 25) = Real.smoothTransition (2 / 5) by
              rw [smoothStep]; norm_num] at this
            have h2 : (1 / 4 : ℝ) < Real.smoothTransition (2 / 5) := by
              have hq : Real.smoothTransition (2 / 5) =
                  expNegInvGlue (2 / 5) / (expNegInvGlue (2 / 5) + expNegInvGlue (1 - 2 / 5)) :=
                rfl
              have e2 : expNegInvGlue (1 - 2 / 5 : ℝ) =
                  expNegInvGlue (2 / 5) * Real.exp (5 / 6) := by
                simp [expNegInvGlue, ← Real.exp_add]
                norm_num
              have h3 : Real.exp (5 / 6) < 3 := (Real.exp_le_exp.2 (by norm_num)).trans_lt
                Real.exp_one_lt_three
              have hp := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 2 / 5 by norm_num)
              rw [hq, e2, lt_div_iff₀ (by positivity)]
              nlinarith
            linarith [hk.2]
          have h5 : 1 / 5 ≤ s := by
            rw [ringColumnHeight_one] at h8
            nlinarith
          refine (apart_level (hlow s ⟨h5, h4.le⟩ t ht h58) ?_).symm
          linarith
        · linarith
        · linarith [e.1, smoothStep_nonneg 14 15 (ringColumnHeight 3 t)]
        · linarith
      · rcases middle_cases t with ⟨e', -⟩ | ⟨-, d', -⟩ | ⟨e', -, h''⟩ | ⟨-, d', -⟩ | ⟨e', -⟩
        · linarith [smoothStep_nonneg (13 / 20) (19 / 20) s]
        · linarith
        · obtain rfl := htop (hX.trans e')
          refine (apart_level (hhigh t ht h''.2) ?_).symm
          rw [ringColumnHeight_one]
          linarith [h''.2]
        · linarith
        · linarith [(core_mem hs).1]
    · exact apart_lift hD hH
  · exact apart_off hX (.inr hH)

/-- The velocities do not become depthwise. -/
theorem steep (hγ : ∀ r, ContDiff ℝ ∞ (γ r)) (r : Fin 8) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    StageSteep (deriv (γ r) s) (deriv (ringColumnStrand r) s) := by
  have hd := ((hγ r).differentiable (by simp) s).hasDerivAt
  have hd' := ((contDiff_ringColumnStrand r).differentiable (by simp) s).hasDerivAt
  have hp : deriv (fun t => (γ r t).2.1) s = (deriv (γ r) s).2.1 :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd).deriv
  have hz : deriv (fun t => (γ r t).2.2) s = (deriv (γ r) s).2.2 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd).deriv
  have hz' : (deriv (ringColumnStrand r) s).2.2 = deriv (ringColumnHeight r) s / 22 :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd').unique
        ((((contDiff_ringColumnHeight r).differentiable (by simp) s).hasDerivAt.add_const
          1).div_const 22)
  have hp' : (deriv (ringColumnStrand r) s).2.1 = deriv (ringX r) s / 10 := by
    have hX : ContDiff ℝ ∞ (ringX r) :=
      ((ringIndex r).contDiff_place.comp (contDiff_ringColumnHeight r)).sub
        (contDiff_ringColumnTurn r)
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hd').unique
        (((hX.differentiable (by simp) s).hasDerivAt.add_const (5 / 2)).div_const 10)
  by_cases h1 : r = 1
  · subst h1
    obtain ⟨hup, hturn, hdown⟩ := h.core_turn
    have hzone : ∀ t ∈ Ioo (13 / 20 : ℝ) (19 / 20), deriv (ringX 1) t < 0 := fun t htz => by
      have hev : ringX 1 =ᶠ[𝓝 t] fun u => 5 / 2 - smoothStep (13 / 20) (19 / 20) u := by
        filter_upwards [Ioo_mem_nhds htz.1 (show t < 1 by linarith [htz.2])] with u hu
        exact place_top hu.1.le hu.2.le
      rw [hev.deriv_eq, deriv_const_sub, neg_lt_zero]
      exact deriv_smoothStep_pos (by norm_num) htz
    rcases le_or_gt s (4 / 5) with a | a
    · have := hup s ⟨hs.1, a⟩
      rw [hz] at this
      refine ⟨.inl this.ne', ?_⟩
      rcases eq_or_lt_of_le a with rfl | a'
      · exact .inl (by rw [hp']; linarith [hzone (4 / 5) (by norm_num)])
      · exact .inr (mul_pos this (by rw [hz', deriv_height_core]; linarith))
    rcases le_or_gt (7 / 8) s with b | b
    · have := hdown s ⟨b, hs.2⟩
      rw [hz] at this
      exact ⟨.inl this.ne, .inr (mul_pos_of_neg_of_neg this
        (by rw [hz', deriv_height_core]; linarith))⟩
    have := hturn s ⟨a.le, b.le⟩
    rw [hp] at this
    have h2 := hzone s ⟨by linarith, by linarith⟩
    exact ⟨.inr (mul_pos_of_neg_of_neg this (by rw [hp']; linarith)), .inl (by rw [hp']; linarith)⟩
  have hY : 0 < (deriv (ringColumnStrand r) s).2.2 := by
    rw [hz']; linarith [(ringColumnHeight_rising h1).2 s]
  by_cases h3 : r = 3
  · subst h3
    obtain ⟨-, a, e, ha, hae, he, hup, hmid, -, hup'⟩ := h.middle_turn
    have up : 0 < deriv (fun t => (γ 3 t).2.2) s →
        StageSteep (deriv (γ 3) s) (deriv (ringColumnStrand 3) s) := fun hh =>
      ⟨.inl (hz ▸ hh.ne'), .inr (mul_pos (hz ▸ hh) hY)⟩
    rcases le_or_gt s a with c | c
    · exact up (hup s ⟨hs.1, c⟩)
    rcases le_or_gt e s with c' | c'
    · exact up (hup' s ⟨c', hs.2⟩)
    rcases hmid s ⟨c.le, c'.le⟩ with hh | hh
    · have hneg : deriv (ringX 3) s < 0 := by
        have hev : ringX 3 =ᶠ[𝓝 s] fun u => 2 - 2 * smoothStep 14 15 (2 + 19 * u) := by
          filter_upwards [Ioo_mem_nhds (show (12 / 19 : ℝ) < s by linarith)
            (show s < 13 / 19 by linarith)] with u hu
          rw [ringX, ringColumnTurn_of_ne (by decide), sub_zero, (ringColumnHeight_values u).2.2.1]
          show 7 / 2 - 3 / 2 * smoothStep (27 / 5) (33 / 5) (2 + 19 * u) -
            2 * smoothStep 14 15 (2 + 19 * u) = _
          rw [smoothStep_of_ge (show (27 / 5 : ℝ) < 33 / 5 by norm_num) (by linarith [hu.1])]
          ring
        have hd5 : HasDerivAt (fun u => 2 - 2 * smoothStep 14 15 (2 + 19 * u))
            (-(2 * (deriv (smoothStep 14 15) (2 + 19 * s) * (19 * 1)))) s :=
          ((HasDerivAt.comp s (((contDiff_smoothStep 14 15).differentiable (by simp) _).hasDerivAt)
            (((hasDerivAt_id s).const_mul 19).const_add 2)).const_mul 2).const_sub 2
        rw [hev.deriv_eq, hd5.deriv]
        have := deriv_smoothStep_pos (show (14 : ℝ) < 15 by norm_num)
          (show 2 + 19 * s ∈ Ioo (14 : ℝ) 15 from ⟨by linarith, by linarith⟩)
        linarith
      rw [hp] at hh
      exact ⟨.inr (mul_pos_of_neg_of_neg hh (by rw [hp']; linarith)),
        .inl (by rw [hp']; linarith)⟩
    · exact up hh
  have := h.rising r h1 h3 s hs
  exact ⟨.inl (hz ▸ this.ne'), .inr (mul_pos (hz ▸ this) hY)⟩

/-- **The ribbons stay apart.** -/
theorem apart (r r' : Fin 8) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hne : (r, s) ≠ (r', t)) :
    StageApart (γ r s) (ringColumnStrand r s) (γ r' t) (ringColumnStrand r' t) := by
  by_cases hrr : r = r'
  · subst hrr
    have hst : s ≠ t := fun e => hne (by rw [e])
    have key : ∀ {s t : ℝ}, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s < t →
        StageApart (γ r s) (ringColumnStrand r s) (γ r t) (ringColumnStrand r t) := by
      intro s t hs ht hlt
      by_cases h1 : r = 1
      · subst h1; exact h.apart_core_self hs ht hlt
      by_cases h3 : r = 3
      · subst h3; exact h.apart_middle_self hs ht hlt
      exact apart_level (h.strictMonoOn_height h1 h3 hs ht hlt) ((ringColumnHeight_rising h1).1 hlt)
    rcases lt_or_gt_of_ne hst with e | e
    exacts [key hs ht e, (key ht hs e).symm]
  have key : ∀ {r r' : Fin 8} {s t : ℝ}, r < r' → s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      StageApart (γ r s) (ringColumnStrand r s) (γ r' t) (ringColumnStrand r' t) := by
    intro r r' s t hlt hs ht
    have hcases : ∀ a b : Fin 8, a < b → a = 0 ∧ b = 1 ∨ a = 0 ∧ b = 3 ∨
        a = 0 ∧ b ∈ ([2, 4, 5, 6, 7] : List (Fin 8)) ∨ a = 1 ∧ b = 2 ∨ a = 1 ∧ b = 4 ∨
        a = 1 ∧ b ∈ ([5, 6, 7] : List (Fin 8)) ∨ a = 1 ∧ b = 3 ∨ a = 2 ∧ b = 3 ∨
        a = 3 ∧ b ∈ ([4, 5, 6, 7] : List (Fin 8)) ∨
        (a, b) ∈ ([(2, 4), (2, 5), (2, 6), (2, 7), (4, 5), (4, 6), (4, 7), (5, 6), (5, 7),
          (6, 7)] : List (Fin 8 × Fin 8)) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> revert hab <;> decide
    rcases hcases r r' hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, hb⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hb⟩ | hb
    · exact h.apart_line_core hs ht
    · exact h.apart_line_middle hs ht
    · exact h.apart_line_ring hb hs ht
    · exact h.apart_core_left hs ht
    · exact h.apart_core_right hs ht
    · exact h.apart_core_upper hb hs ht
    · exact h.apart_core_middle hs ht
    · exact (h.apart_middle_ring (by decide) ht hs).symm
    · exact h.apart_middle_ring (List.mem_cons_of_mem _ hb) hs ht
    · exact h.apart_ring hb hs ht
  rcases lt_or_gt_of_ne hrr with e | e
  exacts [key e hs ht, (key e ht hs).symm]

end IsRingPicture

end DefectTQFT.FRS

end
