/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.SmoothTransitionBound
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.ScreenShear

/-!
# Four shears along a line through the origin

Four screen shears alternately move the place across and the height, each in a range of depths far
inside that of the one before.  So along a line through the origin one shear acts at a time: the
ones before are linear there and the ones after do nothing.  In such a zone a point of the line
has a linear coordinate and the other is linear plus a faded saturation; it turns once exactly
when its slope changes sign, and two lines keep the order that they have at both ends of the zone.

## Main definitions

* `RibbonGraphB.ScreenShear.stage`, `staged`: the four shears and their composite.
* `RibbonGraphB.ScreenShear.state`: the images under the linear shears.
* `RibbonGraphB.ScreenShear.profile`: the moved coordinate in a zone.

## Main results

* `RibbonGraphB.ScreenShear.staged_zone`: one shear at a time.
* `RibbonGraphB.ScreenShear.exists_profile_turn`: one turn.
* `RibbonGraphB.ScreenShear.profile_lt`: the order of two lines.
* `RibbonGraphB.ScreenShear.eventually_zones`: with a large ratio the zones cover a line.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace RibbonGraphB.ScreenShear

variable (g : ℕ → ℝ × ℝ) (P ξ : ℝ)

/-- The shear of a stage, its ranges in the ratio `P ^ 2` inside those of the one before. -/
def stage (i : ℕ) : ScreenShear where
  up := i % 2 == 1
  form := g i
  width := ξ / P ^ (4 * i + 2)
  reach := ξ / P ^ (4 * i)

/-- The first `k` shears, one after another. -/
def stagedUpTo (r : ℝ) : ℕ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ
  | 0, v => v
  | k + 1, v => (stage g P ξ k).move r (stagedUpTo r k v)

/-- **The four shears.** -/
def staged (r : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  stagedUpTo g P ξ r 4

/-- The screen coordinate that the stage `i` keeps. -/
def kept (i : ℕ) (v : ℝ × ℝ × ℝ) : ℝ :=
  bif i % 2 == 1 then v.2.1 else v.2.2

/-- The screen coordinate that the stage `i` moves. -/
def moved (i : ℕ) (v : ℝ × ℝ × ℝ) : ℝ :=
  bif i % 2 == 1 then v.2.2 else v.2.1

/-- The point with given coordinates at the stage `i`. -/
def screenPoint (i : ℕ) (x o m : ℝ) : ℝ × ℝ × ℝ :=
  bif i % 2 == 1 then (x, o, m) else (x, m, o)

/-- The images under the first linear shears. -/
def state (v : ℝ × ℝ × ℝ) : ℕ → ℝ × ℝ × ℝ
  | 0 => v
  | i + 1 => screenPoint i v.1 (kept i (state v i))
      (moved i (state v i) + ((g i).1 * v.1 + (g i).2 * kept i (state v i)))

/-- What the linear shear `i` adds to a point. -/
def gain (v : ℝ × ℝ × ℝ) (i : ℕ) : ℝ :=
  (g i).1 * v.1 + (g i).2 * kept i (state g v i)

/-- The moved coordinate in a zone along a line: slopes `a` before and `a + b` at the origin. -/
def profile (η ξ x a b s : ℝ) : ℝ :=
  a * s + fade ξ (x * s) * Real.smoothSaturation η (b * s)

variable {g P ξ} {v : ℝ × ℝ × ℝ} {i : ℕ} {s : ℝ}

theorem stagedUpTo_fst (r : ℝ) : ∀ (k : ℕ) (w : ℝ × ℝ × ℝ), (stagedUpTo g P ξ r k w).1 = w.1
  | 0, _ => rfl
  | k + 1, w => by rw [stagedUpTo, move_fst, stagedUpTo_fst r k w]

theorem stagedUpTo_zero : ∀ (k : ℕ) (w : ℝ × ℝ × ℝ), stagedUpTo g P ξ 0 k w = w
  | 0, _ => rfl
  | k + 1, w => by rw [stagedUpTo, move_zero, stagedUpTo_zero k w]

theorem contDiff_stagedUpTo : ∀ k : ℕ,
    ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => stagedUpTo g P ξ p.1 k p.2
  | 0 => contDiff_snd
  | k + 1 => ((stage g P ξ k).contDiff_move.comp
      (f := fun p : ℝ × ℝ × ℝ × ℝ => (p.1, stagedUpTo g P ξ p.1 k p.2))
      (contDiff_fst.prodMk (contDiff_stagedUpTo k)) :)

theorem stagedUpTo_injective (r : ℝ) : ∀ k : ℕ, Function.Injective (stagedUpTo g P ξ r k)
  | 0 => Function.injective_id
  | k + 1 => ((Function.LeftInverse.injective (fun w => move_neg_move _ r w)).comp
      (stagedUpTo_injective r k) :)

theorem bijective_fderiv_stagedUpTo (r : ℝ) : ∀ (k : ℕ) (w : ℝ × ℝ × ℝ),
    Function.Bijective (fderiv ℝ (stagedUpTo g P ξ r k) w)
  | 0, w => by
    show Function.Bijective (fderiv ℝ (fun u => u) w)
    rw [fderiv_fun_id]
    exact Function.bijective_id
  | k + 1, w => by
    have hd : Differentiable ℝ (stagedUpTo g P ξ r k) :=
      ((contDiff_stagedUpTo k).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
    show Function.Bijective (fderiv ℝ (fun u => (stage g P ξ k).move r (stagedUpTo g P ξ r k u)) w)
    rw [fderiv_fun_comp w (((stage g P ξ k).contDiff_move_apply r).differentiable (by simp) _)
      (hd w)]
    exact (bijective_fderiv_move _ r _).comp (bijective_fderiv_stagedUpTo r k w)

theorem state_fst : ∀ i, (state g v i).1 = v.1
  | 0 => rfl
  | i + 1 => by
    rw [state, screenPoint]
    cases i % 2 == 1 <;> rfl

theorem screenPoint_smul (x o m : ℝ) :
    screenPoint i (s * x) (s * o) (s * m) = s • screenPoint i x o m := by
  unfold screenPoint
  cases i % 2 == 1 <;> simp

/-- A shear on a scaled state. -/
theorem move_smul_state (r : ℝ) : (stage g P ξ i).move r (s • state g v i) =
    screenPoint i (s * v.1) (s * kept i (state g v i)) (s * moved i (state g v i) +
      r * (stage g P ξ i).way (s * v.1) (s * kept i (state g v i))) := by
  unfold move screenPoint kept moved stage
  rw [← state_fst (g := g) (v := v) i]
  cases i % 2 == 1 <;> simp

theorem width_pos (hP : 0 < P) (hξ : 0 < ξ) (i : ℕ) : 0 < (stage g P ξ i).width :=
  div_pos hξ (pow_pos hP _)

theorem reach_pos (hP : 0 < P) (hξ : 0 < ξ) (i : ℕ) : 0 < (stage g P ξ i).reach :=
  div_pos hξ (pow_pos hP _)

theorem reach_eq (hP : 0 < P) (i : ℕ) :
    (stage g P ξ i).reach = P ^ 2 * (stage g P ξ i).width := by
  simp only [stage, pow_add]
  field_simp

theorem width_eq (hP : 0 < P) (i : ℕ) :
    (stage g P ξ i).width = P ^ 2 * (stage g P ξ (i + 1)).reach := by
  simp only [stage, show 4 * (i + 1) = 4 * i + 2 + 2 by ring, pow_add]
  field_simp

/-- The first `i` shears are linear where their forms are small. -/
theorem stagedUpTo_of_small (hP : 0 < P) (hξ : 0 < ξ)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width) :
    stagedUpTo g P ξ 1 i (s • v) = s • state g v i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [stagedUpTo, ih (fun j hj => hx j (hj.trans i.lt_succ_self))
      (fun j hj => hg j (hj.trans i.lt_succ_self)), move_smul_state,
      way_of_small _ (width_pos hP hξ i) (reach_pos hP hξ i) (hx i i.lt_succ_self), state,
      ← screenPoint_smul]
    · congr 1
      simp only [stage, one_mul]
      ring
    · refine le_of_eq_of_le (congrArg abs ?_) (hg i i.lt_succ_self)
      simp only [gain, stage]
      ring

/-- **One shear at a time.** -/
theorem staged_zone (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|) :
    staged g P ξ 1 (s • v) = screenPoint i (s * v.1) (s * kept i (state g v i))
      (profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (moved i (state g v i))
        (gain g v i) s) := by
  have hfix : ∀ k, i + 1 + k ≤ 4 →
      stagedUpTo g P ξ 1 (i + 1 + k) (s • v) = stagedUpTo g P ξ 1 (i + 1) (s • v) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [show i + 1 + (k + 1) = i + 1 + k + 1 from rfl, stagedUpTo, move_of_reach _
        (reach_pos hP hξ _) ?_, ih (by omega)]
      rw [stagedUpTo_fst, Prod.smul_fst, smul_eq_mul]
      exact hfar _ (by omega) (by omega)
  rw [staged, show 4 = i + 1 + (3 - i) by omega, hfix _ (by omega), stagedUpTo,
    stagedUpTo_of_small hP hξ hx hg, move_smul_state]
  congr 1
  simp only [way, profile, gain, stage, one_mul]
  ring_nf

/-- **Inside all the ranges the shears are linear.** -/
theorem staged_core (hP : 0 < P) (hξ : 0 < ξ)
    (hx : ∀ j < 4, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < 4, |s * gain g v j| ≤ (stage g P ξ j).width) :
    staged g P ξ 1 (s • v) = s • state g v 4 :=
  stagedUpTo_of_small hP hξ hx hg

/-- **Outside all the ranges nothing moves.** -/
theorem staged_of_reach (hP : 0 < P) (hξ : 0 < ξ) {w : ℝ × ℝ × ℝ}
    (h : ∀ j < 4, 2 * (stage g P ξ j).reach ≤ |w.1|) (r : ℝ) : staged g P ξ r w = w := by
  suffices ∀ k ≤ 4, stagedUpTo g P ξ r k w = w from this 4 le_rfl
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro hk
    rw [stagedUpTo, ih (by omega), move_of_reach _ (reach_pos hP hξ _) (h k (by omega))]

/-! ### The profile -/

theorem deriv_fade_le {ξ : ℝ} (hξ : 0 < ξ) (u : ℝ) : |deriv (fade ξ) u| ≤ 30 / ξ := by
  by_cases hu : |u| ≤ 2 * ξ
  · have hin : HasDerivAt (fun y : ℝ => (y ^ 2 / ξ ^ 2 - 1) / 3) (2 * u / ξ ^ 2 / 3) u := by
      simpa using ((((hasDerivAt_id u).pow 2).div_const (ξ ^ 2)).sub_const 1).div_const (3 : ℝ)
    have hf : HasDerivAt (fade ξ)
        (-(deriv Real.smoothTransition ((u ^ 2 / ξ ^ 2 - 1) / 3) * (2 * u / ξ ^ 2 / 3))) u := by
      have h := ((((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp)
        _).hasDerivAt.comp u hin).const_sub 1)
      exact h
    have h22 : |deriv Real.smoothTransition ((u ^ 2 / ξ ^ 2 - 1) / 3)| ≤ 22 := by
      rw [abs_of_nonneg (Real.smoothTransition.monotone.deriv_nonneg)]
      exact Real.smoothTransition.deriv_le _
    have hrest : |2 * u / ξ ^ 2 / 3| ≤ 4 / (3 * ξ) := by
      rw [abs_div, abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hξ),
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (by norm_num : (0 : ℝ) < 3),
        div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg ξ)]
    rw [hf.deriv, abs_neg, abs_mul]
    refine (mul_le_mul h22 hrest (abs_nonneg _) (by norm_num)).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hξ]
    linarith
  · rw [not_le] at hu
    have : fade ξ =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
      (continuous_abs.continuousAt.eventually (lt_mem_nhds hu)).mono fun y hy =>
        fade_eq_zero hξ hy.le
    rw [this.deriv_eq, deriv_const, abs_zero]
    positivity

theorem hasDerivAt_profile {η ξ : ℝ} (x a b s : ℝ) : HasDerivAt (profile η ξ x a b)
    (a + deriv (fade ξ) (x * s) * x * Real.smoothSaturation η (b * s) +
      fade ξ (x * s) * (b * Real.saturationSlope η (b * s))) s := by
  have h₁ : HasDerivAt (fun y => fade ξ (x * y)) (deriv (fade ξ) (x * s) * x) s :=
    ((((contDiff_fade ξ).differentiable (by simp) _).hasDerivAt).comp s
      ((hasDerivAt_id s).const_mul x)).congr_deriv (by simp)
  have h₂ : HasDerivAt (fun y => Real.smoothSaturation η (b * y))
      (b * Real.saturationSlope η (b * s)) s :=
    ((Real.smoothSaturation.hasDerivAt η (b * s)).comp s
      ((hasDerivAt_id s).const_mul b)).congr_deriv (by simp [mul_comm])
  exact (((hasDerivAt_id s).const_mul a).add (h₁.mul h₂)).congr_deriv (by simp; ring)

/-- The conditions on a leg in a zone: where the fading starts the saturation is complete, and the
fading is slow. -/
structure IsZoned (η ξ x a b : ℝ) : Prop where
  width_pos : 0 < η
  reach_pos : 0 < ξ
  saturated : b = 0 ∨ 3 * η * |x| < ξ * |b|
  slow : 60 * η * |x| < ξ * |a|

variable {η x a b : ℝ} {ξ' : ℝ}

/-- Where it is faded a zone is saturated. -/
theorem IsZoned.saturated_of_lt (h : IsZoned η ξ' x a b) (hs : ξ' < |x * s|) :
    b = 0 ∨ 3 * η < |b * s| := by
  refine h.saturated.imp_right fun hb => ?_
  rw [abs_mul] at hs ⊢
  by_contra hle
  rw [not_lt] at hle
  have := mul_le_mul_of_nonneg_right hle (abs_nonneg x)
  have := mul_le_mul_of_nonneg_left hs.le (abs_nonneg b)
  linarith

/-- **Where it is faded the slope is that before.** -/
theorem IsZoned.mul_deriv_pos_of_lt (h : IsZoned η ξ' x a b) (hs : ξ' < |x * s|) :
    0 < a * deriv (profile η ξ' x a b) s := by
  rw [(hasDerivAt_profile x a b s).deriv]
  have hz : fade ξ' (x * s) * (b * Real.saturationSlope η (b * s)) = 0 := by
    rcases h.saturated_of_lt hs with rfl | hb
    · simp
    · rw [Real.smoothSaturation.slope_eq_zero h.width_pos hb.le]
      simp
  rw [hz, add_zero]
  have hsmall : |deriv (fade ξ') (x * s) * x * Real.smoothSaturation η (b * s)| < |a| := by
    rw [abs_mul, abs_mul]
    refine lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_right
      (deriv_fade_le h.reach_pos _) (abs_nonneg x))
      (Real.smoothSaturation.abs_le h.width_pos _) (abs_nonneg _)
      (mul_nonneg (div_nonneg (by norm_num) h.reach_pos.le) (abs_nonneg x))) ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ h.reach_pos]
    linarith [h.slow]
  set e := deriv (fade ξ') (x * s) * x * Real.smoothSaturation η (b * s)
  rcases lt_trichotomy a 0 with ha | ha | ha
  · rw [abs_of_neg ha] at hsmall
    exact mul_pos_of_neg_of_neg ha (by linarith [(abs_lt.1 hsmall).2])
  · rw [ha, abs_zero] at hsmall
    exact absurd hsmall (abs_nonneg e).not_gt
  · rw [abs_of_pos ha] at hsmall
    exact mul_pos ha (by linarith [(abs_lt.1 hsmall).1])

/-- Before the fading the profile is a line plus a saturation. -/
theorem profile_of_le (hξ : 0 < ξ') (hs : |x * s| ≤ ξ') :
    profile η ξ' x a b s = a * s + Real.smoothSaturation η (b * s) := by
  rw [profile, fade_eq_one hξ hs, one_mul]

theorem deriv_profile_of_le (hξ : 0 < ξ') (hs : |x * s| ≤ ξ') :
    deriv (profile η ξ' x a b) s = a + b * Real.saturationSlope η (b * s) := by
  have hd : deriv (fade ξ') (x * s) = 0 := by
    refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [fade_eq_one hξ hs]
    exact (fade_mem ξ' y).2
  rw [(hasDerivAt_profile x a b s).deriv, fade_eq_one hξ hs, hd]
  simp

/-- **No turn** when the slopes before and after have one sign. -/
theorem IsZoned.mul_deriv_pos (h : IsZoned η ξ' x a b) (hab : 0 < a * (a + b)) (s : ℝ) :
    0 < a * deriv (profile η ξ' x a b) s := by
  rcases le_or_gt |x * s| ξ' with hs | hs
  · rw [deriv_profile_of_le h.reach_pos hs]
    obtain ⟨h₀, h₁⟩ := Real.smoothSaturation.slope_mem η (b * s)
    set q := Real.saturationSlope η (b * s)
    rcases eq_or_lt_of_le h₁ with hq | hq
    · rw [hq, mul_one]
      exact hab
    · rw [show a * (a + b * q) = (1 - q) * (a * a) + q * (a * (a + b)) by ring]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hq)
        (mul_self_pos.2 fun ha => by simp [ha] at hab)) (mul_nonneg h₀ hab.le)
  · exact h.mul_deriv_pos_of_lt hs

/-- **One turn**, without degeneracy, when they have opposite signs. -/
theorem exists_profile_turn (h : IsZoned η ξ' x a b) (hab : a * (a + b) < 0) :
    ∃ s₀ : ℝ, s₀ * |b| ∈ Ioo η (3 * η) ∧ deriv (profile η ξ' x a b) s₀ = 0 ∧
      iteratedDeriv 2 (profile η ξ' x a b) s₀ ≠ 0 ∧
      (∀ s, 0 ≤ s → s < s₀ → 0 < (a + b) * deriv (profile η ξ' x a b) s) ∧
      ∀ s, s₀ < s → 0 < a * deriv (profile η ξ' x a b) s := by
  obtain ⟨s₀, hm, he, h2, hbef, haft⟩ := Real.smoothSaturation.exists_turn h.width_pos hab
  have hb : b ≠ 0 := fun hb => by
    rw [hb, add_zero] at hab
    exact (mul_self_nonneg a).not_gt hab
  have hs₀ : 0 < s₀ := pos_of_mul_pos_left (h.width_pos.trans hm.1) (abs_nonneg b)
  have hin : |x * s₀| < ξ' := by
    have h3 := (h.saturated.resolve_left hb)
    rw [abs_mul, abs_of_pos hs₀]
    have := mul_le_mul_of_nonneg_left hm.2.le (abs_nonneg x)
    nlinarith [abs_pos.2 hb]
  have hev : profile η ξ' x a b =ᶠ[𝓝 s₀] fun s => a * s + Real.smoothSaturation η (b * s) :=
    ((continuous_const.mul continuous_id).abs.continuousAt.eventually
      (gt_mem_nhds hin)).mono fun s hs => profile_of_le h.reach_pos (le_of_lt hs)
  refine ⟨s₀, hm, (deriv_profile_of_le h.reach_pos hin.le).trans he, ?_, fun s h₀ hs => ?_,
    fun s hs => ?_⟩
  · rwa [hev.iteratedDeriv_eq 2]
  · rw [deriv_profile_of_le h.reach_pos]
    · exact hbef s h₀ hs
    · refine le_trans ?_ hin.le
      rw [abs_mul, abs_mul, abs_of_nonneg h₀, abs_of_pos hs₀]
      exact mul_le_mul_of_nonneg_left hs.le (abs_nonneg x)
  · rcases le_or_gt |x * s| ξ' with hx | hx
    · rw [deriv_profile_of_le h.reach_pos hx]
      exact haft s hs
    · exact h.mul_deriv_pos_of_lt hx

/-- **Two lines keep the order** that they have at both ends, compared at one value of the kept
coordinate `u * o = u' * o'`. -/
theorem profile_lt {x' a' b' o o' u u' : ℝ} (h : IsZoned η ξ' x a b)
    (h' : IsZoned η ξ' x' a' b') (ho : 0 < o) (ho' : 0 < o') (hu : 0 < u)
    (hsame : u * o = u' * o') (h₀ : a / o < a' / o') (h₁ : (a + b) / o < (a' + b') / o')
    (hwide : 4 * η * max |x / o| |x' / o'| < ξ' * (a' / o' - a / o)) :
    profile η ξ' x a b u < profile η ξ' x' a' b' u' := by
  set t := u * o with ht
  have htp : 0 < t := mul_pos hu ho
  have eu : u = t / o := by rw [ht, mul_div_cancel_right₀ _ ho.ne']
  have eu' : u' = t / o' := by rw [hsame, mul_div_cancel_right₀ _ ho'.ne']
  have e : ∀ (c c' : ℝ), c * (t / c') = c / c' * t := fun c c' => by ring
  by_cases hfade : |x * u| ≤ ξ' ∧ |x' * u'| ≤ ξ'
  · rw [profile_of_le h.reach_pos hfade.1, profile_of_le h'.reach_pos hfade.2, eu, eu',
      e a, e b, e a', e b']
    exact Real.smoothSaturation.line_lt h₀ (by rwa [← add_div, ← add_div]) η htp
  · have hbig : ξ' < max |x / o| |x' / o'| * t := by
      rw [not_and_or, not_le, not_le] at hfade
      rcases hfade with hf | hf
      · rw [eu, e x, abs_mul, abs_of_pos htp] at hf
        exact hf.trans_le (mul_le_mul_of_nonneg_right (le_max_left _ _) htp.le)
      · rw [eu', e x', abs_mul, abs_of_pos htp] at hf
        exact hf.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) htp.le)
    have hd : 4 * η < (a' / o' - a / o) * t := by
      have h₁ := mul_lt_mul_of_pos_left hbig (sub_pos.2 h₀)
      have h₂ : (0 : ℝ) ≤ max |x / o| |x' / o'| := (abs_nonneg _).trans (le_max_left _ _)
      nlinarith [h.width_pos]
    have hsat : ∀ (c : ℝ) (r : ℝ), |fade ξ' c * Real.smoothSaturation η r| ≤ 2 * η := fun c r => by
      rw [abs_mul, abs_of_nonneg (fade_mem _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (fade_mem _ _).2).trans
        (Real.smoothSaturation.abs_le h.width_pos _)
    have h₂ := abs_le.1 (hsat (x * u) (b * u))
    have h₃ := abs_le.1 (hsat (x' * u') (b' * u'))
    have ea : a * u = a / o * t := by rw [eu, e a]
    have ea' : a' * u' = a' / o' * t := by rw [eu', e a']
    rw [profile, profile, ea, ea']
    linarith

/-! ### A large ratio -/

/-- The shifts by the gains are those of the states. -/
theorem moved_state_succ (i : ℕ) :
    moved i (state g v (i + 1)) = moved i (state g v i) + gain g v i ∧
      kept i (state g v (i + 1)) = kept i (state g v i) := by
  simp only [state, gain, moved, kept, screenPoint]
  cases i % 2 == 1 <;> simp

/-- With a large ratio the ranges along a line are apart, any factor `C` wider than the zones
meet: in a zone the stages before are linear and those after do nothing, and inside all the zones
all stages are linear. -/
theorem eventually_ranges (v : ℝ × ℝ × ℝ) (hv : v.1 ≠ 0)
    (ha : ∀ i < 4, moved i (state g v i) ≠ 0) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ →
      (∀ i < 4, IsZoned (stage g P ξ i).width (stage g P ξ i).reach v.1 (moved i (state g v i))
        (gain g v i)) ∧
      (∀ i < 4, ∀ s : ℝ, (stage g P ξ i).width / (C * P) ≤ |s * v.1| →
        (i = 0 ∨ |s * v.1| ≤ C * P * (stage g P ξ i).reach) →
        (∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach) ∧
          (∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width) ∧
          ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|) ∧
      (∀ s : ℝ, |s * v.1| ≤ C * (stage g P ξ 3).width / P →
        (∀ j < 4, |s * v.1| ≤ (stage g P ξ j).reach) ∧
          ∀ j < 4, |s * gain g v j| ≤ (stage g P ξ j).width) := by
  have hx : 0 < |v.1| := abs_pos.2 hv
  have hbig : ∀ c : ℝ, ∀ᶠ P : ℝ in atTop, c ≤ P := fun c => eventually_ge_atTop c
  have hgain : ∀ᶠ P : ℝ in atTop, ∀ j ∈ Finset.range 4, C * |gain g v j| / |v.1| + C < P ∧
      60 * |v.1| < P * |moved j (state g v j)| ∧
      (gain g v j = 0 ∨ 3 * |v.1| < P * |gain g v j|) ∧ 2 * C + 1 < P :=
    (Finset.eventually_all _).2 fun j hj => by
      have h₁ := eventually_gt_atTop (C * |gain g v j| / |v.1| + C)
      have h₂ := eventually_gt_atTop (60 * |v.1| / |moved j (state g v j)|)
      have h₃ := eventually_gt_atTop (3 * |v.1| / |gain g v j|)
      filter_upwards [h₁, h₂, h₃, eventually_gt_atTop (2 * C + 1)] with P p₁ p₂ p₃ p₄
      refine ⟨p₁, (div_lt_iff₀ (abs_pos.2 (ha j (Finset.mem_range.1 hj)))).1 p₂, ?_, p₄⟩
      rcases eq_or_ne (gain g v j) 0 with h | h
      · exact Or.inl h
      · exact Or.inr ((div_lt_iff₀ (abs_pos.2 h)).1 p₃)
  filter_upwards [hgain] with P hP ξ hξ
  have hP₁ : 1 < P := by linarith [(hP 0 (by simp)).2.2.2]
  have hP₀ : 0 < P := zero_lt_one.trans hP₁
  have hw := fun i => width_pos (g := g) hP₀ hξ i
  have hr := fun i => reach_pos (g := g) hP₀ hξ i
  -- the ranges decrease
  have hdec : ∀ i j, i ≤ j → (stage g P ξ j).reach ≤ (stage g P ξ i).reach := fun i j h =>
    div_le_div_of_nonneg_left hξ.le (pow_pos hP₀ _) (pow_le_pow_right₀ hP₁.le (by omega))
  have hwdec : ∀ i j, i ≤ j → (stage g P ξ j).width ≤ (stage g P ξ i).width := fun i j h =>
    div_le_div_of_nonneg_left hξ.le (pow_pos hP₀ _) (pow_le_pow_right₀ hP₁.le (by omega))
  have hlin : ∀ j < 4, ∀ s : ℝ, |s * v.1| ≤ C * (stage g P ξ j).width / P →
      |s * v.1| ≤ (stage g P ξ j).reach ∧ |s * gain g v j| ≤ (stage g P ξ j).width := by
    intro j hj s hs
    obtain ⟨p₁, -, -, p₄⟩ := hP j (Finset.mem_range.2 hj)
    have hC₁ : C * (stage g P ξ j).width / P ≤ (stage g P ξ j).width := by
      rw [div_le_iff₀ hP₀, mul_comm C]
      exact mul_le_mul_of_nonneg_left (by linarith) (hw j).le
    refine ⟨hs.trans (hC₁.trans ?_), ?_⟩
    · rw [reach_eq hP₀]
      exact le_mul_of_one_le_left (hw j).le (one_le_pow₀ hP₁.le)
    · have e : |s * gain g v j| = |s * v.1| * (|gain g v j| / |v.1|) := by
        rw [abs_mul, abs_mul]
        field_simp
      rw [e]
      refine (mul_le_mul_of_nonneg_right hs (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ hP₀, show C * (stage g P ξ j).width *
        (|gain g v j| / |v.1|) = (stage g P ξ j).width * (C * |gain g v j| / |v.1|) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (hw j).le
  refine ⟨fun i hi => ?_, fun i hi s hlow hup => ?_, fun s hs => ?_⟩
  · obtain ⟨-, p₂, p₃, -⟩ := hP i (Finset.mem_range.2 hi)
    have hwi := hw i
    have hsq : P ≤ P ^ 2 := by nlinarith
    refine ⟨hwi, hr i, ?_, ?_⟩
    · refine p₃.imp_right fun h => ?_
      rw [reach_eq hP₀]
      have := mul_lt_mul_of_pos_left h hwi
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hwi.le)
        (abs_nonneg (gain g v i))
      linarith
    · rw [reach_eq hP₀]
      have := mul_lt_mul_of_pos_left p₂ hwi
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hwi.le)
        (abs_nonneg (moved i (state g v i)))
      linarith
  · have hsmall : ∀ j < i, |s * v.1| ≤ C * (stage g P ξ j).width / P := by
      intro j hj
      have h' := hup.resolve_left (by omega)
      obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
      refine h'.trans ?_
      have e : C * P * (stage g P ξ (m + 1)).reach = C * (stage g P ξ m).width / P := by
        rw [width_eq hP₀ m]
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hwdec j m (by omega)) hC.le)
        hP₀.le
    refine ⟨fun j hj => (hlin j (by omega) s (hsmall j hj)).1,
      fun j hj => (hlin j (by omega) s (hsmall j hj)).2, fun j hij hj => le_trans ?_ hlow⟩
    obtain ⟨-, -, -, p₄⟩ := hP j (Finset.mem_range.2 hj)
    have hr' := hdec (i + 1) j (by omega)
    rw [width_eq hP₀ i, le_div_iff₀ (mul_pos hC hP₀)]
    calc 2 * (stage g P ξ j).reach * (C * P)
        = (2 * C) * P * (stage g P ξ j).reach := by ring
      _ ≤ P * P * (stage g P ξ (i + 1)).reach :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hP₀.le) hr' (hr j).le
            (mul_nonneg hP₀.le hP₀.le)
      _ = P ^ 2 * (stage g P ξ (i + 1)).reach := by ring
  · refine ⟨fun j hj => (hlin j hj s ?_).1, fun j hj => (hlin j hj s ?_).2⟩ <;>
      exact hs.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hwdec j 3 (by omega)) hC.le) hP₀.le)

/-- **With a large ratio the zones cover a line**, any factor `C` wider than they meet: the
profile in each, linear inside them all, nothing outside. -/
theorem eventually_zones (v : ℝ × ℝ × ℝ) (hv : v.1 ≠ 0)
    (ha : ∀ i < 4, moved i (state g v i) ≠ 0) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ P in atTop, ∀ ξ : ℝ, 0 < ξ →
      (∀ i < 4, IsZoned (stage g P ξ i).width (stage g P ξ i).reach v.1 (moved i (state g v i))
        (gain g v i)) ∧
      (∀ i < 4, ∀ s : ℝ, (stage g P ξ i).width / (C * P) ≤ |s * v.1| →
        (i = 0 ∨ |s * v.1| ≤ C * P * (stage g P ξ i).reach) →
        staged g P ξ 1 (s • v) = screenPoint i (s * v.1) (s * kept i (state g v i))
          (profile (stage g P ξ i).width (stage g P ξ i).reach v.1 (moved i (state g v i))
            (gain g v i) s)) ∧
      (∀ s : ℝ, |s * v.1| ≤ C * (stage g P ξ 3).width / P →
        staged g P ξ 1 (s • v) = s • state g v 4) := by
  filter_upwards [eventually_ranges (g := g) v hv ha hC, eventually_gt_atTop (0 : ℝ)]
    with P hP hP₀ ξ hξ
  obtain ⟨h₁, h₂, h₃⟩ := hP ξ hξ
  exact ⟨h₁, fun i hi s hl hu => staged_zone hP₀ hξ hi (h₂ i hi s hl hu).1 (h₂ i hi s hl hu).2.1
    (h₂ i hi s hl hu).2.2, fun s hs => staged_core hP₀ hξ (h₃ s hs).1 (h₃ s hs).2⟩

end RibbonGraphB.ScreenShear

end
