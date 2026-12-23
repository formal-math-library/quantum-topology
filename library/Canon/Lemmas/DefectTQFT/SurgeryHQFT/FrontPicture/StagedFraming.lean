/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.FRS.Sketch.DepthFraming
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.StagedLeg

/-!
# A framing along a staged leg

A constant framing along a line through the origin is moved by the derivative of four staged
shears.  In a zone its place across the moved line has as imaginary part a mean of those before
and after the shear, by the weight of the saturation, less a term of the fading which is small.
Where it is zero the real part has a sign that depends on neither: it is that of the depth of the
framing less the multiple of the velocity that takes away the kept coordinate.  A linear map of
the screen with any shift of the depth by screen coordinates keeps this rule.

## Main definitions

* `RibbonGraphB.ScreenShear.keptSign`: the sign of the kept coordinate in the screen.
* `RibbonGraphB.ScreenShear.screenCross`, `RibbonGraphB.ScreenShear.depthCross`: the two minors.
* `RibbonGraphB.ScreenShear.weight`, `RibbonGraphB.ScreenShear.fading`: the two parts of a shear.

## Main results

* `RibbonGraphB.ScreenShear.fderiv_staged_zone`, `fderiv_staged_core`: the derivative.
* `RibbonGraphB.ScreenShear.im_depthCoord_zone`, `re_depthCoord_zone`: the two parts in a zone.
* `RibbonGraphB.ScreenShear.mul_im_depthCoord_pos`: no zero between two states of one sign.
* `DefectTQFT.FRS.re_depthCoord_screenMap_pos_iff`: changes of the screen.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

/-- A linear map of the screen with a shift of the depth by screen coordinates. -/
def screenMap (α : ℝ × ℝ) (p q : ℝ × ℝ) (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (w.1 + α.1 * w.2.1 + α.2 * w.2.2, p.1 * w.2.1 + p.2 * w.2.2, q.1 * w.2.1 + q.2 * w.2.2)

/-- The imaginary part changes by the determinant. -/
theorem im_depthCoord_screenMap (α p q : ℝ × ℝ) (T ν : ℝ × ℝ × ℝ) :
    (depthCoord (screenMap α p q T) (screenMap α p q ν)).im =
      (p.1 * q.2 - p.2 * q.1) * (depthCoord T ν).im := by
  simp only [im_depthCoord, screenMap]
  ring

/-- **Where the imaginary part is zero the sign of the real part does not change.** -/
theorem re_depthCoord_screenMap_pos_iff (α : ℝ × ℝ) {p q : ℝ × ℝ}
    (hdet : p.1 * q.2 - p.2 * q.1 ≠ 0) {T ν : ℝ × ℝ × ℝ} (hT : 0 < T.2.1 ^ 2 + T.2.2 ^ 2)
    (him : (depthCoord T ν).im = 0) :
    0 < (depthCoord (screenMap α p q T) (screenMap α p q ν)).re ↔ 0 < (depthCoord T ν).re := by
  set T' := screenMap α p q T
  have hT' : 0 < T'.2.1 ^ 2 + T'.2.2 ^ 2 := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h => hT.ne' ?_
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    simp only [T', screenMap, sq_eq_zero_iff] at h₁ h₂
    have e₁ : (p.1 * q.2 - p.2 * q.1) * T.2.1 = 0 := by linear_combination q.2 * h₁ - p.2 * h₂
    have e₂ : (p.1 * q.2 - p.2 * q.1) * T.2.2 = 0 := by linear_combination p.1 * h₂ - q.1 * h₁
    rw [(mul_eq_zero.1 e₁).resolve_left hdet, (mul_eq_zero.1 e₂).resolve_left hdet]
    ring
  have key : (depthCoord T' (screenMap α p q ν)).re * (T.2.1 ^ 2 + T.2.2 ^ 2) =
      (depthCoord T ν).re * (T'.2.1 ^ 2 + T'.2.2 ^ 2) := by
    rw [im_depthCoord] at him
    simp only [re_depthCoord, T', screenMap]
    set N := (p.1 * T.2.1 + p.2 * T.2.2) ^ 2 + (q.1 * T.2.1 + q.2 * T.2.2) ^ 2
    linear_combination (α.1 * T.2.2 * N - α.2 * T.2.1 * N -
      (T.1 + α.1 * T.2.1 + α.2 * T.2.2) * ((p.1 * T.2.1 + p.2 * T.2.2) * (p.1 * T.2.2 - p.2 * T.2.1)
        + (q.1 * T.2.1 + q.2 * T.2.2) * (q.1 * T.2.2 - q.2 * T.2.1))) * him
  rw [← mul_pos_iff_of_pos_right hT, key, mul_pos_iff_of_pos_right hT']

end DefectTQFT.FRS

namespace RibbonGraphB.ScreenShear

open DefectTQFT.FRS (depthCoord im_depthCoord re_depthCoord)

variable {g : ℕ → ℝ × ℝ} {P ξ : ℝ} {v f : ℝ × ℝ × ℝ} {i : ℕ} {s : ℝ}

/-- The sign of the coordinate that the stage `i` keeps: one for the place across. -/
def keptSign (i : ℕ) : ℝ :=
  bif i % 2 == 1 then 1 else -1

/-- The kept coordinate of the framing against the moved one of the velocity. -/
def screenCross (i : ℕ) (T ν : ℝ × ℝ × ℝ) : ℝ :=
  kept i ν * moved i T - kept i T * moved i ν

/-- The depth of the framing against the kept coordinate of the velocity. -/
def depthCross (i : ℕ) (T ν : ℝ × ℝ × ℝ) : ℝ :=
  kept i T * ν.1 - kept i ν * T.1

/-- The share of a shear that acts on the vectors at a point of its zone. -/
def weight (η ξ x b s : ℝ) : ℝ :=
  fade ξ (x * s) * Real.saturationSlope η (b * s)

/-- The change of a shear by the fading at a point of its zone, for each unit of depth. -/
def fading (η ξ x b s : ℝ) : ℝ :=
  deriv (fade ξ) (x * s) * Real.smoothSaturation η (b * s)

theorem abs_keptSign (i : ℕ) : |keptSign i| = 1 := by
  unfold keptSign
  cases i % 2 == 1 <;> simp

theorem weight_mem (η ξ x b s : ℝ) : weight η ξ x b s ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (fade_mem _ _).1 (Real.smoothSaturation.slope_mem _ _).1,
    mul_le_one₀ (fade_mem _ _).2 (Real.smoothSaturation.slope_mem _ _).1
      (Real.smoothSaturation.slope_mem _ _).2⟩

theorem abs_fading_le {η ξ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) (x b s : ℝ) :
    |fading η ξ x b s| ≤ 60 * η / ξ := by
  rw [fading, abs_mul]
  refine (mul_le_mul (deriv_fade_le hξ _) (Real.smoothSaturation.abs_le hη _) (abs_nonneg _)
    (div_nonneg (by norm_num) hξ.le)).trans_eq ?_
  ring

theorem fading_eq_zero {η ξ x b s : ℝ} (hξ : 0 < ξ) (h : |x * s| ≤ ξ) :
    fading η ξ x b s = 0 := by
  have hd : deriv (fade ξ) (x * s) = 0 := IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
    rw [fade_eq_one hξ h]
    exact (fade_mem ξ y).2)
  rw [fading, hd, zero_mul]

theorem weight_eq_zero_of_lt {η ξ' x a b : ℝ} (h : IsZoned η ξ' x a b) (hs : ξ' < |x * s|) :
    weight η ξ' x b s * b = 0 := by
  rcases h.saturated_of_lt hs with rfl | hb
  · rw [mul_zero]
  · rw [weight, Real.smoothSaturation.slope_eq_zero h.width_pos hb.le, mul_zero, zero_mul]

/-! ### Screen coordinates -/

@[simp] theorem screenPoint_fst (i : ℕ) (x o m : ℝ) : (screenPoint i x o m).1 = x := by
  unfold screenPoint
  cases i % 2 == 1 <;> rfl

@[simp] theorem kept_screenPoint (i : ℕ) (x o m : ℝ) : kept i (screenPoint i x o m) = o := by
  unfold kept screenPoint
  cases i % 2 == 1 <;> rfl

@[simp] theorem moved_screenPoint (i : ℕ) (x o m : ℝ) : moved i (screenPoint i x o m) = m := by
  unfold moved screenPoint
  cases i % 2 == 1 <;> rfl

theorem screenPoint_self (i : ℕ) (w : ℝ × ℝ × ℝ) :
    screenPoint i w.1 (kept i w) (moved i w) = w := by
  unfold screenPoint kept moved
  cases i % 2 == 1 <;> rfl

theorem kept_smul (i : ℕ) (s : ℝ) (w : ℝ × ℝ × ℝ) : kept i (s • w) = s * kept i w := by
  unfold kept
  cases i % 2 == 1 <;> rfl

/-- The imaginary part is the screen minor. -/
theorem im_depthCoord_eq (i : ℕ) (T ν : ℝ × ℝ × ℝ) :
    (depthCoord T ν).im = keptSign i * screenCross i T ν := by
  rw [im_depthCoord]
  simp only [keptSign, screenCross, kept, moved]
  cases i % 2 == 1 <;> simp <;> ring

/-- The real part is the depth minor up to a multiple of the imaginary one. -/
theorem kept_mul_re_depthCoord (i : ℕ) (T ν : ℝ × ℝ × ℝ) :
    kept i T * (depthCoord T ν).re =
      (T.2.1 ^ 2 + T.2.2 ^ 2) * depthCross i T ν + T.1 * moved i T * screenCross i T ν := by
  rw [re_depthCoord]
  simp only [depthCross, screenCross, kept, moved]
  cases i % 2 == 1 <;> simp <;> ring

/-- **Where the imaginary part is zero** the real part has the sign of
`ν.1 - kept ν / kept T * T.1`. -/
theorem re_depthCoord_pos_iff (i : ℕ) {T ν : ℝ × ℝ × ℝ} (hT : kept i T ≠ 0)
    (him : (depthCoord T ν).im = 0) :
    0 < (depthCoord T ν).re ↔ 0 < kept i T * depthCross i T ν := by
  rw [im_depthCoord_eq i] at him
  have hc : screenCross i T ν = 0 := (mul_eq_zero.1 him).resolve_left fun h => by
    simpa [h] using abs_keptSign i
  have e := kept_mul_re_depthCoord i T ν
  rw [hc, mul_zero, add_zero] at e
  have hpos : 0 < T.2.1 ^ 2 + T.2.2 ^ 2 := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne fun h => hT ?_
    obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h.symm
    rw [sq_eq_zero_iff] at h₁ h₂
    unfold kept
    cases i % 2 == 1 <;> simpa
  rw [← mul_pos_iff_of_pos_left (mul_self_pos.2 hT), mul_assoc, e,
    show kept i T * ((T.2.1 ^ 2 + T.2.2 ^ 2) * depthCross i T ν) =
      (T.2.1 ^ 2 + T.2.2 ^ 2) * (kept i T * depthCross i T ν) by ring,
    mul_pos_iff_of_pos_left hpos]

/-! ### The derivatives -/

/-- A stage in its screen coordinates. -/
theorem move_stage (r : ℝ) (w : ℝ × ℝ × ℝ) : (stage g P ξ i).move r w =
    screenPoint i w.1 (kept i w) (moved i w + r * (stage g P ξ i).way w.1 (kept i w)) := by
  rw [move, screenPoint, show (stage g P ξ i).up = (i % 2 == 1) from rfl]
  unfold kept moved
  cases i % 2 == 1 <;> simp only [cond_true, cond_false]

/-- **The derivative of a stage.** -/
theorem fderiv_stage_move (r : ℝ) (w h : ℝ × ℝ × ℝ) :
    fderiv ℝ ((stage g P ξ i).move r) w h = screenPoint i h.1 (kept i h) (moved i h +
      r * (deriv (fade (stage g P ξ i).reach) w.1 * h.1 *
          Real.smoothSaturation (stage g P ξ i).width ((g i).1 * w.1 + (g i).2 * kept i w) +
        fade (stage g P ξ i).reach w.1 *
          (Real.saturationSlope (stage g P ξ i).width ((g i).1 * w.1 + (g i).2 * kept i w) *
            ((g i).1 * h.1 + (g i).2 * kept i h)))) := by
  have hl : HasDerivAt (fun t : ℝ => w + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add w
  refine ((((stage g P ξ i).contDiff_move_apply r).differentiable (by simp)
    w).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique ?_
  show HasDerivAt (fun t : ℝ => (stage g P ξ i).move r (w + t • h)) _ 0
  simp only [move_stage]
  set η := (stage g P ξ i).width
  set ρ := (stage g P ξ i).reach
  have hk : ∀ t : ℝ, kept i (w + t • h) = kept i w + t * kept i h := fun t => by
    unfold kept
    cases i % 2 == 1 <;> simp
  have hm : ∀ t : ℝ, moved i (w + t • h) = moved i w + t * moved i h := fun t => by
    unfold moved
    cases i % 2 == 1 <;> simp
  have haff : ∀ a b : ℝ, HasDerivAt (fun t : ℝ => a + t * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have h₁ : HasDerivAt (fun t : ℝ => fade ρ (w.1 + t * h.1)) (deriv (fade ρ) w.1 * h.1) 0 :=
    ((contDiff_fade ρ).differentiable (by simp) w.1).hasDerivAt.comp_of_eq 0 (haff w.1 h.1)
      (by simp)
  have h₂ : HasDerivAt (fun t : ℝ => Real.smoothSaturation η
        ((g i).1 * (w.1 + t * h.1) + (g i).2 * (kept i w + t * kept i h)))
      (Real.saturationSlope η ((g i).1 * w.1 + (g i).2 * kept i w) *
        ((g i).1 * h.1 + (g i).2 * kept i h)) 0 :=
    (Real.smoothSaturation.hasDerivAt η _).comp_of_eq 0
      (((haff w.1 h.1).const_mul (g i).1).add ((haff (kept i w) (kept i h)).const_mul (g i).2))
      (by simp)
  have h₃ := (haff (moved i w) (moved i h)).add ((h₁.mul h₂).const_mul r)
  simp only [zero_mul, add_zero] at h₃
  have hsp : ∀ {a b c : ℝ → ℝ} {a' b' c' : ℝ}, HasDerivAt a a' 0 → HasDerivAt b b' 0 →
      HasDerivAt c c' 0 →
        HasDerivAt (fun t => screenPoint i (a t) (b t) (c t)) (screenPoint i a' b' c') 0 := by
    intro a b c a' b' c' ha hb hc
    unfold screenPoint
    cases i % 2 == 1
    · exact ha.prodMk (hc.prodMk hb)
    · exact ha.prodMk (hb.prodMk hc)
  simp only [way, Prod.fst_add, Prod.smul_fst, smul_eq_mul, hk, hm]
  exact hsp (haff w.1 h.1) (haff (kept i w) (kept i h)) h₃

theorem differentiable_stagedUpTo (r : ℝ) (k : ℕ) :
    Differentiable ℝ (stagedUpTo g P ξ r k) :=
  ((contDiff_stagedUpTo k).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

theorem fderiv_stagedUpTo_succ (r : ℝ) (k : ℕ) (w h : ℝ × ℝ × ℝ) :
    fderiv ℝ (stagedUpTo g P ξ r (k + 1)) w h =
      fderiv ℝ ((stage g P ξ k).move r) (stagedUpTo g P ξ r k w)
        (fderiv ℝ (stagedUpTo g P ξ r k) w h) := by
  show fderiv ℝ (fun u => (stage g P ξ k).move r (stagedUpTo g P ξ r k u)) w h = _
  rw [fderiv_fun_comp w (((stage g P ξ k).contDiff_move_apply r).differentiable (by simp) _)
    (differentiable_stagedUpTo r k w)]
  rfl

/-- The derivatives of linear stages are the linear shears. -/
theorem fderiv_stagedUpTo_of_small (hP : 0 < P) (hξ : 0 < ξ)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width) :
    fderiv ℝ (stagedUpTo g P ξ 1 i) (s • v) f = state g f i := by
  induction i with
  | zero =>
    show fderiv ℝ (fun u => u) (s • v) f = f
    rw [fderiv_fun_id, ContinuousLinearMap.id_apply]
  | succ i ih =>
    have hx' := fun j hj => hx j (Nat.lt_succ_of_lt hj)
    have hg' := fun j hj => hg j (Nat.lt_succ_of_lt hj)
    have hk : (g i).1 * (s • state g v i).1 + (g i).2 * kept i (s • state g v i) =
        s * gain g v i := by
      simp only [kept_smul, Prod.smul_fst, smul_eq_mul, state_fst, gain]
      ring
    have hr := reach_pos (g := g) hP hξ i
    have hxi : |(s • state g v i).1| ≤ (stage g P ξ i).reach := by
      simpa [state_fst] using hx i i.lt_succ_self
    have hd : deriv (fade (stage g P ξ i).reach) (s • state g v i).1 = 0 :=
      IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => by
        rw [fade_eq_one hr hxi]
        exact (fade_mem _ y).2)
    rw [fderiv_stagedUpTo_succ, ih hx' hg', stagedUpTo_of_small hP hξ hx' hg',
      fderiv_stage_move, hd, fade_eq_one hr hxi, hk,
      Real.smoothSaturation.slope_eq_one (width_pos hP hξ i) (hg i i.lt_succ_self),
      state, state_fst]
    simp

/-- **The derivative in a zone.** -/
theorem fderiv_staged_zone (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|) :
    fderiv ℝ (staged g P ξ 1) (s • v) f = screenPoint i f.1 (kept i (state g f i))
      (moved i (state g f i) +
        (fading (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s * f.1 +
          weight (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s * gain g f i)) := by
  have hfix : ∀ k, i + 1 + k ≤ 4 → fderiv ℝ (stagedUpTo g P ξ 1 (i + 1 + k)) (s • v) f =
      fderiv ℝ (stagedUpTo g P ξ 1 (i + 1)) (s • v) f := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      have hr := reach_pos (g := g) hP hξ (i + 1 + k)
      have hw : 2 * (stage g P ξ (i + 1 + k)).reach ≤
          |(stagedUpTo g P ξ 1 (i + 1 + k) (s • v)).1| := by
        rw [stagedUpTo_fst, Prod.smul_fst, smul_eq_mul]
        exact hfar _ (by omega) (by omega)
      have hd : deriv (fade (stage g P ξ (i + 1 + k)).reach)
          (stagedUpTo g P ξ 1 (i + 1 + k) (s • v)).1 = 0 :=
        IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
          rw [fade_eq_zero hr hw]
          exact (fade_mem _ y).1)
      rw [show i + 1 + (k + 1) = i + 1 + k + 1 from rfl, fderiv_stagedUpTo_succ,
        fderiv_stage_move, hd, fade_eq_zero hr hw, ← ih (by omega)]
      simp [screenPoint_self]
  rw [staged, show 4 = i + 1 + (3 - i) by omega, hfix _ (by omega), fderiv_stagedUpTo_succ,
    fderiv_stagedUpTo_of_small hP hξ hx hg, stagedUpTo_of_small hP hξ hx hg, fderiv_stage_move,
    state_fst, one_mul]
  have hk : (g i).1 * (s • state g v i).1 + (g i).2 * kept i (s • state g v i) =
      gain g v i * s := by
    simp only [kept_smul, Prod.smul_fst, smul_eq_mul, state_fst, gain]
    ring
  rw [hk, Prod.smul_fst, state_fst, smul_eq_mul, mul_comm s v.1]
  congr 2
  simp only [fading, weight, gain]
  ring

/-- **The derivative inside all the ranges.** -/
theorem fderiv_staged_core (hP : 0 < P) (hξ : 0 < ξ)
    (hx : ∀ j < 4, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < 4, |s * gain g v j| ≤ (stage g P ξ j).width) :
    fderiv ℝ (staged g P ξ 1) (s • v) f = state g f 4 :=
  fderiv_stagedUpTo_of_small hP hξ hx hg

/-- The velocity of a staged line. -/
theorem hasDerivAt_staged_line (v : ℝ × ℝ × ℝ) (s : ℝ) :
    HasDerivAt (fun t => staged g P ξ 1 (t • v)) (fderiv ℝ (staged g P ξ 1) (s • v) v) s :=
  (differentiable_stagedUpTo 1 4 (s • v)).hasFDerivAt.comp_hasDerivAt s
    (by simpa using (hasDerivAt_id s).smul_const v)

/-! ### The place across in a zone -/

/-- A linear shear changes the screen minor by a multiple of the depth minor. -/
theorem screenCross_state_succ (i : ℕ) (v f : ℝ × ℝ × ℝ) :
    screenCross i (state g v (i + 1)) (state g f (i + 1)) =
      screenCross i (state g v i) (state g f i) -
        (g i).1 * depthCross i (state g v i) (state g f i) := by
  simp only [screenCross, depthCross, moved_state_succ, gain, state_fst]
  ring

/-- The depth minor does not change at a stage. -/
theorem depthCross_state_succ (i : ℕ) (v f : ℝ × ℝ × ℝ) :
    depthCross i (state g v (i + 1)) (state g f (i + 1)) =
      depthCross i (state g v i) (state g f i) := by
  simp only [depthCross, moved_state_succ, state_fst]

/-- **The imaginary part in a zone**: a mean of those of the two states by the weight, less the
fading times the depth minor. -/
theorem im_depthCoord_zone (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|) :
    (depthCoord (fderiv ℝ (staged g P ξ 1) (s • v) v) (fderiv ℝ (staged g P ξ 1) (s • v) f)).im =
      keptSign i * (screenCross i (state g v i) (state g f i) +
        weight (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s *
          (screenCross i (state g v (i + 1)) (state g f (i + 1)) -
            screenCross i (state g v i) (state g f i)) -
        fading (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s *
          depthCross i (state g v i) (state g f i)) := by
  rw [im_depthCoord_eq i, screenCross_state_succ, fderiv_staged_zone hP hξ hi hx hg hfar,
    fderiv_staged_zone hP hξ hi hx hg hfar]
  simp only [screenCross, depthCross, kept_screenPoint, moved_screenPoint, gain, state_fst]
  ring

/-- **The sign of the real part in a zone** where the imaginary one is zero depends on neither the
weight nor the fading. -/
theorem re_depthCoord_zone (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|)
    (hk : kept i (state g v i) ≠ 0)
    (him : (depthCoord (fderiv ℝ (staged g P ξ 1) (s • v) v)
      (fderiv ℝ (staged g P ξ 1) (s • v) f)).im = 0) :
    0 < (depthCoord (fderiv ℝ (staged g P ξ 1) (s • v) v)
        (fderiv ℝ (staged g P ξ 1) (s • v) f)).re ↔
      0 < f.1 - kept i (state g f i) / kept i (state g v i) * v.1 := by
  rw [re_depthCoord_pos_iff i ?_ him] <;>
    simp only [fderiv_staged_zone hP hξ hi hx hg hfar, depthCross, kept_screenPoint,
      screenPoint_fst]
  · rw [show kept i (state g v i) * (kept i (state g v i) * f.1 - kept i (state g f i) * v.1) =
      (kept i (state g v i) * kept i (state g v i)) *
        (f.1 - kept i (state g f i) / kept i (state g v i) * v.1) by field_simp,
      mul_pos_iff_of_pos_left (mul_self_pos.2 hk)]
  · exact hk

/-- **No zero in a zone** between two states of one sign, when the fading is slow. -/
theorem mul_im_depthCoord_pos (hP : 0 < P) (hξ : 0 < ξ) (hi : i < 4)
    (hx : ∀ j < i, |s * v.1| ≤ (stage g P ξ j).reach)
    (hg : ∀ j < i, |s * gain g v j| ≤ (stage g P ξ j).width)
    (hfar : ∀ j, i < j → j < 4 → 2 * (stage g P ξ j).reach ≤ |s * v.1|)
    (hz : IsZoned (stage g P ξ i).width (stage g P ξ i).reach v.1 (moved i (state g v i))
      (gain g v i))
    (hb : gain g v i ≠ 0)
    (hc : 0 < screenCross i (state g v i) (state g f i) *
      screenCross i (state g v (i + 1)) (state g f (i + 1)))
    (hslow : 60 * |depthCross i (state g v i) (state g f i)| <
      P ^ 2 * |screenCross i (state g v i) (state g f i)|) :
    0 < screenCross i (state g v i) (state g f i) * keptSign i *
      (depthCoord (fderiv ℝ (staged g P ξ 1) (s • v) v)
        (fderiv ℝ (staged g P ξ 1) (s • v) f)).im := by
  rw [im_depthCoord_zone hP hξ hi hx hg hfar]
  set c := screenCross i (state g v i) (state g f i)
  set c' := screenCross i (state g v (i + 1)) (state g f (i + 1))
  set μ := depthCross i (state g v i) (state g f i)
  set w := weight (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s
  set e := fading (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s
  have hsign : keptSign i * keptSign i = 1 := by rw [← abs_mul_abs_self, abs_keptSign, one_mul]
  rw [show c * keptSign i * (keptSign i * (c + w * (c' - c) - e * μ)) =
    (keptSign i * keptSign i) * (c * (c + w * (c' - c) - e * μ)) by ring, hsign, one_mul]
  have hc₀ : c ≠ 0 := left_ne_zero_of_mul hc.ne'
  rcases le_or_gt |v.1 * s| (stage g P ξ i).reach with hs | hs
  · rw [show e = 0 from fading_eq_zero (reach_pos hP hξ i) hs, zero_mul, sub_zero]
    obtain ⟨w₀, w₁⟩ := weight_mem (stage g P ξ i).width (stage g P ξ i).reach v.1 (gain g v i) s
    rcases w₁.lt_or_eq with hw | hw
    · rw [show c * (c + w * (c' - c)) = (1 - w) * (c * c) + w * (c * c') by ring]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hw) (mul_self_pos.2 hc₀))
        (mul_nonneg w₀ hc.le)
    · rw [show w = 1 from hw, one_mul, add_sub_cancel]
      exact hc
  · rw [show w = 0 from (mul_eq_zero.1 (weight_eq_zero_of_lt hz hs)).resolve_right hb, zero_mul,
      add_zero]
    have he : |e * μ| < |c| := by
      rw [abs_mul]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        (abs_fading_le (width_pos hP hξ i) (reach_pos hP hξ i) _ _ _) (abs_nonneg _)) ?_
      rw [reach_eq hP, mul_comm (P ^ 2), ← div_div, mul_div_cancel_right₀ _
        (width_pos hP hξ i).ne', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      linarith
    rcases lt_or_gt_of_ne hc₀ with h | h
    · rw [abs_of_neg h] at he
      exact mul_pos_of_neg_of_neg h (by linarith [(abs_lt.1 he).1])
    · rw [abs_of_pos h] at he
      exact mul_pos h (by linarith [(abs_lt.1 he).2])

end RibbonGraphB.ScreenShear

end
