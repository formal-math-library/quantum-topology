import Canon.Lemmas.CobordismLow.Zigzag.CurveFamily
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Straightening a strand

A strand from a point back to the same point, parametrised by a retracted curve which is the
straight line near both ends and framed by the height and the velocity, is isomorphic to the
identity. The parameter is recorded in two coordinates that the retraction of the curve does not
see; then the strand is moved to the straight line, and the two coordinates are given up.

## Main definitions

* `CobordismLow.Models.IsStraightenable.straightening`: the moving strand.
* `CobordismLow.Models.IsStraightenable.straightFrame`: its framing.

## Main results

* `CobordismLow.Models.IsStraightenable.nonempty_iso_id`: such a strand is straightened.
-/

open Set Topology Filter CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow.Models

open Real (smoothTransition)

/-- A step from `0` up to `x` to `1` from `y` on. -/
def stepBetween (x y r : ℝ) : ℝ := smoothTransition ((r - x) / (y - x))

/-- Steps are smooth. -/
theorem contDiff_stepBetween (x y : ℝ) : ContDiff ℝ ∞ (stepBetween x y) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

/-- The step before it starts. -/
theorem stepBetween_of_le {x y r : ℝ} (hxy : x < y) (h : r ≤ x) : stepBetween x y r = 0 :=
  smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- The step after it ends. -/
theorem stepBetween_of_ge {x y r : ℝ} (hxy : x < y) (h : y ≤ r) : stepBetween x y r = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- The curve is the straight line up to the parameter `a`, the straight line behind by `D` from
the parameter `b`, has times in `[a, b - D]` between, keeps off the axes `5` and `6`, and has a
retraction that does not see these axes. -/
structure IsStraightenable (C : RetractedCurve) (a b D : ℝ) : Prop where
  pos : 0 < a
  lt : a < b - D
  nonneg : 0 ≤ D
  param_of_le : ∀ r, r ≤ a → C.param r = (r, 0)
  param_of_ge : ∀ r, b ≤ r → C.param r = (r - D, 0)
  time_mem : ∀ r ∈ Icc a b, (C.param r).1 ∈ Icc a (b - D)
  axisCoord_five : ∀ r, axisCoord 5 (C.param r).2 = 0
  axisCoord_six : ∀ r, axisCoord 6 (C.param r).2 = 0
  coord_add : ∀ (p : ℝ × Ambient) (x y : ℝ),
    C.coord (p.1, p.2 + (x • axis 5 + y • axis 6)) = C.coord p

namespace IsStraightenable

variable {C : RetractedCurve} {a b D : ℝ}

/-- The end of the bend may be moved later. -/
theorem mono (h : IsStraightenable C a b D) {b' : ℝ} (hb : b ≤ b') :
    IsStraightenable C a b' D where
  pos := h.pos
  lt := h.lt.trans_le (by linarith)
  nonneg := h.nonneg
  param_of_le := h.param_of_le
  param_of_ge r hr := h.param_of_ge r (hb.trans hr)
  time_mem r hr := by
    rcases le_total r b with hrb | hrb
    · exact ⟨(h.time_mem r ⟨hr.1, hrb⟩).1, (h.time_mem r ⟨hr.1, hrb⟩).2.trans (by linarith)⟩
    · rw [h.param_of_ge r hrb]
      exact ⟨by linarith [h.lt], by simpa using hr.2⟩
  axisCoord_five := h.axisCoord_five
  axisCoord_six := h.axisCoord_six
  coord_add := h.coord_add

/-- The time along the straight line at the parameter `r`. -/
def straightTime (a b D r : ℝ) : ℝ := r - D * stepBetween a b r

/-- The times along the straight line are smooth. -/
theorem contDiff_straightTime (a b D : ℝ) : ContDiff ℝ ∞ (straightTime a b D) :=
  contDiff_id.sub (contDiff_const.mul (contDiff_stepBetween a b))

/-- Beyond some end of the bend the time along the straight line increases. -/
theorem exists_deriv_straightTime_pos (h : IsStraightenable C a b D) :
    ∃ b', b ≤ b' ∧ ∀ r, 0 < deriv (straightTime a b' D) r := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_deriv (by simp)
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hbound : ∀ x, |deriv smoothTransition x| ≤ max K 0 := fun x ↦ by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · exact (hK x hx).trans (le_max_left _ _)
    have hd : deriv smoothTransition x = 0 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · rw [(show smoothTransition =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) by
          filter_upwards [Iio_mem_nhds hx] with y hy
          exact smoothTransition.zero_of_nonpos (le_of_lt hy)).deriv_eq, deriv_const]
      · rw [(show smoothTransition =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) by
          filter_upwards [Ioi_mem_nhds hx] with y hy
          exact smoothTransition.one_of_one_le (le_of_lt hy)).deriv_eq, deriv_const]
    rw [hd, abs_zero]
    exact le_max_right _ _
  refine ⟨max b (a + D * max K 0 + 1), le_max_left _ _, fun r ↦ ?_⟩
  set w := max b (a + D * max K 0 + 1) - a with hw
  have hwK : D * max K 0 < w := by linarith [le_max_right b (a + D * max K 0 + 1)]
  have hw0 : 0 < w := lt_of_le_of_lt (mul_nonneg h.nonneg (le_max_right _ _)) hwK
  have hd : HasDerivAt (straightTime a (max b (a + D * max K 0 + 1)) D)
      (1 - D * (deriv smoothTransition ((r - a) / w) * (1 / w))) r :=
    (hasDerivAt_id r).sub (((smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp)
      _).hasDerivAt.comp r (((hasDerivAt_id r).sub_const a).div_const w) |>.const_mul D)
  rw [hd.deriv]
  have h1 : D * (deriv smoothTransition ((r - a) / w) * (1 / w)) ≤ D * max K 0 / w := by
    rw [mul_div_assoc, ← mul_one_div (max K 0) w]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hbound _)) (by positivity)) h.nonneg
  have h2 : D * max K 0 / w < 1 := (div_lt_one hw0).2 hwK
  linarith

/-- Up to the start of the bend the time is the parameter. -/
theorem straightTime_of_le (hab : a < b) {r : ℝ} (hr : r ≤ a) : straightTime a b D r = r := by
  simp [straightTime, stepBetween_of_le hab hr]

/-- From the end of the bend the time is the parameter moved back by `D`. -/
theorem straightTime_of_ge (hab : a < b) {r : ℝ} (hr : b ≤ r) :
    straightTime a b D r = r - D := by
  simp [straightTime, stepBetween_of_ge hab hr]

/-- Outside the bend the time moves with speed one. -/
theorem deriv_straightTime_eq_one (hab : a < b) {r : ℝ} (hr : r < a ∨ b < r) :
    deriv (straightTime a b D) r = 1 := by
  rcases hr with hr | hr
  · rw [(show straightTime a b D =ᶠ[𝓝 r] id by
      filter_upwards [Iio_mem_nhds hr] with y hy
      exact straightTime_of_le hab (le_of_lt hy)).deriv_eq, deriv_id]
  · rw [(show straightTime a b D =ᶠ[𝓝 r] fun y ↦ y - D by
      filter_upwards [Ioi_mem_nhds hr] with y hy
      exact straightTime_of_ge hab (le_of_lt hy)).deriv_eq]
    simp

/-- When the time increases it is onto and has a smooth inverse. -/
theorem exists_straightTime_inverse (hab : a < b)
    (hρ' : ∀ r, 0 < deriv (straightTime a b D) r) :
    Function.Surjective (straightTime a b D) ∧
      ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ r, g (straightTime a b D r) = r := by
  have hρ : ContDiff ℝ ∞ (straightTime a b D) := contDiff_straightTime _ _ _
  have hsurj : Function.Surjective (straightTime a b D) := hρ.continuous.surjective
    (tendsto_atTop_mono' atTop (by
      filter_upwards [eventually_ge_atTop b] with r hr
      exact le_of_eq (by rw [straightTime_of_ge hab hr, id, sub_eq_add_neg]))
      (tendsto_atTop_add_const_right _ (-D) tendsto_id))
    (tendsto_id.congr' (by
      filter_upwards [eventually_le_atBot a] with r hr
      exact (straightTime_of_le hab hr).symm))
  let e := (StrictMono.orderIsoOfSurjective _ (strictMono_of_deriv_pos hρ') hsurj).toHomeomorph
  exact ⟨hsurj, e.symm, e.contDiff_symm_deriv (f' := deriv (straightTime a b D))
    (fun r ↦ (hρ' r).ne') (fun r ↦ ((hρ.differentiable (by simp)) r).hasDerivAt) hρ,
    e.symm_apply_apply⟩

/-- The bump switching the recorded parameter on over the bend. -/
def switchBump (a b r : ℝ) : ℝ := stepBetween (2 * a / 3) a r * (1 - stepBetween b (b + 1) r)

/-- The bump under which the parameter is recorded. -/
def recordBump (a b r : ℝ) : ℝ :=
  stepBetween (a / 3) (2 * a / 3) r * (1 - stepBetween (b + 1) (b + 2) r)

/-- Over the bend the switch is on. -/
theorem switchBump_eq_one (ha : 0 < a) {r : ℝ} (hr : r ∈ Icc a b) : switchBump a b r = 1 := by
  simp [switchBump, stepBetween_of_ge (show 2 * a / 3 < a by linarith) hr.1,
    stepBetween_of_le (show b < b + 1 by linarith) hr.2]

/-- Where the switch is not off the parameter is recorded. -/
theorem recordBump_eq_one (ha : 0 < a) {r : ℝ} (hr : switchBump a b r ≠ 0) :
    recordBump a b r = 1 := by
  have h₁ : 2 * a / 3 ≤ r := by
    by_contra hc
    exact hr (by simp [switchBump, stepBetween_of_le (show 2 * a / 3 < a by linarith)
      (not_le.1 hc).le])
  have h₂ : r ≤ b + 1 := by
    by_contra hc
    exact hr (by simp [switchBump, stepBetween_of_ge (show b < b + 1 by linarith)
      (not_le.1 hc).le])
  simp [recordBump, stepBetween_of_ge (show a / 3 < 2 * a / 3 by linarith) h₁,
    stepBetween_of_le (show b + 1 < b + 2 by linarith) h₂]

/-- The two coordinates recording the parameter of the strand. -/
def recordCoords (a b r : ℝ) : Ambient :=
  (r * recordBump a b r) • axis 5 + switchBump a b r • axis 6

/-- Away from the bend nothing is recorded. -/
theorem recordCoords_eq_zero (ha : 0 < a) {r : ℝ} (hr : r ∉ Icc (a / 3) (b + 2)) :
    recordCoords a b r = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hr
  rcases hr with hr | hr
  · simp [recordCoords, switchBump, recordBump, stepBetween_of_le (show 2 * a / 3 < a by linarith)
      (show r ≤ 2 * a / 3 by linarith),
      stepBetween_of_le (show a / 3 < 2 * a / 3 by linarith) hr.le]
  · simp [recordCoords, switchBump, recordBump, stepBetween_of_ge (show b < b + 1 by linarith)
      (show b + 1 ≤ r by linarith), stepBetween_of_ge (show b + 1 < b + 2 by linarith) hr.le]

/-- The moving strand: the parameter is recorded, then the curve goes to the straight line, then
the recorded coordinates are given up. -/
def straightening (C : RetractedCurve) (a b D : ℝ) (x : ℝ × ℝ) : ℝ × Ambient :=
  ((1 - stepBetween (2 / 5) (3 / 5) x.1) * (C.param x.2).1 +
      stepBetween (2 / 5) (3 / 5) x.1 * straightTime a b D x.2,
    (1 - stepBetween (2 / 5) (3 / 5) x.1) • (C.param x.2).2 +
      (stepBetween 0 (1 / 5) x.1 * (1 - stepBetween (4 / 5) 1 x.1)) • recordCoords a b x.2)

/-- The parameter read from the recorded coordinates and the time. -/
def recordedParam (a b D : ℝ) (q : SurfaceSpace) : ℝ :=
  axisCoord 6 q.2.2 * axisCoord 5 q.2.2 +
    (1 - axisCoord 6 q.2.2) * (q.2.1 + D * stepBetween a (b - D) q.2.1)

/-- Before the move the retraction of the curve gives the parameter. -/
theorem coord_straightening (h : IsStraightenable C a b D) {s : ℝ} (hs : s ≤ 2 / 5) (r : ℝ) :
    C.coord (straightening C a b D (s, r)) = r := by
  simp only [straightening, recordCoords,
    stepBetween_of_le (show (2 : ℝ) / 5 < 3 / 5 by norm_num) hs, sub_zero, one_mul, zero_mul,
    add_zero, one_smul, smul_add, smul_smul]
  exact (h.coord_add (C.param r) _ _).trans (C.coord_param r)

/-- While the parameter is recorded it is read from the coordinates. -/
theorem recordedParam_straightening (h : IsStraightenable C a b D) {s : ℝ} (hs₁ : 1 / 5 ≤ s)
    (hs₃ : s ≤ 4 / 5) (r : ℝ) : recordedParam a b D (s, straightening C a b D (s, r)) = r := by
  have h₁ : stepBetween 0 (1 / 5) s = 1 := stepBetween_of_ge (by norm_num) hs₁
  have h₃ : stepBetween (4 / 5) 1 s = 0 := stepBetween_of_le (by norm_num) hs₃
  have c5 : axisCoord 5 (straightening C a b D (s, r)).2 = r * recordBump a b r := by
    simp [-one_div, straightening, recordCoords, h₁, h₃, h.axisCoord_five]
  have c6 : axisCoord 6 (straightening C a b D (s, r)).2 = switchBump a b r := by
    simp [-one_div, straightening, recordCoords, h₁, h₃, h.axisCoord_six]
  simp only [recordedParam, c5, c6]
  have hab : a < b := by linarith [h.lt, h.nonneg]
  rcases eq_or_ne (switchBump a b r) 1 with hb | hb
  · rw [recordBump_eq_one h.pos (by rw [hb]; exact one_ne_zero), hb]
    ring
  have hr : r < a ∨ b < r := by
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hb (switchBump_eq_one h.pos hc)
  have hbr : switchBump a b r * (r * recordBump a b r) = switchBump a b r * r := by
    rcases eq_or_ne (switchBump a b r) 0 with h0 | h0
    · simp [h0]
    · rw [recordBump_eq_one h.pos h0, mul_one]
  have ht : (straightening C a b D (s, r)).1 +
      D * stepBetween a (b - D) (straightening C a b D (s, r)).1 = r := by
    rcases hr with hr | hr
    · simp only [straightening, h.param_of_le r hr.le, straightTime_of_le hab hr.le]
      rw [show (1 - stepBetween (2 / 5) (3 / 5) s) * r + stepBetween (2 / 5) (3 / 5) s * r = r by
        ring, stepBetween_of_le h.lt hr.le]
      ring
    · simp only [straightening, h.param_of_ge r hr.le, straightTime_of_ge hab hr.le]
      rw [show (1 - stepBetween (2 / 5) (3 / 5) s) * (r - D) +
        stepBetween (2 / 5) (3 / 5) s * (r - D) = r - D by ring,
        stepBetween_of_ge h.lt (by linarith)]
      ring
  rw [hbr, ht]
  ring

/-- The moving strand has a smooth family of retractions. -/
theorem exists_straightFamily (h : IsStraightenable C a b D)
    (hρ' : ∀ r, 0 < deriv (straightTime a b D) r) :
    ∃ F : RetractedFamily, F.param = straightening C a b D := by
  obtain ⟨-, g, hg, hgρ⟩ := exists_straightTime_inverse (by linarith [h.lt, h.nonneg]) hρ'
  have hp : ∀ {u v : ℝ}, ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ stepBetween u v x.1 := fun {u v} ↦
    (contDiff_stepBetween u v).comp contDiff_fst
  have hbump : ∀ u v w z : ℝ, ContDiff ℝ ∞ fun r ↦ stepBetween u v r * (1 - stepBetween w z r) :=
    fun u v w z ↦ (contDiff_stepBetween _ _).mul (contDiff_const.sub (contDiff_stepBetween _ _))
  have hV : ContDiff ℝ ∞ fun x : ℝ × ℝ ↦ recordCoords a b x.2 :=
    (((contDiff_id.mul (hbump _ _ _ _)).smul contDiff_const).add
      ((hbump _ _ _ _).smul contDiff_const)).comp contDiff_snd
  have hq : ∀ u v : ℝ, ContDiff ℝ ∞ fun q : SurfaceSpace ↦ stepBetween u v q.1 := fun u v ↦
    (contDiff_stepBetween u v).comp contDiff_fst
  let K : SurfaceSpace → ℝ := fun q ↦ C.coord q.2 +
    stepBetween (1 / 5) (3 / 10) q.1 * (recordedParam a b D q - C.coord q.2) +
    stepBetween (3 / 5) (7 / 10) q.1 * (g q.2.1 - recordedParam a b D q)
  refine ⟨
    { param := straightening C a b D
      coord := K
      contDiff_param := (((contDiff_const.sub hp).mul (C.contDiff_param.comp contDiff_snd).fst).add
        (hp.mul ((contDiff_straightTime a b D).comp contDiff_snd))).prodMk
          (((contDiff_const.sub hp).smul (C.contDiff_param.comp contDiff_snd).snd).add
            ((hp.mul (contDiff_const.sub hp)).smul hV))
      contDiff_coord := by
        have hc : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ C.coord q.2 :=
          C.contDiff_coord.comp contDiff_snd
        have ht : ContDiff ℝ ∞ fun q : SurfaceSpace ↦ q.2.1 := contDiff_snd.fst
        have h5 : ∀ i, ContDiff ℝ ∞ fun q : SurfaceSpace ↦ axisCoord i q.2.2 := fun i ↦
          (axisCoord i).contDiff.comp contDiff_snd.snd
        have hk : ContDiff ℝ ∞ (recordedParam a b D) :=
          ((h5 6).mul (h5 5)).add ((contDiff_const.sub (h5 6)).mul
            (ht.add (contDiff_const.mul ((contDiff_stepBetween _ _).comp ht))))
        exact (hc.add ((hq _ _).mul (hk.sub hc))).add ((hq _ _).mul ((hg.comp ht).sub hk))
      coord_param := fun ⟨s, r⟩ ↦ ?_ }, rfl⟩
  have e₁ : s ≤ 2 / 5 → _ := fun hs ↦ coord_straightening h hs r
  have e₂ : 1 / 5 ≤ s → s ≤ 4 / 5 → _ := fun hs hs' ↦ recordedParam_straightening h hs hs' r
  have e₃ : 3 / 5 ≤ s → g (straightening C a b D (s, r)).1 = r := fun hs ↦ by
    simp [-one_div, straightening, stepBetween_of_ge (show (2 : ℝ) / 5 < 3 / 5 by norm_num) hs, hgρ]
  have n₁ : s ≤ 1 / 5 → stepBetween (1 / 5) (3 / 10) s = 0 := stepBetween_of_le (by norm_num)
  have u₁ : 3 / 10 ≤ s → stepBetween (1 / 5) (3 / 10) s = 1 := stepBetween_of_ge (by norm_num)
  have n₂ : s ≤ 3 / 5 → stepBetween (3 / 5) (7 / 10) s = 0 := stepBetween_of_le (by norm_num)
  have u₂ : 7 / 10 ≤ s → stepBetween (3 / 5) (7 / 10) s = 1 := stepBetween_of_ge (by norm_num)
  rcases le_total s (1 / 5) with c₁ | c₁
  · simp [-one_div, K, n₁ c₁, n₂ (by linarith), e₁ (by linarith)]
  rcases le_total s (3 / 10) with c₂ | c₂
  · simp [-one_div, K, n₂ (by linarith), e₁ (by linarith), e₂ c₁ (by linarith)]
  rcases le_total s (3 / 5) with c₃ | c₃
  · simp [-one_div, K, u₁ c₂, n₂ c₃, e₂ c₁ (by linarith)]
  rcases le_total s (7 / 10) with c₄ | c₄
  · simp [-one_div, K, u₁ c₂, e₂ c₁ (by linarith), e₃ c₃]
  · simp [-one_div, K, u₁ c₂, u₂ c₄, e₃ c₃]

/-- The speed of the moving strand as its parameter becomes the time. -/
def strandSpeed (a b D : ℝ) (x : ℝ × ℝ) : ℝ :=
  1 + stepBetween (4 / 5) 1 x.1 * (deriv (straightTime a b D) x.2 - 1)

/-- The speed is positive when the time increases. -/
theorem strandSpeed_pos (hρ' : ∀ r, 0 < deriv (straightTime a b D) r) (x : ℝ × ℝ) :
    0 < strandSpeed a b D x := by
  have h₀ := smoothTransition.nonneg ((x.1 - 4 / 5) / (1 - 4 / 5))
  have h₁ := smoothTransition.le_one ((x.1 - 4 / 5) / (1 - 4 / 5))
  simp only [strandSpeed, stepBetween]
  rcases h₀.eq_or_lt with e | e
  · rw [← e]; norm_num
  · nlinarith [mul_pos e (hρ' x.2)]

/-- The framing of the moving strand: the second vector is shortened by the speed. -/
def straightFrame (a b D σ : ℝ) (x : ℝ × ℝ) : Fin 2 → ℝ × ℝ :=
  ![(1, 0), (0, σ / strandSpeed a b D x)]

/-- The framing is smooth. -/
theorem contDiff_straightFrame (hρ' : ∀ r, 0 < deriv (straightTime a b D) r) (σ : ℝ) :
    ContDiff ℝ ∞ (straightFrame a b D σ) := contDiff_pi.2 fun i ↦ by
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const.prodMk (contDiff_const.div (contDiff_const.add
      (((contDiff_stepBetween _ _).comp contDiff_fst).mul
        (((contDiff_infty_iff_deriv.1 (contDiff_straightTime a b D)).2.comp
          contDiff_snd).sub contDiff_const))) fun x ↦ (strandSpeed_pos hρ' x).ne')

/-- The framing is independent. -/
theorem linearIndependent_straightFrame (hρ' : ∀ r, 0 < deriv (straightTime a b D) r) {σ : ℝ}
    (hLI : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, σ)]) (x : ℝ × ℝ) :
    LinearIndependent ℝ (straightFrame a b D σ x) := by
  have hσ : σ ≠ 0 := fun h0 ↦ by
    have := hLI.ne_zero 1
    simp [h0] at this
  exact LinearIndependent.pair_iff.2 fun u v e ↦ by
    simpa [Prod.ext_iff, hσ, (strandSpeed_pos hρ' x).ne'] using e

/-- The moving strand stands still outside `[a / 3, b + 2]`. -/
theorem isSupported_straightening (h : IsStraightenable C a b D)
    (hρ' : ∀ r, 0 < deriv (straightTime a b D) r) {F : RetractedFamily}
    (hF : F.param = straightening C a b D) (σ : ℝ) :
    F.IsSupported (straightFrame a b D σ) (a / 3) (b + 2) (a / 3) (b + 2 - D) := by
  have hab : a < b := by linarith [h.lt, h.nonneg]
  have ha := h.pos
  have hmono := strictMono_of_deriv_pos hρ'
  have hoff : ∀ r, r ∉ Icc (a / 3) (b + 2) → r < a ∨ b < r := fun r hr ↦ by
    rw [mem_Icc, not_and_or, not_le, not_le] at hr
    exact hr.imp (fun e ↦ by linarith) fun e ↦ by linarith
  refine ⟨fun s r hr ↦ ?_, fun s r hr ↦ ?_, fun s r hr ↦ ?_⟩
  · rw [hF]
    rcases hoff r hr with hlt | hlt
    · simp only [straightening, recordCoords_eq_zero ha hr, h.param_of_le r hlt.le,
        straightTime_of_le hab hlt.le, smul_zero, add_zero]
      exact Prod.ext (by ring) rfl
    · simp only [straightening, recordCoords_eq_zero ha hr, h.param_of_ge r hlt.le,
        straightTime_of_ge hab hlt.le, smul_zero, add_zero]
      exact Prod.ext (by ring) rfl
  · simp [-one_div, straightFrame, strandSpeed, deriv_straightTime_eq_one hab (hoff r hr)]
  · rw [hF]
    refine convex_Icc (a / 3) (b + 2 - D) ?_ ?_
      (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _)
      (sub_add_cancel 1 (stepBetween (2 / 5) (3 / 5) s))
    · rcases le_total r a with hra | hra
      · rw [h.param_of_le r hra]
        exact ⟨hr.1, show r ≤ _ by linarith [h.lt]⟩
      rcases le_total b r with hrb | hrb
      · rw [h.param_of_ge r hrb]
        exact ⟨show _ ≤ r - D by linarith [h.lt], show r - D ≤ _ by linarith [hr.2]⟩
      · exact ⟨by linarith [(h.time_mem r ⟨hra, hrb⟩).1],
          by linarith [(h.time_mem r ⟨hra, hrb⟩).2]⟩
    · refine ⟨?_, ?_⟩
      · exact (straightTime_of_le hab (show a / 3 ≤ a by linarith)).symm.le.trans
          (hmono.monotone hr.1)
      · exact (hmono.monotone hr.2).trans (straightTime_of_ge hab (by linarith)).le

variable {X : FramedPoints} {σ : ℝ} {F : RetractedFamily}

/-- The moving strand starts as the product with the curve. -/
theorem track_zero_straightening (hF : F.param = straightening C a b D)
    {hA : ContDiff ℝ ∞ (straightFrame a b D σ)}
    {hALI : ∀ x, LinearIndependent ℝ (straightFrame a b D σ x)}
    (hLI : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, σ)]) :
    curveSurface C (fun _ ↦ ![(1, 0), (0, σ)]) contDiff_const (fun _ ↦ hLI) =
      F.track (fun _ ↦ 0) contDiff_const (straightFrame a b D σ) hA hALI := by
  rw [← RetractedFamily.surface_ofCurve]
  have e : ∀ x : ℝ × ℝ, F.param (0, x.2) = C.param x.2 := fun x ↦ by
    have z₁ : stepBetween 0 (1 / 5) 0 = 0 := stepBetween_of_le (by norm_num) le_rfl
    have z₂ : stepBetween (2 / 5) (3 / 5) 0 = 0 :=
      stepBetween_of_le (by norm_num) (by norm_num)
    simp [-one_div, hF, straightening, z₁, z₂]
  have hl : (F.reparam (fun _ ↦ (0 : ℝ)) contDiff_const).lift =
      (RetractedFamily.ofCurve C).lift := funext fun x ↦ Prod.ext rfl (e x)
  have hA0 : ∀ r, straightFrame a b D σ (0, r) = ![(1, 0), (0, σ)] := fun r ↦ by
    have z₃ : stepBetween (4 / 5) 1 0 = 0 := stepBetween_of_le (by norm_num) (by norm_num)
    simp [-one_div, straightFrame, strandSpeed, z₃]
  have hmem : ∀ q, q ∈ (RetractedFamily.ofCurve C).product →
      q ∈ (F.reparam (fun _ ↦ (0 : ℝ)) contDiff_const).product := fun q hq ↦ by
    rw [← show (RetractedFamily.ofCurve C).lift _ = q from hq, ← hl]
    exact RetractedFamily.lift_mem _ _
  refine FramedSurface.ext_of_eqOn (Set.Subset.antisymm hmem fun q hq ↦ ?_) fun q hq ↦ ?_
  · rw [← show (F.reparam (fun _ ↦ (0 : ℝ)) contDiff_const).lift _ = q from hq, hl]
    exact RetractedFamily.lift_mem _ _
  · obtain ⟨x, rfl⟩ : ∃ x, (RetractedFamily.ofCurve C).lift x = q := ⟨_, hq⟩
    rw [RetractedFamily.surface_frame_lift, ← hl, RetractedFamily.track,
      RetractedFamily.surface_frame_lift]
    exact funext fun i ↦ by rw [hA0]

/-- The moving strand ends as the sheet over the straight line. -/
theorem track_one_straightening (hab : a < b) (hρ' : ∀ r, 0 < deriv (straightTime a b D) r)
    (hF : F.param = straightening C a b D) {hA : ContDiff ℝ ∞ (straightFrame a b D σ)}
    {hALI : ∀ x, LinearIndependent ℝ (straightFrame a b D σ x)} (hX : X.carrier = {0})
    (hframe : X.frame 0 = ![(1, 0), (0, σ)]) :
    X.sheet = F.track (fun _ ↦ 1) contDiff_const (straightFrame a b D σ) hA hALI := by
  have hρ : ContDiff ℝ ∞ (straightTime a b D) := contDiff_straightTime _ _ _
  obtain ⟨hsurj, -⟩ := exists_straightTime_inverse hab hρ'
  have o : ∀ {u v : ℝ}, u < v → v ≤ 1 → stepBetween u v 1 = 1 := fun huv hv ↦
    stepBetween_of_ge huv hv
  set G := F.reparam (fun _ ↦ (1 : ℝ)) contDiff_const
  have e : G.lift = fun x ↦ (x.1, (straightTime a b D x.2, (0 : Ambient))) := funext fun x ↦ by
    show (x.1, F.param (1, x.2)) = _
    have o₁ : stepBetween 0 (1 / 5) 1 = 1 := o (by norm_num) (by norm_num)
    have o₂ : stepBetween (2 / 5) (3 / 5) 1 = 1 := o (by norm_num) (by norm_num)
    have o₃ : stepBetween (4 / 5) 1 1 = 1 := o (by norm_num) le_rfl
    simp [-one_div, hF, straightening, o₁, o₂, o₃]
  refine FramedSurface.ext_of_eqOn (Set.ext fun q ↦ ?_) fun q hq ↦ ?_
  · show q.2.2 ∈ X.carrier ↔ q ∈ G.product
    rw [hX, Finset.mem_singleton]
    refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
    · obtain ⟨r, hr⟩ := hsurj q.2.1
      have : G.lift (q.1, r) = q := by
        rw [e]
        exact Prod.ext rfl (Prod.ext hr hq.symm)
      exact this ▸ G.lift_mem _
    · rw [← show G.lift _ = q from hq, e]
  · obtain ⟨x, rfl⟩ : ∃ x, G.lift x = q := ⟨G.plane q, by
      obtain ⟨r, hr⟩ := hsurj q.2.1
      have hq0 : q.2.2 = 0 := by
        have h' : q.2.2 ∈ X.carrier := hq
        simpa [hX] using h'
      have e' : G.lift (q.1, r) = q := by
        rw [e]
        exact Prod.ext rfl (Prod.ext hr hq0.symm)
      rw [← e', G.plane_lift]⟩
    rw [RetractedFamily.track, RetractedFamily.surface_frame_lift]
    have hd : HasFDerivAt G.lift ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv (straightTime a b D) x.2)).comp
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (0 : ℝ × ℝ →L[ℝ] Ambient))) x := by
      rw [e]
      exact hasFDerivAt_fst.prodMk ((((hρ.differentiable (by simp))
        _).hasDerivAt.hasFDerivAt.comp x hasFDerivAt_snd).prodMk
          (hasFDerivAt_const (0 : Ambient) x))
    have hp₃ : stepBetween (4 / 5) 1 1 = 1 := o (by norm_num) le_rfl
    funext i
    rw [hd.fderiv, e]
    fin_cases i <;>
      simp [-one_div, FramedPoints.sheet, hframe, straightFrame, strandSpeed, hp₃, (hρ' x.2).ne']

/-- A strand along a straightenable curve, framed by the height and `σ` times the velocity, is
isomorphic to the identity. -/
theorem nonempty_iso_id (h : IsStraightenable C a b D) {M : X ⟶ X} (hX : X.carrier = {0})
    (hframe : X.frame 0 = ![(1, 0), (0, σ)])
    (hLI : LinearIndependent ℝ ![((1 : ℝ), (0 : ℝ)), (0, σ)])
    (hM : FramedBordism.toSurface M =
      curveSurface C (fun _ ↦ ![(1, 0), (0, σ)]) contDiff_const fun _ ↦ hLI) :
    Nonempty (M ≅ 𝟙 X) := by
  obtain ⟨b', hbb', hρ'⟩ := exists_deriv_straightTime_pos h
  replace h := h.mono hbb'
  obtain ⟨F, hF⟩ := exists_straightFamily h hρ'
  exact (isSupported_straightening h hρ' hF σ).nonempty_iso
    (hA := contDiff_straightFrame hρ' σ) (hLI := linearIndependent_straightFrame hρ' hLI)
    (by linarith [h.pos]) (hM.trans (track_zero_straightening hF hLI))
    (track_one_straightening (by linarith [h.lt, h.nonneg]) hρ' hF hX hframe)

end IsStraightenable

end CobordismLow.Models
