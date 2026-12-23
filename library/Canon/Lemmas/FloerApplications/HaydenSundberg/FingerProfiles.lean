/-
Profiles of the move of a bore that are followed in straight pieces, and two steps to them.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.FingerCurve
import Canon.Lemmas.FloerApplications.HaydenSundberg.KnotRun
import Mathlib.Data.List.GetD

/-!
# Straight profiles of the finger move

The move of a bore is given over each height by the point to which it takes the centre and by a
linear map of the offsets.  Here are such data whose images of straight passages go in straight
pieces: the centre runs through the corners and a few further stops, standing at the corners; the
scale goes down and up again through a few values; the eight quarters of the two turns are each
run through two shears.  Two steps lead from the move of the sheet to them: first the centre, the
scale and the angle are interpolated, then the rotation and the sheared frame.  At every stage of
both steps the linear maps are bijective, far out the bore is in place, and its image lies in the
bore or in the middle of the sheet off the other bore.

## Main definitions and results

* `FarFloer.HaydenSundberg.profilePath`, `FarFloer.HaydenSundberg.profileScale`,
  `FarFloer.HaydenSundberg.profileTurn`, `FarFloer.HaydenSundberg.profileFrame`: the profiles.
* `FarFloer.HaydenSundberg.pathStep`, `FarFloer.HaydenSundberg.firstFrame`,
  `FarFloer.HaydenSundberg.secondFrame`: the steps.
* `FarFloer.HaydenSundberg.firstFrame_bijective`, `FarFloer.HaydenSundberg.secondFrame_bijective`.
* `FarFloer.HaydenSundberg.firstStep_image`, `FarFloer.HaydenSundberg.secondStep_image`.
-/

open Complex Set
open scoped ContDiff

noncomputable section

namespace FarFloer.HaydenSundberg

/-! ### Frames of the plane -/

/-- The linear map of the plane that takes `1` to `w.1` and `I` to `w.2`. -/
def frameMap (w : ℂ × ℂ) : ℂ →L[ℝ] ℂ :=
  reCLM.smulRight w.1 + imCLM.smulRight w.2

/-- The map of a frame on a point. -/
@[simp] theorem frameMap_apply (w : ℂ × ℂ) (d : ℂ) :
    frameMap w d = (d.re : ℝ) • w.1 + (d.im : ℝ) • w.2 :=
  rfl

/-- The map depends smoothly on the frame. -/
theorem contDiff_frameMap : ContDiff ℝ ∞ frameMap :=
  ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ reCLM).contDiff.comp contDiff_fst).add
    ((ContinuousLinearMap.smulRightL ℝ ℂ ℂ imCLM).contDiff.comp contDiff_snd)

/-- The frame of a turn with a scale is multiplication by their product. -/
theorem frameMap_mul_I (c d : ℂ) : frameMap (c, c * I) d = c * d := by
  apply Complex.ext <;> simp <;> ring

/-- The determinant of a frame. -/
def frameDet (w : ℂ × ℂ) : ℝ :=
  w.1.re * w.2.im - w.1.im * w.2.re

/-- A factor multiplies the determinant by its square norm. -/
theorem frameDet_mul (c : ℂ) (w : ℂ × ℂ) :
    frameDet (c * w.1, c * w.2) = normSq c * frameDet w := by
  simp only [frameDet, mul_re, mul_im, normSq_apply]
  ring

/-- A frame with a determinant other than zero gives a bijection. -/
theorem frameMap_bijective {w : ℂ × ℂ} (h : frameDet w ≠ 0) : Function.Bijective (frameMap w) := by
  have hinj : Function.Injective (frameMap w).toLinearMap := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    have h₀ := congrArg Complex.re hd
    have h₁ := congrArg Complex.im hd
    simp at h₀ h₁
    have hx : d.re * frameDet w = 0 := by
      rw [frameDet]; linear_combination w.2.im * h₀ - w.2.re * h₁
    have hy : d.im * frameDet w = 0 := by
      rw [frameDet]; linear_combination w.1.re * h₁ - w.1.im * h₀
    exact Complex.ext ((mul_eq_zero.1 hx).resolve_right h) ((mul_eq_zero.1 hy).resolve_right h)
  exact ⟨hinj, (LinearMap.injective_iff_surjective.1 hinj :)⟩

/-! ### The knots -/

/-- The times of the stops of the centre, in units of `4 / 4725` after the height `-4/5`. -/
def pathKnot : List ℕ :=
  [0, 15, 255, 270, 285, 333, 381, 429, 477, 525, 540, 555, 795, 810, 825, 905, 985, 1065, 1080,
    1095, 1335, 1350, 1365, 1445, 1525, 1605, 1620, 1635, 1875, 1890]

/-- The heights of the stops of the centre. -/
def pathTime (j : ℕ) : ℝ :=
  -4/5 + 4/4725 * (pathKnot.getD j 1890 : ℕ)

/-- The stops of the centre: the corners, twice or thrice, and on the three lower and upper legs
the points half a unit off the finger and just before the centre. -/
def pathStop (s : Fin 2) (j : ℕ) : ℂ :=
  [fingerPoint s 0, fingerPoint s 0, fingerPoint s 1, fingerPoint s 1, fingerPoint s 1,
    ⟨movingCentre s - 3/10000, -10⟩, ⟨fingerCentre s + 11/2, -10⟩, ⟨fingerCentre s + 9/2, -10⟩,
    ⟨fingerCentre s - 9/2, -10⟩, fingerPoint s 2, fingerPoint s 2, fingerPoint s 2, fingerPoint s 3,
    fingerPoint s 3, fingerPoint s 3, ⟨fingerCentre s - 9/2, 4⟩, ⟨fingerCentre s + 9/2, 4⟩,
    fingerPoint s 4, fingerPoint s 4, fingerPoint s 4, fingerPoint s 5, fingerPoint s 5,
    fingerPoint s 5, ⟨fingerCentre s + 11/2, -21/2⟩, ⟨movingCentre s - 3/10000, -21/2⟩,
    fingerPoint s 6, fingerPoint s 6, fingerPoint s 6].getD j (fingerPoint s 7)

/-- The point to which the profile takes the centre of the moving bore. -/
def profilePath (s : Fin 2) : ℝ → ℂ :=
  knotRun pathTime (pathStop s) 29

/-- The knots of the scale, in units of `1 / 65` after `-1` and of `1 / 130` after `9 / 10`. -/
def scaleTime (j : ℕ) : ℝ :=
  if j < 10 then -1 + (([0, 1, 3, 4, 6, 7, 9, 10, 12, 13].getD j 13 : ℕ) : ℝ) / 65
  else 9/10 + (([0, 1, 3, 4, 6, 7, 9, 10, 12, 13].getD (j - 10) 13 : ℕ) : ℝ) / 130

/-- The values of the scale. -/
def scaleStop (j : ℕ) : ℝ :=
  [1, 1, 1/2, 1/2, 1/4, 1/4, 1/8, 1/8, 1/20, 1/20,
    1/20, 1/20, 1/8, 1/8, 1/4, 1/4, 1/2, 1/2].getD j 1

/-- The scale of the profile. -/
def profileScale : ℝ → ℝ :=
  knotRun scaleTime scaleStop 19

/-- The knots of the angle, in units of `1 / 960` after `4 / 5`. -/
def turnTime (j : ℕ) : ℝ :=
  4/5 + ((j / 3 * 12 + [0, 1].getD (j % 3) 11 : ℕ) : ℝ) / 960

/-- The quarters turned at the knots of the angle. -/
def turnStop (j : ℕ) : ℝ :=
  ((j / 3 + [0, 0].getD (j % 3) 1 : ℕ) : ℝ) * (Real.pi / 2)

/-- The angle of the profile: eight quarter steps. -/
def profileTurn : ℝ → ℝ :=
  knotRun turnTime turnStop 24

/-- The knots of the frame, in units of `1 / 960` after `4 / 5`. -/
def frameTime (j : ℕ) : ℝ :=
  4/5 + ((j / 7 * 12 + [0, 1, 4, 5, 7, 8].getD (j % 7) 11 : ℕ) : ℝ) / 960

/-- The frames of a quarter: the unit frame, two shears of it and the next quarter. -/
def quarterStop (r : ℕ) : ℂ × ℂ :=
  [(1, I), (1, I), (1, -1 + I), (1, -1 + I), (1 + I, -1), (1 + I, -1)].getD r (I, -1)

/-- The values of the frame. -/
def frameStop (j : ℕ) : ℂ × ℂ :=
  (I ^ (j / 7) * (quarterStop (j % 7)).1, I ^ (j / 7) * (quarterStop (j % 7)).2)

/-- The frame of the profile, for the scale one. -/
def profileFrame : ℝ → ℂ × ℂ :=
  knotRun frameTime frameStop 56

theorem pathTime_lt : ∀ i < 29, pathTime i < pathTime (i + 1) := by
  intro i hi
  have h : pathKnot.getD i 1890 < pathKnot.getD (i + 1) 1890 := by revert i; decide
  rw [pathTime, pathTime]
  gcongr

theorem scaleTime_lt : ∀ i < 19, scaleTime i < scaleTime (i + 1) := by
  intro i hi
  interval_cases i <;> norm_num [scaleTime]

theorem turnTime_lt : ∀ i < 24, turnTime i < turnTime (i + 1) := by
  intro i hi
  have h : i / 3 * 12 + [0, 1].getD (i % 3) 11 <
      (i + 1) / 3 * 12 + [0, 1].getD ((i + 1) % 3) 11 := by
    revert i; decide
  rw [turnTime, turnTime]
  gcongr

theorem frameTime_lt : ∀ i < 56, frameTime i < frameTime (i + 1) := by
  intro i hi
  have h : i / 7 * 12 + [0, 1, 4, 5, 7, 8].getD (i % 7) 11 <
      (i + 1) / 7 * 12 + [0, 1, 4, 5, 7, 8].getD ((i + 1) % 7) 11 := by
    revert i; decide
  rw [frameTime, frameTime]
  gcongr

/-! ### Where the profiles stand -/

variable {s : Fin 2} {σ u : ℝ}

/-- Before and after the fingers the centre stands. -/
theorem profilePath_eq_centre (h : u ≤ -4/5 ∨ 4/5 ≤ u) :
    profilePath s u = ⟨movingCentre s, 0⟩ := by
  rcases h with h | h
  · rw [profilePath, knotRun_of_le pathTime_lt (by norm_num [pathTime, pathKnot]; linarith)]
    rfl
  · rw [profilePath, knotRun_of_ge pathTime_lt (by norm_num [pathTime, pathKnot]; linarith)]
    rfl

/-- **On each leg the centre is on that leg.** -/
theorem profilePath_mem_segment {k : ℕ} (hk : k < 7) (h₀ : -4/5 + 8 * (k : ℝ) / 35 ≤ u)
    (h₁ : u ≤ -4/5 + 8 * ((k : ℝ) + 1) / 35) :
    profilePath s u ∈ segment ℝ (fingerPoint s k) (fingerPoint s (k + 1)) := by
  have hor : ∀ (x a b y : ℝ), min a b ≤ x → x ≤ max a b →
      (⟨x, y⟩ : ℂ) ∈ segment ℝ (⟨a, y⟩ : ℂ) ⟨b, y⟩ := by
    intro x a b y h h'
    obtain ⟨p, q, hp, hq, hpq, e⟩ :=
      (segment_eq_uIcc a b ▸ (⟨h, h'⟩ : x ∈ uIcc a b) : x ∈ segment ℝ a b)
    refine ⟨p, q, hp, hq, hpq, Complex.ext (by simpa using e) ?_⟩
    simp [← add_mul, hpq]
  have hs : (movingCentre s = 3250 ∧ fingerCentre s = 3005) ∨
      (movingCentre s = 3550 ∧ fingerCentre s = 805) := by
    fin_cases s <;> simp [movingCentre, fingerCentre]
  interval_cases k <;>
    [refine knotRun_mem_of_convex pathTime_lt (convex_segment _ _) (a := 0) (b := 3) (by norm_num)
      (fun i hi hi' => ?_) (by norm_num) ?_ ?_;
    refine knotRun_mem_of_convex pathTime_lt (convex_segment _ _) (a := 3) (b := 10) (by norm_num)
      (fun i hi hi' => ?_) (by norm_num) ?_ ?_;
    refine knotRun_mem_of_convex pathTime_lt (convex_segment _ _) (a := 10) (b := 13) (by norm_num)
      (fun i hi hi' => ?_) (by norm_num) ?_ ?_;
    refine knotRun_mem_of_convex pathTime_lt (convex_segment _ _) (a := 13) (b := 18) (by norm_num)
      (fun i hi hi' => ?_) (by norm_num) ?_ ?_;
    refine knotRun_mem_of_convex pathTime_lt (convex_segment _ _) (a := 18) (b := 21) (by norm_num)
      (fun i hi hi' => ?_) (by norm_num) ?_ ?_;
    refine knotRun_mem_of_convex pathTime_lt (convex_segment _ _) (a := 21) (b := 26) (by norm_num)
      (fun i hi hi' => ?_) (by norm_num) ?_ ?_;
    refine knotRun_mem_of_convex pathTime_lt (convex_segment _ _) (a := 26) (b := 29) (by norm_num)
      (fun i hi hi' => ?_) (by norm_num) ?_ ?_]
  all_goals first
    | (norm_num [pathTime, pathKnot] at h₀ h₁ ⊢; linarith)
    | (interval_cases i <;> simp only [pathStop, List.getD_cons_succ, List.getD_cons_zero,
        List.getD_nil] <;> first
        | exact left_mem_segment ℝ _ _
        | exact right_mem_segment ℝ _ _
        | (simp only [fingerPoint]; apply hor <;> simp only [min_le_iff, le_max_iff] <;>
            rcases hs with hs | hs <;> simp only [hs.1, hs.2] <;> norm_num))

/-- The scale lies in `[1/20, 1]`. -/
theorem profileScale_mem (u : ℝ) : profileScale u ∈ Icc (1/20 : ℝ) 1 := by
  obtain ⟨i, hi, h⟩ := exists_knotRun_mem_segment scaleTime_lt (v := scaleStop)
    (by norm_num : (0 : ℕ) < 19) u
  have hv : ∀ j, scaleStop j ∈ Icc (1/20 : ℝ) 1 := by
    intro j
    by_cases hj : j < 18
    · interval_cases j <;> norm_num [scaleStop]
    · rw [scaleStop, List.getD_eq_default _ _ (by simpa using not_lt.1 hj)]
      norm_num
  exact (convex_Icc _ _).segment_subset (hv i) (hv (i + 1)) h

/-- In the middle the scale is a twentieth. -/
theorem profileScale_middle (h₀ : -4/5 ≤ u) (h₁ : u ≤ 9/10) : profileScale u = 1/20 := by
  rw [profileScale, knotRun_eq_of_eq scaleTime_lt (k := 9) (by norm_num) (by norm_num [scaleStop])
    (by norm_num [scaleTime]; linarith) (by norm_num [scaleTime]; linarith)]
  norm_num [scaleStop]

/-- Far out the scale is one. -/
theorem profileScale_eq_one (h : 1 ≤ u ^ 2) : profileScale u = 1 := by
  rcases le_or_gt u 0 with h' | h'
  · rw [profileScale, knotRun_of_le scaleTime_lt (by norm_num [scaleTime]; nlinarith)]
    rfl
  · rw [profileScale, knotRun_of_ge scaleTime_lt (by norm_num [scaleTime]; nlinarith)]
    rfl

/-- Outside the turns the angle is a whole number of turns and the frame is the unit frame. -/
theorem profileTurn_still (h : u ≤ 4/5 ∨ 9/10 ≤ u) :
    exp ((profileTurn u : ℂ) * I) = 1 ∧ profileFrame u = (1, I) := by
  rcases h with h | h
  · refine ⟨?_, ?_⟩
    · rw [profileTurn, knotRun_of_le turnTime_lt (by norm_num [turnTime]; linarith)]
      simp [turnStop]
    · rw [profileFrame, knotRun_of_le frameTime_lt (by norm_num [frameTime]; linarith)]
      simp [frameStop, quarterStop]
  · refine ⟨?_, ?_⟩
    · rw [profileTurn, knotRun_of_ge turnTime_lt (by norm_num [turnTime]; linarith)]
      refine Eq.trans ?_ (exp_int_mul_two_pi_mul_I 2)
      congr 1
      norm_num [turnStop]
      ring
    · rw [profileFrame, knotRun_of_ge frameTime_lt (by norm_num [frameTime]; linarith)]
      norm_num [frameStop, quarterStop, pow_succ]

/-- **In a quarter the angle is in that quarter and the frame on the shears of that quarter**: its
determinant is one and it makes an angle of less than a half turn with every rotation there. -/
theorem exists_quarter (h₀ : 4/5 ≤ u) (h₁ : u ≤ 9/10) :
    ∃ (q : ℕ) (w : ℂ × ℂ), (profileTurn u - q * (Real.pi / 2)) ∈ Icc 0 (Real.pi / 2) ∧
      profileFrame u = (I ^ q * w.1, I ^ q * w.2) ∧ frameDet w = 1 ∧
      0 ≤ w.1.re + w.2.im ∧ 0 ≤ w.1.im - w.2.re ∧ ‖w.1‖ ≤ 2 ∧ ‖w.2‖ ≤ 2 := by
  obtain ⟨q, hq, hu, hu'⟩ :
      ∃ q : ℕ, q < 8 ∧ 4/5 + (q : ℝ) / 80 ≤ u ∧ u ≤ 4/5 + ((q : ℝ) + 1) / 80 := by
    rcases le_or_gt (9/10) u with h | h
    · exact ⟨7, by norm_num, by norm_num; linarith, by norm_num; linarith⟩
    · have hx : 0 ≤ (u - 4/5) * 80 := mul_nonneg (by linarith) (by norm_num)
      refine ⟨⌊(u - 4/5) * 80⌋₊, (Nat.floor_lt hx).2 (by push_cast; linarith), ?_, ?_⟩
      · linarith [Nat.floor_le hx]
      · linarith [Nat.lt_floor_add_one ((u - 4/5) * 80)]
  have hθ : profileTurn u ∈ Icc ((q : ℝ) * (Real.pi / 2)) (((q : ℝ) + 1) * (Real.pi / 2)) := by
    refine knotRun_mem_of_convex turnTime_lt (convex_Icc _ _) (a := 3 * q) (b := 3 * (q + 1))
      (by omega) (fun i hi hi' => ?_) (by omega) ?_ ?_
    · have h : q ≤ i / 3 + [0, 0].getD (i % 3) 1 ∧ i / 3 + [0, 0].getD (i % 3) 1 ≤ q + 1 := by
        interval_cases q <;> interval_cases i <;> decide
      rw [turnStop]
      exact ⟨mul_le_mul_of_nonneg_right (by exact_mod_cast h.1) (by positivity),
        mul_le_mul_of_nonneg_right (by exact_mod_cast h.2) (by positivity)⟩
    · rw [turnTime, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right]
      norm_num
      linarith
    · rw [turnTime, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right]
      norm_num
      linarith
  obtain ⟨r, hr, hur, hur'⟩ : ∃ r < 7, frameTime (7 * q + r) ≤ u ∧
      u ≤ frameTime (7 * q + r + 1) := by
    have h7 : ∀ m, frameTime (7 * m) = 4/5 + (m : ℝ) / 80 := fun m => by
      rw [frameTime, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right]
      push_cast [List.getD_cons_zero]
      ring
    have a₀ : frameTime (7 * q) ≤ u := by rw [h7]; exact hu
    have a₇ : u ≤ frameTime (7 * q + 6 + 1) := by
      rw [show 7 * q + 6 + 1 = 7 * (q + 1) by ring, h7]
      exact_mod_cast hu'
    rcases le_or_gt u (frameTime (7 * q + 1)) with c₁ | c₁
    · exact ⟨0, by norm_num, a₀, c₁⟩
    rcases le_or_gt u (frameTime (7 * q + 2)) with c₂ | c₂
    · exact ⟨1, by norm_num, c₁.le, c₂⟩
    rcases le_or_gt u (frameTime (7 * q + 3)) with c₃ | c₃
    · exact ⟨2, by norm_num, c₂.le, c₃⟩
    rcases le_or_gt u (frameTime (7 * q + 4)) with c₄ | c₄
    · exact ⟨3, by norm_num, c₃.le, c₄⟩
    rcases le_or_gt u (frameTime (7 * q + 5)) with c₅ | c₅
    · exact ⟨4, by norm_num, c₄.le, c₅⟩
    rcases le_or_gt u (frameTime (7 * q + 6)) with c₆ | c₆
    · exact ⟨5, by norm_num, c₅.le, c₆⟩
    exact ⟨6, by norm_num, c₆.le, a₇⟩
  set τ := Real.smoothTransition ((u - frameTime (7 * q + r)) /
    (frameTime (7 * q + r + 1) - frameTime (7 * q + r)))
  have hτ₀ : 0 ≤ τ := Real.smoothTransition.nonneg _
  have hτ₁ : τ ≤ 1 := Real.smoothTransition.le_one _
  have hstop : ∀ r ≤ 7, frameStop (7 * q + r) =
      (I ^ q * (quarterStop r).1, I ^ q * (quarterStop r).2) := by
    intro r hr
    rcases hr.lt_or_eq with h | rfl
    · rw [frameStop, Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt h, add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt h]
    · rw [frameStop, show 7 * q + 7 = 7 * (q + 1) by ring, Nat.mul_div_cancel_left _ (by norm_num),
        Nat.mul_mod_right]
      simp [quarterStop, pow_succ, mul_assoc]
  refine ⟨q, quarterStop r + τ • (quarterStop (r + 1) - quarterStop r),
    ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ?_, ?_⟩
  · rw [profileFrame, knotRun_eq_of_mem frameTime_lt (by omega) hur hur', hstop r (by omega),
      show 7 * q + r + 1 = 7 * q + (r + 1) by ring, hstop (r + 1) (by omega)]
    refine Prod.ext ?_ ?_ <;> simp [τ, real_smul] <;> ring_nf
  · have hn : ∀ z : ℂ, |z.re| + |z.im| ≤ 2 → ‖z‖ ≤ 2 := fun z hz =>
      (norm_le_abs_re_add_abs_im z).trans hz
    interval_cases r <;> refine ⟨?_, ?_, ?_, hn _ ?_, hn _ ?_⟩ <;>
      simp [quarterStop, frameDet, Prod.smul_def] <;>
      (repeat' rw [abs_of_nonneg (by linarith)]) <;> nlinarith

/-! ### The steps -/

/-- The first step of the centre. -/
def pathStep (s : Fin 2) (σ u : ℝ) : ℂ :=
  (1 - σ) • polyRun (fingerPoint s) 7 (legTime u) + σ • profilePath s u

/-- The scale in the first step. -/
def scaleStep (σ u : ℝ) : ℝ :=
  (1 - σ) * fingerScale u + σ * profileScale u

/-- The first step of the frame: scale and angle are interpolated. -/
def firstFrame (σ u : ℝ) : ℂ × ℂ :=
  let c := (scaleStep σ u : ℂ) * exp ((((1 - σ) * fingerTurn u + σ * profileTurn u : ℝ) : ℂ) * I)
  (c, c * I)

/-- The second step of the frame: from the rotation to the sheared frame. -/
def secondFrame (σ u : ℝ) : ℂ × ℂ :=
  profileScale u • ((1 - σ) • (exp ((profileTurn u : ℂ) * I), exp ((profileTurn u : ℂ) * I) * I) +
    σ • profileFrame u)

/-- The steps are smooth. -/
theorem contDiff_steps (s : Fin 2) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => pathStep s p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => frameMap (firstFrame p.1 p.2)) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℝ => frameMap (secondFrame p.1 p.2)) := by
  have hl : ContDiff ℝ ∞ legTime := contDiff_const.mul (contDiff_id.add contDiff_const)
  have hr : ContDiff ℝ ∞ fingerScale :=
    contDiff_const.sub (contDiff_const.mul (contDiff_hump.sub contDiff_hump))
  have hT : ContDiff ℝ ∞ fingerTurn := contDiff_const.mul contDiff_rise
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.1 := contDiff_fst
  have hσ' : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - p.1 := contDiff_const.sub contDiff_fst
  have he : ∀ {θ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ θ →
      ContDiff ℝ ∞ fun p => exp ((θ p : ℂ) * I) := fun hθ =>
    ((ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp
  have hp₁ : ContDiff ℝ ∞ fun p : ℝ × ℝ => profileScale p.2 :=
    contDiff_knotRun.comp contDiff_snd
  have hp₂ : ContDiff ℝ ∞ fun p : ℝ × ℝ => profileTurn p.2 :=
    contDiff_knotRun.comp contDiff_snd
  refine ⟨(hσ'.smul (contDiff_polyRun.comp (hl.comp contDiff_snd))).add
    (hσ.smul (contDiff_knotRun.comp contDiff_snd)), ?_, ?_⟩
  · have hc := (ofRealCLM.contDiff.comp ((hσ'.mul (hr.comp contDiff_snd)).add (hσ.mul hp₁))).mul
      (he ((hσ'.mul (hT.comp contDiff_snd)).add (hσ.mul hp₂)))
    exact contDiff_frameMap.comp (hc.prodMk (hc.mul contDiff_const))
  · exact contDiff_frameMap.comp (hp₁.smul ((hσ'.smul ((he hp₂).prodMk
      ((he hp₂).mul contDiff_const))).add (hσ.smul (contDiff_knotRun.comp contDiff_snd))))

/-- The first step ends at the profile of the centre. -/
theorem pathStep_one (s : Fin 2) (u : ℝ) : pathStep s 1 u = profilePath s u := by
  simp [pathStep]

/-- **The steps begin with the move of the sheet.** -/
theorem firstStep_zero (s : Fin 2) (δ : ℂ) (u : ℝ) :
    pathStep s 0 u + frameMap (firstFrame 0 u) δ = fingerPlane s δ u := by
  simp only [pathStep, firstFrame, scaleStep, frameMap_mul_I]
  simp [fingerPlane]

/-- The second step begins where the first ends. -/
theorem secondFrame_zero (u : ℝ) : secondFrame 0 u = firstFrame 1 u := by
  simp [secondFrame, firstFrame, scaleStep, Prod.smul_def, real_smul, mul_assoc]

/-- The second step ends at the sheared frame, scaled. -/
theorem secondFrame_one (u : ℝ) : secondFrame 1 u = profileScale u • profileFrame u := by
  simp [secondFrame]

/-- The scale of the first step is positive and at most one. -/
theorem scaleStep_mem (hσ : σ ∈ Icc (0 : ℝ) 1) (u : ℝ) : scaleStep σ u ∈ Icc (1/20 : ℝ) 1 :=
  (convex_Icc _ _) (fingerScale_mem u) (profileScale_mem u) (by linarith [hσ.2]) hσ.1
    (sub_add_cancel 1 σ)

/-- **The maps of the first step are bijective.** -/
theorem firstFrame_bijective (hσ : σ ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    Function.Bijective (frameMap (firstFrame σ u)) := by
  refine frameMap_bijective (ne_of_gt ?_)
  have h := (scaleStep_mem hσ u).1
  rw [firstFrame]
  set c := (scaleStep σ u : ℂ) * exp ((((1 - σ) * fingerTurn u + σ * profileTurn u : ℝ) : ℂ) * I)
  have hc : normSq c = scaleStep σ u ^ 2 := by
    rw [← Complex.sq_norm, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_eq_abs,
      sq_abs]
  have hd : frameDet (c, c * I) = normSq c := by simp [frameDet, normSq_apply]
  rw [hd, hc]
  exact pow_pos (by linarith) 2

/-- **The maps of the second step are bijective.** -/
theorem secondFrame_bijective (hσ : σ ∈ Icc (0 : ℝ) 1) (u : ℝ) :
    Function.Bijective (frameMap (secondFrame σ u)) := by
  refine frameMap_bijective (ne_of_gt ?_)
  have hr := (profileScale_mem u).1
  by_cases hu : 4/5 < u ∧ u < 9/10
  · obtain ⟨q, w, ⟨hφ₀, hφ₁⟩, hF, hdet, hA, hB, -, -⟩ := exists_quarter hu.1.le hu.2.le
    set φ := profileTurn u - q * (Real.pi / 2)
    have he : exp ((profileTurn u : ℂ) * I) = I ^ q * exp ((φ : ℂ) * I) := by
      conv_rhs => arg 1; rw [← exp_pi_div_two_mul_I]
      rw [← exp_nat_mul, ← exp_add]
      simp [φ]
      ring_nf
    have hsec : secondFrame σ u =
        ((profileScale u : ℂ) * I ^ q * ((1 - σ : ℝ) * exp ((φ : ℂ) * I) + (σ : ℝ) * w.1),
          (profileScale u : ℂ) * I ^ q *
            ((1 - σ : ℝ) * (exp ((φ : ℂ) * I) * I) + (σ : ℝ) * w.2)) := by
      rw [secondFrame, hF, he]
      refine Prod.ext ?_ ?_ <;> simp [real_smul] <;> ring
    rw [hsec, frameDet_mul ((profileScale u : ℂ) * I ^ q)
      ((1 - σ : ℝ) * exp ((φ : ℂ) * I) + (σ : ℝ) * w.1,
        (1 - σ : ℝ) * (exp ((φ : ℂ) * I) * I) + (σ : ℝ) * w.2)]
    refine mul_pos (normSq_pos.2 (mul_ne_zero (ofReal_ne_zero.2 (by linarith))
      (pow_ne_zero _ I_ne_zero))) ?_
    have hc : 0 ≤ Real.cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hφ₁⟩
    have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ₀ (by linarith [Real.pi_pos])
    rw [frameDet] at hdet
    simp [frameDet, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have h := mul_nonneg (mul_nonneg hσ.1 (sub_nonneg.2 hσ.2))
      (add_nonneg (mul_nonneg hc hA) (mul_nonneg hs hB))
    have h2 : 0 < (1 - σ) ^ 2 + σ ^ 2 := by nlinarith
    nlinarith [Real.sin_sq_add_cos_sq φ]
  · obtain ⟨he, hF⟩ := profileTurn_still (u := u) (by
      rcases not_and_or.1 hu with h | h
      exacts [Or.inl (not_lt.1 h), Or.inr (not_lt.1 h)])
    rw [secondFrame, he, hF, one_mul, ← add_smul, sub_add_cancel, one_smul]
    simp [frameDet]
    nlinarith

/-- Far out both steps leave the bore in place. -/
theorem steps_still (σ : ℝ) (h : 1 ≤ u ^ 2) :
    pathStep s σ u = ⟨movingCentre s, 0⟩ ∧ frameMap (firstFrame σ u) = ContinuousLinearMap.id ℝ ℂ ∧
      frameMap (secondFrame σ u) = ContinuousLinearMap.id ℝ ℂ := by
  have hu : u ≤ -4/5 ∨ 9/10 ≤ u := by
    rcases le_or_gt u 0 with h' | h'
    · exact Or.inl (by nlinarith)
    · exact Or.inr (by nlinarith)
  have hu' : u ≤ 4/5 ∨ 9/10 ≤ u := hu.imp (fun h => h.trans (by norm_num)) id
  obtain ⟨hl, he₀⟩ := finger_still (s := s) hu
  obtain ⟨he₁, hF⟩ := profileTurn_still hu'
  have hid : frameMap ((1 : ℂ), I) = ContinuousLinearMap.id ℝ ℂ := by
    refine ContinuousLinearMap.ext fun d => ?_
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [pathStep, profilePath_eq_centre (hu.imp id fun h => by linarith),
      show polyRun (fingerPoint s) 7 (legTime u) = ⟨movingCentre s, 0⟩ from sub_eq_zero.1 hl,
      ← add_smul, sub_add_cancel, one_smul]
  · have hexp : exp ((((1 - σ) * fingerTurn u + σ * profileTurn u : ℝ) : ℂ) * I) = 1 := by
      rcases hu with h' | h'
      · rw [fingerTurn_eq_zero (by linarith), profileTurn,
          knotRun_of_le turnTime_lt (by norm_num [turnTime]; linarith)]
        simp [turnStop]
      · rw [fingerTurn, rise, hump_eq_zero (by norm_num) h', profileTurn,
          knotRun_of_ge turnTime_lt (by norm_num [turnTime]; linarith)]
        refine Eq.trans ?_ (exp_int_mul_two_pi_mul_I 2)
        congr 1
        norm_num [turnStop]
        ring
    rw [firstFrame, hexp, scaleStep, fingerScale_eq_one h, profileScale_eq_one h]
    simp [hid]
  · rw [secondFrame, he₁, hF, profileScale_eq_one h, one_mul, one_smul, ← add_smul,
      sub_add_cancel, one_smul, hid]

/-- The path of the first step lies on the path of the finger. -/
theorem exists_pathStep_eq (hσ : σ ∈ Icc (0 : ℝ) 1) (s : Fin 2) (u : ℝ) :
    ∃ t, pathStep s σ u = polyRun (fingerPoint s) 7 t := by
  by_cases hu : u ≤ -4/5 ∨ 4/5 ≤ u
  · refine ⟨legTime u, ?_⟩
    have : polyRun (fingerPoint s) 7 (legTime u) = ⟨movingCentre s, 0⟩ := by
      rcases hu with h | h
      · exact polyRun_of_nonpos (by rw [legTime]; linarith)
      · exact polyRun_of_le (by rw [legTime]; push_cast; linarith)
    rw [pathStep, profilePath_eq_centre hu, this, ← add_smul, sub_add_cancel, one_smul]
  rw [not_or, not_le, not_le] at hu
  have hx : 0 ≤ legTime u := by rw [legTime]; linarith
  have hk : ⌊legTime u⌋₊ < 7 := (Nat.floor_lt hx).2 (by rw [legTime]; push_cast; linarith)
  have h₀ := Nat.floor_le hx
  have h₁ := (Nat.lt_floor_add_one (legTime u)).le
  set k := ⌊legTime u⌋₊
  have hmem : pathStep s σ u ∈ segment ℝ (fingerPoint s k) (fingerPoint s (k + 1)) := by
    refine (convex_segment _ _) ?_
      (profilePath_mem_segment hk (by rw [legTime] at h₀; linarith)
        (by rw [legTime] at h₁; linarith))
      (by linarith [hσ.2]) hσ.1 (sub_add_cancel 1 σ)
    rw [polyRun_eq_of_mem hk h₀ h₁, segment_eq_image']
    exact ⟨_, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩, rfl⟩
  obtain ⟨a, ha, e⟩ := (segment_eq_image' ℝ _ _).subset hmem
  obtain ⟨x, hx', hxa⟩ := intermediate_value_Icc zero_le_one
    Real.smoothTransition.continuous.continuousOn
    (by simpa using ha : a ∈ Icc (Real.smoothTransition 0) (Real.smoothTransition 1))
  refine ⟨(k : ℝ) + x, ?_⟩
  rw [polyRun_eq_of_mem hk (by linarith [hx'.1]) (by linarith [hx'.2]), add_sub_cancel_left, hxa]
  exact e.symm

/-- A point near the path of the finger, or in the hole of the moving bore, is a possible image of
that bore. -/
theorem image_dichotomy {p : ℂ} (h : (∃ t, ‖p - polyRun (fingerPoint s) 7 t‖ ≤ 1/4) ∨
      pairSheet.holeQ (SheetData.boreHole (movingBore s)) (planePoint p) < 4) :
    pairSheet.holeQ (SheetData.boreHole (movingBore s)) (planePoint p) < 4 ∨
      (pairSheet.corePlanar (planePoint p) = 1 ∧
        ∀ j, movingBore s ≠ j → 4 ≤ pairSheet.holeQ (SheetData.boreHole j) (planePoint p)) := by
  rcases h with ⟨t, ht⟩ | h
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := finger_safe ht
    refine Or.inr ⟨holed_eq_one (by norm_num) (fun _ => by norm_num) h₁ fun j => ?_, fun j hj => ?_⟩
    · fin_cases j
      exacts [h₂, h₃]
    · rw [boreHole_of_ne (s := s) hj.symm]
      exact h₄
  · exact Or.inl h

/-- The offsets of a point of the moving bore. -/
theorem offset_bounds {q : ℂ}
    (hq : pairSheet.holeQ (SheetData.boreHole (movingBore s)) (planePoint q) < 4) :
    |(q - ⟨movingCentre s, 0⟩).re| < 4 ∧ |(q - ⟨movingCentre s, 0⟩).im| < 1 := by
  have hb := hole_bounds hq
  fin_cases s <;> simp [movingBore, SheetData.boreHole, planePoint, movingCentre] at hb ⊢ <;>
    exact hb

/-- A centre offset by less than one lies in the hole of the moving bore. -/
theorem hole_lt_of_norm_lt {d : ℂ} (hd : ‖d‖ < 1) :
    pairSheet.holeQ (SheetData.boreHole (movingBore s))
      (planePoint (⟨movingCentre s, 0⟩ + d)) < 4 := by
  have h := Complex.sq_norm d ▸ (pow_lt_one₀ (norm_nonneg d) hd two_ne_zero)
  rw [normSq_apply] at h
  fin_cases s <;>
    simp [movingBore, SheetData.boreHole, planePoint, movingCentre, SheetData.holeQ, pairSheet,
      div_pow] <;> nlinarith

/-- In the middle the offsets are shrunk to at most a quarter, and at the turns to less than one. -/
theorem hole_lt_of_scaled {q : ℂ} {r : ℝ} (hr : 0 ≤ r ∧ r ≤ 1)
    (hq : pairSheet.holeQ (SheetData.boreHole (movingBore s)) (planePoint q) < 4) :
    pairSheet.holeQ (SheetData.boreHole (movingBore s))
      (planePoint (⟨movingCentre s, 0⟩ + (r : ℂ) * (q - ⟨movingCentre s, 0⟩))) < 4 := by
  refine lt_of_le_of_lt ?_ hq
  have hc : pairSheet.centre (SheetData.boreHole (movingBore s)) = (movingCentre s, 0) := by
    fin_cases s <;> rfl
  simp only [SheetData.holeQ, hc, planePoint, add_re, add_im, mul_re, mul_im, ofReal_re,
    ofReal_im, sub_re, sub_im, zero_mul, sub_zero, zero_add, add_sub_cancel_left, mul_div_assoc,
    add_zero]
  rw [mul_pow, mul_pow, ← mul_add]
  exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) (pow_le_one₀ hr.1 hr.2)

variable {q : ℂ}

/-- **The images of the bore in the first step.** -/
theorem firstStep_image (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hq : pairSheet.holeQ (SheetData.boreHole (movingBore s)) (planePoint q) < 4) :
    let p := pathStep s σ u + frameMap (firstFrame σ u) (q - ⟨movingCentre s, 0⟩)
    pairSheet.holeQ (SheetData.boreHole (movingBore s)) (planePoint p) < 4 ∨
      (pairSheet.corePlanar (planePoint p) = 1 ∧
        ∀ j, movingBore s ≠ j → 4 ≤ pairSheet.holeQ (SheetData.boreHole j) (planePoint p)) := by
  intro p
  refine image_dichotomy ?_
  have hp : p = pathStep s σ u + (scaleStep σ u : ℂ) *
      exp ((((1 - σ) * fingerTurn u + σ * profileTurn u : ℝ) : ℂ) * I) *
      (q - ⟨movingCentre s, 0⟩) := by
    simp only [p, firstFrame, frameMap_mul_I]
  by_cases hu : -4/5 ≤ u ∧ u ≤ 9/10
  · obtain ⟨t, ht⟩ := exists_pathStep_eq hσ s u
    refine Or.inl ⟨t, ?_⟩
    obtain ⟨h₁, h₂⟩ := offset_bounds hq
    rw [hp, ← ht, add_sub_cancel_left, norm_mul, norm_mul, norm_exp_ofReal_mul_I, mul_one,
      norm_real, Real.norm_eq_abs, scaleStep, fingerScale_middle hu.1 hu.2,
      profileScale_middle hu.1 hu.2, ← add_mul, sub_add_cancel, one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1/20)]
    nlinarith [norm_le_abs_re_add_abs_im (q - ⟨movingCentre s, 0⟩)]
  · refine Or.inr ?_
    have hu' : u ≤ -4/5 ∨ 9/10 ≤ u := by
      rcases not_and_or.1 hu with h | h
      exacts [Or.inl (not_le.1 h).le, Or.inr (not_le.1 h).le]
    obtain ⟨hl, -⟩ := finger_still (s := s) hu'
    have hpath : pathStep s σ u = ⟨movingCentre s, 0⟩ := by
      rw [pathStep, profilePath_eq_centre (hu'.imp id fun h => by linarith),
        show polyRun (fingerPoint s) 7 (legTime u) = ⟨movingCentre s, 0⟩ from sub_eq_zero.1 hl,
        ← add_smul, sub_add_cancel, one_smul]
    have hexp : exp ((((1 - σ) * fingerTurn u + σ * profileTurn u : ℝ) : ℂ) * I) = 1 := by
      rcases hu' with h' | h'
      · rw [fingerTurn_eq_zero (by linarith), profileTurn,
          knotRun_of_le turnTime_lt (by norm_num [turnTime]; linarith)]
        simp [turnStop]
      · rw [fingerTurn, rise, hump_eq_zero (by norm_num) h', profileTurn,
          knotRun_of_ge turnTime_lt (by norm_num [turnTime]; linarith)]
        refine Eq.trans ?_ (exp_int_mul_two_pi_mul_I 2)
        congr 1
        norm_num [turnStop]
        ring
    rw [hp, hpath, hexp, mul_one]
    obtain ⟨h₀, h₁⟩ := scaleStep_mem hσ u
    exact hole_lt_of_scaled ⟨by linarith, h₁⟩ hq

/-- **The images of the bore in the second step.** -/
theorem secondStep_image (hσ : σ ∈ Icc (0 : ℝ) 1)
    (hq : pairSheet.holeQ (SheetData.boreHole (movingBore s)) (planePoint q) < 4) :
    let p := pathStep s 1 u + frameMap (secondFrame σ u) (q - ⟨movingCentre s, 0⟩)
    pairSheet.holeQ (SheetData.boreHole (movingBore s)) (planePoint p) < 4 ∨
      (pairSheet.corePlanar (planePoint p) = 1 ∧
        ∀ j, movingBore s ≠ j → 4 ≤ pairSheet.holeQ (SheetData.boreHole j) (planePoint p)) := by
  intro p
  by_cases hu : 4/5 < u ∧ u < 9/10
  · refine image_dichotomy (Or.inr ?_)
    obtain ⟨k, w, -, hF, -, -, -, hw₁, hw₂⟩ := exists_quarter hu.1.le hu.2.le
    have hpath : pathStep s 1 u = ⟨movingCentre s, 0⟩ := by
      simp [pathStep, profilePath_eq_centre (Or.inr hu.1.le)]
    obtain ⟨h₁, h₂⟩ := offset_bounds hq
    set d := q - ⟨movingCentre s, 0⟩
    show pairSheet.holeQ _ (planePoint (pathStep s 1 u + _)) < 4
    rw [hpath]
    refine hole_lt_of_norm_lt ?_
    set e := exp ((profileTurn u : ℂ) * I)
    have hcol : ∀ a b : ℂ, ‖a‖ ≤ 2 → ‖b‖ ≤ 2 →
        ‖(d.re : ℝ) • a + (d.im : ℝ) • b‖ ≤ 10 := fun a b ha hb => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      nlinarith [norm_nonneg a, norm_nonneg b, abs_nonneg d.re, abs_nonneg d.im]
    have he : ‖e‖ = 1 := norm_exp_ofReal_mul_I _
    have hI : ∀ (k : ℕ), ‖(I : ℂ) ^ k‖ = 1 := fun k => by simp
    have e₁ : frameMap (secondFrame σ u) d = profileScale u •
        ((1 - σ) • ((d.re : ℝ) • e + (d.im : ℝ) • (e * I)) +
          σ • ((d.re : ℝ) • (I ^ k * w.1) + (d.im : ℝ) • (I ^ k * w.2))) := by
      simp [secondFrame, hF, e]
      ring
    rw [e₁, norm_smul, profileScale_middle (by linarith [hu.1]) hu.2.le, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1/20)]
    have h := (norm_add_le ((1 - σ) • ((d.re : ℝ) • e + (d.im : ℝ) • (e * I)))
      (σ • ((d.re : ℝ) • (I ^ k * w.1) + (d.im : ℝ) • (I ^ k * w.2))))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 hσ.2), abs_of_nonneg hσ.1] at h
    have a₁ := mul_le_mul_of_nonneg_left
      (hcol e (e * I) (by rw [he]; norm_num) (by simp [he])) (sub_nonneg.2 hσ.2)
    have a₂ := mul_le_mul_of_nonneg_left
      (hcol (I ^ k * w.1) (I ^ k * w.2) (by rw [norm_mul, hI, one_mul]; exact hw₁)
        (by rw [norm_mul, hI, one_mul]; exact hw₂)) hσ.1
    linarith
  · obtain ⟨he, hF⟩ := profileTurn_still (u := u) (by
      rcases not_and_or.1 hu with h | h
      exacts [Or.inl (not_lt.1 h), Or.inr (not_lt.1 h)])
    have e : secondFrame σ u = firstFrame 1 u := by
      rw [← secondFrame_zero, secondFrame, secondFrame, he, hF, one_mul]
      simp
      ring
    simp only [p, e]
    exact firstStep_image ⟨zero_le_one, le_rfl⟩ hq

end FarFloer.HaydenSundberg

end
