/-
A diffeomorphism of three-space which bends vertical lines into hanging arcs.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Vertical lines bent into hanging arcs

In coordinates in which the pairs of feet are at `i + 3/4` and `i + 5/4`, a composite of four
shears carries the vertical line over a left foot to an arc which hangs down from that foot and
runs up to the right one.  Its left leg stays in the plane of the feet, and the line is
parametrised so that the arc is run between the parameters `0` and `1`.  Near the left legs the
map only moves the points along the second axis, towards the back where it is over a right foot,
so a braid of the lines becomes one of the left legs which passes behind all right legs.

## Main definitions

* `FiniteTypeFoundations.LineCap.bend`, `unbend`: the map and its inverse.
* `FiniteTypeFoundations.LineCap.legPoint`: the arcs.
-/

open Set MeasureTheory
open Real (smoothTransition)
open scoped ContDiff

noncomputable section

namespace FiniteTypeFoundations.LineCap

/-! ### The ramp -/

/-- The primitive of the smooth transition which vanishes before zero. -/
def ramp (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, smoothTransition t

theorem hasDerivAt_ramp (u : ℝ) : HasDerivAt ramp (smoothTransition u) u :=
  (Real.smoothTransition.continuous.integral_hasStrictDerivAt 0 u).hasDerivAt

@[fun_prop]
theorem contDiff_ramp : ContDiff ℝ ∞ ramp := by
  refine contDiff_infty_iff_deriv.2 ⟨fun u => (hasDerivAt_ramp u).differentiableAt, ?_⟩
  rw [funext fun u => (hasDerivAt_ramp u).deriv]
  exact Real.smoothTransition.contDiff

theorem ramp_of_nonpos {u : ℝ} (h : u ≤ 0) : ramp u = 0 := by
  rw [ramp, intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht =>
    Real.smoothTransition.zero_of_nonpos ?_, intervalIntegral.integral_zero]
  rw [uIcc_of_ge h] at ht
  exact ht.2

theorem ramp_one : ramp 1 = 1 / 2 := by
  have hs : ∀ a b : ℝ, IntervalIntegrable smoothTransition volume a b := fun a b =>
    Real.smoothTransition.continuous.intervalIntegrable a b
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) smoothTransition 1
  rw [sub_self, sub_zero, intervalIntegral.integral_congr
    (g := fun t => 1 - smoothTransition t) fun t _ => Canon.smoothTransition_one_sub t,
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1) (hs 0 1),
    intervalIntegral.integral_const, smul_eq_mul] at h
  simp only [ramp]
  linarith

theorem ramp_of_one_le {u : ℝ} (h : 1 ≤ u) : ramp u = u - 1 / 2 := by
  have hs : ∀ a b : ℝ, IntervalIntegrable smoothTransition volume a b := fun a b =>
    Real.smoothTransition.continuous.intervalIntegrable a b
  rw [ramp, ← intervalIntegral.integral_add_adjacent_intervals (hs 0 1) (hs 1 u),
    intervalIntegral.integral_congr (a := 1) (g := fun _ => (1 : ℝ)) fun t ht =>
      Real.smoothTransition.one_of_one_le ?_]
  · have := ramp_one
    simp only [ramp] at this
    simp [this]
    ring
  · rw [uIcc_of_le h] at ht
    exact ht.1

theorem monotone_ramp : Monotone ramp :=
  monotone_of_deriv_nonneg (contDiff_ramp.differentiable (by simp)) fun u => by
    rw [(hasDerivAt_ramp u).deriv]
    exact Real.smoothTransition.nonneg u

theorem ramp_nonneg (u : ℝ) : 0 ≤ ramp u := by
  rcases le_total u 0 with h | h
  · exact (ramp_of_nonpos h).ge
  · exact (ramp_of_nonpos le_rfl).ge.trans (monotone_ramp h)

/-! ### The profiles -/

/-- The depth reached at the parameter `t`. -/
def bendDepth (t : ℝ) : ℝ := ramp (12 * t - 3) / 12

/-- The height gained at the depth `y`. -/
def bendRise (y : ℝ) : ℝ := 3 / 2 * ramp (4 * y - 1 / 3)

/-- The part of the way from the left foot to the right one at the depth `y`. -/
def crossOver (y : ℝ) : ℝ := smoothTransition (4 * y - 1 / 3)

/-- One near the right feet, zero near the left ones. -/
def rightSide (u : ℝ) : ℝ := smoothTransition (Real.cos (2 * Real.pi * (u - 5 / 4)) + 1 / 2)

/-- The depth of the rising line at the height `z`. -/
def rightLevel (z : ℝ) : ℝ := 17 / 24 + (z - 1) / 3

theorem bendDepth_of_le {t : ℝ} (h : t ≤ 1 / 4) : bendDepth t = 0 := by
  simp [bendDepth, ramp_of_nonpos (show 12 * t - 3 ≤ 0 by linarith)]

theorem bendDepth_of_ge {t : ℝ} (h : 1 / 3 ≤ t) : bendDepth t = t - 7 / 24 := by
  rw [bendDepth, ramp_of_one_le (show 1 ≤ 12 * t - 3 by linarith)]
  ring

theorem bendDepth_nonneg (t : ℝ) : 0 ≤ bendDepth t :=
  div_nonneg (ramp_nonneg _) (by norm_num)

theorem monotone_bendDepth : Monotone bendDepth := fun a b h =>
  div_le_div_of_nonneg_right (monotone_ramp (by linarith)) (by norm_num)

theorem bendRise_of_le {y : ℝ} (h : y ≤ 1 / 12) : bendRise y = 0 := by
  rw [bendRise, ramp_of_nonpos (show 4 * y - 1 / 3 ≤ 0 by linarith), mul_zero]

theorem bendRise_of_ge {y : ℝ} (h : 1 / 3 ≤ y) : bendRise y = 6 * y - 5 / 4 := by
  rw [bendRise, ramp_of_one_le (show 1 ≤ 4 * y - 1 / 3 by linarith)]
  ring

theorem bendRise_nonneg (y : ℝ) : 0 ≤ bendRise y :=
  mul_nonneg (by norm_num) (ramp_nonneg _)

theorem monotone_bendRise : Monotone bendRise := fun a b h =>
  mul_le_mul_of_nonneg_left (monotone_ramp (by linarith)) (by norm_num)

theorem crossOver_of_le {y : ℝ} (h : y ≤ 1 / 12) : crossOver y = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem crossOver_of_ge {y : ℝ} (h : 1 / 3 ≤ y) : crossOver y = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem rightSide_nonneg (u : ℝ) : 0 ≤ rightSide u := Real.smoothTransition.nonneg _

theorem rightSide_le_one (u : ℝ) : rightSide u ≤ 1 := Real.smoothTransition.le_one _

theorem rightSide_right (i : ℕ) : rightSide ((i : ℝ) + 5 / 4) = 1 := by
  rw [rightSide, show 2 * Real.pi * ((i : ℝ) + 5 / 4 - 5 / 4) = i * (2 * Real.pi) by ring,
    Real.cos_nat_mul_two_pi]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- Near a left foot the sign is zero. -/
theorem rightSide_of_abs_le (i : ℕ) {u : ℝ} (h : |u - ((i : ℝ) + 3 / 4)| ≤ 1 / 8) :
    rightSide u = 0 := by
  rw [rightSide, show 2 * Real.pi * (u - 5 / 4) =
    2 * Real.pi * (u - ((i : ℝ) + 3 / 4)) - Real.pi + i * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_sub_pi]
  refine Real.smoothTransition.zero_of_nonpos ?_
  have hb : |2 * Real.pi * (u - ((i : ℝ) + 3 / 4))| ≤ Real.pi / 3 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    nlinarith [Real.pi_pos, abs_nonneg (u - ((i : ℝ) + 3 / 4))]
  have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hb
  rw [Real.cos_abs, Real.cos_pi_div_three] at this
  linarith

theorem rightSide_left (i : ℕ) : rightSide ((i : ℝ) + 3 / 4) = 0 :=
  rightSide_of_abs_le i (by simp)

@[fun_prop]
theorem contDiff_bendDepth : ContDiff ℝ ∞ bendDepth :=
  (contDiff_ramp.comp (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => 12 * t - 3)).div_const 12

@[fun_prop]
theorem contDiff_bendRise : ContDiff ℝ ∞ bendRise :=
  contDiff_const.mul (contDiff_ramp.comp (by fun_prop : ContDiff ℝ ∞ fun y : ℝ => 4 * y - 1 / 3))

@[fun_prop]
theorem contDiff_crossOver : ContDiff ℝ ∞ crossOver :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun y : ℝ => 4 * y - 1 / 3)

@[fun_prop]
theorem contDiff_rightSide : ContDiff ℝ ∞ rightSide :=
  Real.smoothTransition.contDiff.comp
    (by fun_prop : ContDiff ℝ ∞ fun u : ℝ => Real.cos (2 * Real.pi * (u - 5 / 4)) + 1 / 2)

@[fun_prop]
theorem contDiff_rightLevel : ContDiff ℝ ∞ rightLevel := by
  unfold rightLevel
  fun_prop

theorem hasDerivAt_bendDepth (t : ℝ) :
    HasDerivAt bendDepth (smoothTransition (12 * t - 3)) t := by
  have h := ((hasDerivAt_ramp _).comp t (((hasDerivAt_id' t).const_mul 12).sub_const 3)).div_const
    (12 : ℝ)
  exact h.congr_deriv (by ring)

theorem hasDerivAt_bendRise (y : ℝ) :
    HasDerivAt bendRise (6 * smoothTransition (4 * y - 1 / 3)) y := by
  have h := ((hasDerivAt_ramp _).comp y
    (((hasDerivAt_id' y).const_mul 4).sub_const (1 / 3))).const_mul (3 / 2 : ℝ)
  exact h.congr_deriv (by ring)

/-! ### The map -/

/-- The depth below the middle plane of a point on its way. -/
def foldDepth (v : Space) : ℝ := bendDepth ((1 - v 2) / 3) - v 1

/-- The four shears. -/
def bend (v : Space) : Space :=
  !₂[v 0 + crossOver (foldDepth v) / 2,
    -foldDepth v +
      rightSide (v 0 + crossOver (foldDepth v) / 2) * rightLevel (v 2 + bendRise (foldDepth v)),
    v 2 + bendRise (foldDepth v)]

/-- The depth of a point before the last shear. -/
def flatDepth (v : Space) : ℝ := rightSide (v 0) * rightLevel (v 2) - v 1

/-- The four shears undone. -/
def unbend (v : Space) : Space :=
  !₂[v 0 - crossOver (flatDepth v) / 2,
    bendDepth ((1 - (v 2 - bendRise (flatDepth v))) / 3) - flatDepth v,
    v 2 - bendRise (flatDepth v)]

theorem flatDepth_bend (v : Space) : flatDepth (bend v) = foldDepth v := by
  simp [flatDepth, bend]

theorem foldDepth_unbend (v : Space) : foldDepth (unbend v) = flatDepth v := by
  simp [foldDepth, unbend]

theorem unbend_bend (v : Space) : unbend (bend v) = v := by
  ext j
  fin_cases j <;> simp [unbend, flatDepth_bend] <;> simp [bend, foldDepth]

theorem bend_unbend (v : Space) : bend (unbend v) = v := by
  ext j
  fin_cases j <;> simp [bend, foldDepth_unbend] <;> simp [unbend, flatDepth]

@[fun_prop]
theorem contDiff_bend : ContDiff ℝ ∞ bend :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [bend, foldDepth] <;> fun_prop

@[fun_prop]
theorem contDiff_unbend : ContDiff ℝ ∞ unbend :=
  contDiff_euclidean.2 fun j => by fin_cases j <;> simp [unbend, flatDepth] <;> fun_prop

theorem injective_bend : Function.Injective bend :=
  Function.LeftInverse.injective unbend_bend

/-- In front of the bend the map moves the points along the second axis alone. -/
theorem bend_of_window {v : Space} (h1 : |v 1| ≤ 1 / 12) (h2 : 1 / 4 ≤ v 2) :
    bend v = !₂[v 0, v 1 + rightSide (v 0) * rightLevel (v 2), v 2] := by
  have hk : foldDepth v = -v 1 := by simp [foldDepth, bendDepth_of_le (show (1 - v 2) / 3 ≤ 1 / 4
    by linarith)]
  have hle : foldDepth v ≤ 1 / 12 := by rw [hk]; linarith [(abs_le.1 h1).1]
  ext j
  rw [hk] at hle
  fin_cases j <;> simp [bend, crossOver_of_le hle, bendRise_of_le hle, hk]

/-! ### The arcs -/

/-- The height of the arcs at the parameter `t`. -/
def legHeight (t : ℝ) : ℝ := 1 - 3 * t + bendRise (bendDepth t)

/-- The first coordinate of an arc at the parameter `t`, from its left foot. -/
def legShift (t : ℝ) : ℝ := crossOver (bendDepth t) / 2

/-- The second coordinate of the arc at the foot `u₀` at the parameter `t`. -/
def legDepth (u₀ t : ℝ) : ℝ :=
  rightSide (u₀ + legShift t) * rightLevel (legHeight t) - bendDepth t

/-- The vertical lines go to the arcs. -/
theorem bend_line (u₀ t : ℝ) :
    bend !₂[u₀, 0, 1 - 3 * t] = !₂[u₀ + legShift t, legDepth u₀ t, legHeight t] := by
  have hk : foldDepth !₂[u₀, 0, 1 - 3 * t] = bendDepth t := by
    simp [foldDepth]
  ext j
  fin_cases j <;> simp [bend, hk, legShift, legHeight, legDepth]
  ring

theorem legShift_of_le {t : ℝ} (h : t ≤ 1 / 4) : legShift t = 0 := by
  simp [legShift, bendDepth_of_le h, crossOver_of_le]

theorem legShift_of_ge {t : ℝ} (h : 5 / 8 ≤ t) : legShift t = 1 / 2 := by
  rw [legShift, bendDepth_of_ge (by linarith), crossOver_of_ge (by linarith)]

theorem legShift_mem (t : ℝ) : legShift t ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨div_nonneg (Real.smoothTransition.nonneg _) (by norm_num),
    div_le_div_of_nonneg_right (Real.smoothTransition.le_one _) (by norm_num)⟩

theorem monotone_legShift : Monotone legShift := fun a b h =>
  div_le_div_of_nonneg_right
    (Real.smoothTransition.monotone (by linarith [monotone_bendDepth h])) (by norm_num)

theorem legHeight_of_le {t : ℝ} (h : t ≤ 1 / 4) : legHeight t = 1 - 3 * t := by
  simp [legHeight, bendDepth_of_le h, bendRise_of_le]

theorem legHeight_of_ge {t : ℝ} (h : 5 / 8 ≤ t) : legHeight t = 3 * t - 2 := by
  rw [legHeight, bendDepth_of_ge (by linarith), bendRise_of_ge (by linarith)]
  ring

/-- The right leg is in the plane of the feet. -/
theorem legDepth_right (i : ℕ) {t : ℝ} (h : 5 / 8 ≤ t) : legDepth ((i : ℝ) + 3 / 4) t = 0 := by
  rw [legDepth, legShift_of_ge h, legHeight_of_ge h, bendDepth_of_ge (by linarith),
    show (i : ℝ) + 3 / 4 + 1 / 2 = i + 5 / 4 by ring, rightSide_right, rightLevel]
  ring

/-- The left leg is in the plane of the feet. -/
theorem legDepth_left (i : ℕ) {t : ℝ} (h : t ≤ 1 / 4) : legDepth ((i : ℝ) + 3 / 4) t = 0 := by
  simp [legDepth, legShift_of_le h, bendDepth_of_le h, rightSide_left]

@[fun_prop]
theorem contDiff_legShift : ContDiff ℝ ∞ legShift :=
  (contDiff_crossOver.comp contDiff_bendDepth).div_const 2

@[fun_prop]
theorem contDiff_legHeight : ContDiff ℝ ∞ legHeight :=
  (contDiff_const.sub (contDiff_const.mul contDiff_id)).add
    (contDiff_bendRise.comp contDiff_bendDepth)

theorem hasDerivAt_legHeight (t : ℝ) :
    HasDerivAt legHeight
      (-3 + 6 * smoothTransition (4 * bendDepth t - 1 / 3) * smoothTransition (12 * t - 3)) t := by
  have h := (((hasDerivAt_id' t).const_mul 3).const_sub 1).add
    ((hasDerivAt_bendRise _).comp t (hasDerivAt_bendDepth t))
  exact h.congr_deriv (by ring)

end FiniteTypeFoundations.LineCap

end
