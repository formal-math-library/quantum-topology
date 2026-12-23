/-
The track of a closing band: a flat band joining two straight flat bands.
-/
import Canon.Lemmas.Analysis.ClosingArm
import Canon.Lemmas.Analysis.Staircase

/-!
# The track of a closing band

Two straight flat bands `(s, t) ↦ (c + M * s, y + t * a, z)` and
`(s, t) ↦ (c' + M' * s, y' + t * a', z')` of the space `ℝ × ℝ × ℝ`, both with increasing first
coordinate, are joined by the track `ClosingBand.track`: a smooth band that follows the first
one up to `s = 1/8`, reaches the plane `x = X` at `s = 1/4`, is lifted there to the height `Z`
and carried to the line `y = y'`, is let down again, and follows the second band backwards from
`s = 7/8` on.  Every change is made by a smooth step function, so that the track is immersed
along its centre line by inspection: where the first coordinate of the centre line moves, the
transverse derivative is along the second axis, and in the plane `x = X` it is along the first.

The closing band `ClosingBand.closing` is the track with its two ends replaced by arms
(`ClosingBand.IsArm`; the arms of `Canon.Lemmas.Analysis.ClosingArm` are arms), which connect
it with two band germs on the wall `x = x₀`.

## Main definitions

* `ClosingBand.track`, `ClosingBand.closing`: the track and the closing band.
* `ClosingBand.IsArm A x₀ κ u c M y z a`: the map `A` is an arm from the wall `x = x₀` to the
  straight flat band `ClosingBand.rad c M y z a`.
* `ClosingBand.half`: the centre line of the closing band on the first half of its parameters.

## Main results

* `ClosingBand.closing_of_le`, `ClosingBand.closing_of_ge`: near its ends the closing band is
  the two arms.
* `ClosingBand.closing_one_sub`: the closing band read backwards is the closing band of the two
  arms exchanged; `ClosingBand.closing_zero`, `ClosingBand.closing_zero_of_ge`: its centre line
  consists of two halves.
* `ClosingBand.half_of_lt`, `ClosingBand.half_of_ge`, `ClosingBand.half_fst_lt`,
  `ClosingBand.half_snd_snd_lt`, `ClosingBand.half_snd_eq_or_le`, `ClosingBand.half_inj`,
  `ClosingBand.eq_half_of_half_eq_half`: where the halves are; these facts separate the centre
  lines of a system of closing bands.
* `ClosingBand.injective_fderiv_closing`: the closing band is immersed along its centre line.
-/

open Set Function
open scoped ContDiff Topology

noncomputable section

namespace ClosingBand

open SmoothReparam

/-! ### Smooth steps -/

/-- The smooth step read backwards is one minus the smooth step between the reflected ends. -/
theorem step_one_sub {a b : ℝ} (hab : a < b) (s : ℝ) :
    step a b (1 - s) = 1 - step (1 - b) (1 - a) s := by
  have h : b - a ≠ 0 := (sub_pos.2 hab).ne'
  have e : (s - (1 - b)) / (1 - a - (1 - b)) = 1 - (1 - s - a) / (b - a) := by
    have h' : 1 - a - (1 - b) = b - a := by ring
    rw [h']
    field_simp
    ring
  rw [step, step, e, Real.smoothTransition_one_sub]
  ring

/-- The smooth step has positive derivative strictly between its two ends. -/
theorem deriv_step_pos {a b s : ℝ} (hab : a < b) (h1 : a < s) (h2 : s < b) :
    0 < deriv (step a b) s := by
  have hba : 0 < b - a := sub_pos.2 hab
  have h : HasDerivAt (step a b) (deriv Real.smoothTransition ((s - a) / (b - a)) *
      (1 / (b - a))) s := by
    have hst : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition ((s - a) / (b - a)))
        ((s - a) / (b - a)) :=
      (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt
    have hin : HasDerivAt (fun t : ℝ => (t - a) / (b - a)) (1 / (b - a)) s :=
      ((hasDerivAt_id s).sub_const a).div_const (b - a)
    exact hst.comp s hin
  rw [h.deriv]
  exact mul_pos (Real.deriv_smoothTransition_pos (div_pos (by linarith) hba)
    ((div_lt_one hba).2 (by linarith))) (by positivity)

/-- The smooth step increases strictly between its two ends. -/
theorem step_lt_step {a b s s' : ℝ} (hab : a < b) (hs : a ≤ s) (hs' : s' ≤ b) (h : s < s') :
    step a b s < step a b s' := by
  have hba : 0 < b - a := sub_pos.2 hab
  exact Real.smoothTransition_lt_of_lt (div_nonneg (by linarith) hba.le)
    ((div_le_one hba).2 (by linarith)) (div_lt_div_of_pos_right (by linarith) hba)

/-- The smooth step is less than `1` before its upper end. -/
theorem step_lt_one {a b s : ℝ} (hab : a < b) (hs : s < b) : step a b s < 1 :=
  Real.smoothTransition.lt_one_of_lt_one ((div_lt_one (sub_pos.2 hab)).2 (by linarith))

/-- The smooth step is less than `1 / 2` before the midpoint of its two ends. -/
theorem step_lt_half {a b s : ℝ} (hab : a < b) (hs : s < (a + b) / 2) : step a b s < 1 / 2 := by
  apply Real.smoothTransition_lt_half
  rw [div_lt_iff₀ (sub_pos.2 hab)]
  linarith

/-- The smooth step is more than `1 / 2` after the midpoint of its two ends. -/
theorem half_lt_step {a b s : ℝ} (hab : a < b) (hs : (a + b) / 2 < s) : 1 / 2 < step a b s := by
  apply Real.half_lt_smoothTransition
  rw [lt_div_iff₀ (sub_pos.2 hab)]
  linarith

/-- The smooth step is at least `1 / 2` from the midpoint of its two ends on. -/
theorem half_le_step {a b s : ℝ} (hab : a < b) (hs : (a + b) / 2 ≤ s) : 1 / 2 ≤ step a b s := by
  rcases hs.eq_or_lt with h | h
  · have e : (s - a) / (b - a) = 1 / 2 := by
      rw [← h]
      field_simp [(sub_pos.2 hab).ne']
      ring
    rw [step, e, Real.smoothTransition_half]
  · exact (half_lt_step hab h).le

/-- The smooth step is at most `1 / 2` up to the midpoint of its two ends. -/
theorem step_le_half {a b s : ℝ} (hab : a < b) (hs : s ≤ (a + b) / 2) : step a b s ≤ 1 / 2 := by
  rcases hs.eq_or_lt with h | h
  · have e : (s - a) / (b - a) = 1 / 2 := by
      rw [h]
      field_simp [(sub_pos.2 hab).ne']
      ring
    rw [step, e, Real.smoothTransition_half]
  · exact (step_lt_half hab h).le

/-! ### The track -/

/-- The straight flat band `(s, t) ↦ (c + M * s, y + t * a, z)`. -/
def rad (c M y z a : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ := (c + M * q.1, y + q.2 * a, z)

/-- The first coordinate of the centre line of the track: it follows `c + M * s` up to `1/8`,
rises to `X` before `1/4`, stays there up to `3/4` and comes down to follow `c' + M' * (1 - s)`
from `7/8` on. -/
def trackX (X c M c' M' s : ℝ) : ℝ :=
  X - (1 - step (1 / 8) (1 / 4) s) * (X - (c + M * s)) -
    (1 - step (1 / 8) (1 / 4) (1 - s)) * (X - (c' + M' * (1 - s)))

/-- The third coordinate of the centre line of the track: `z` up to `3/16`, `Z` between `7/16`
and `9/16`, and `z'` from `13/16` on. -/
def trackZ (Z z z' s : ℝ) : ℝ :=
  Z - (1 - step (3 / 16) (7 / 16) s) * (Z - z) - (1 - step (3 / 16) (7 / 16) (1 - s)) * (Z - z')

/-- The second coordinate of the centre line of the track: `y` up to `5/16` and `y'` from
`11/16` on. -/
def trackY (y y' s : ℝ) : ℝ := y + step (5 / 16) (11 / 16) s * (y' - y)

/-- The first coordinate of the transverse derivative of the track: `0` up to `3/16` and from
`13/16` on, `1` between `1/4` and `3/4`. -/
def trackNx (s : ℝ) : ℝ := step (3 / 16) (1 / 4) s * step (3 / 16) (1 / 4) (1 - s)

/-- The second coordinate of the transverse derivative of the track: `a` up to `3/8` and `a'`
from `5/8` on. -/
def trackNy (a a' s : ℝ) : ℝ := a + step (3 / 8) (5 / 8) s * (a' - a)

/-- The track from the straight flat band `rad c M y z a` to the straight flat band
`rad c' M' y' z' a'` run backwards: out to the plane `x = X`, up to the height `Z`, across,
down and back. -/
def track (X Z c M y z a c' M' y' z' a' : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (trackX X c M c' M' q.1 + q.2 * trackNx q.1, trackY y y' q.1 + q.2 * trackNy a a' q.1,
    trackZ Z z z' q.1)

/-- The closing band: the track, corrected near its two ends by the arms `A` and `A'`. -/
def closing (A A' : ℝ × ℝ → ℝ × ℝ × ℝ) (X Z c M y z a c' M' y' z' a' : ℝ) (q : ℝ × ℝ) :
    ℝ × ℝ × ℝ :=
  track X Z c M y z a c' M' y' z' a' q + (A q - rad c M y z a q) +
    (A' (1 - q.1, q.2) - rad c' M' y' z' a' (1 - q.1, q.2))

variable {A A' : ℝ × ℝ → ℝ × ℝ × ℝ} {X Z c M y z a c' M' y' z' a' : ℝ}

/-- The track is smooth. -/
theorem contDiff_track : ContDiff ℝ ∞ (track X Z c M y z a c' M' y' z' a') := by
  unfold track trackX trackY trackZ trackNx trackNy
  have h : ∀ a b : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => step a b q.1 := fun a b =>
    (contDiff_step a b).comp contDiff_fst
  have h' : ∀ a b : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => step a b (1 - q.1) := fun a b =>
    (contDiff_step a b).comp (contDiff_const.sub contDiff_fst)
  have h1 := h (1 / 8) (1 / 4)
  have h2 := h' (1 / 8) (1 / 4)
  have h3 := h (3 / 16) (7 / 16)
  have h4 := h' (3 / 16) (7 / 16)
  have h5 := h (5 / 16) (11 / 16)
  have h6 := h (3 / 16) (1 / 4)
  have h7 := h' (3 / 16) (1 / 4)
  have h8 := h (3 / 8) (5 / 8)
  fun_prop

/-- The straight flat band is smooth. -/
theorem contDiff_rad : ContDiff ℝ ∞ (rad c M y z a) := by
  unfold rad
  fun_prop

/-- The closing band of two smooth arms is smooth. -/
theorem contDiff_closing (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') :
    ContDiff ℝ ∞ (closing A A' X Z c M y z a c' M' y' z' a') := by
  have hr : ContDiff ℝ ∞ fun q : ℝ × ℝ => ((1 : ℝ) - q.1, q.2) := by fun_prop
  exact (contDiff_track.add (hA.sub contDiff_rad)).add
    ((hA'.comp hr).sub (contDiff_rad.comp hr))

/-- The track read backwards is the track of the two bands exchanged. -/
theorem track_one_sub (s t : ℝ) :
    track X Z c M y z a c' M' y' z' a' (1 - s, t) = track X Z c' M' y' z' a' c M y z a (s, t) := by
  have e : (1 : ℝ) - (1 - s) = s := by ring
  have h1 : step (5 / 16) (11 / 16) (1 - s) = 1 - step (5 / 16) (11 / 16) s := by
    rw [step_one_sub (by norm_num)]
    norm_num
  have h2 : step (3 / 8) (5 / 8) (1 - s) = 1 - step (3 / 8) (5 / 8) s := by
    rw [step_one_sub (by norm_num)]
    norm_num
  simp only [track, trackX, trackY, trackZ, trackNx, trackNy, e]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only
    ring
  · simp only
    rw [h1, h2]
    ring
  · simp only
    ring

/-- The closing band read backwards is the closing band of the two ends exchanged. -/
theorem closing_one_sub (s t : ℝ) :
    closing A A' X Z c M y z a c' M' y' z' a' (1 - s, t) =
      closing A' A X Z c' M' y' z' a' c M y z a (s, t) := by
  have e : (1 : ℝ) - (1 - s) = s := by ring
  simp only [closing, track_one_sub, e]
  abel

/-! ### The closing band on the first half of its parameters -/

/-- The map `A` is an arm from the wall `x = x₀` to the straight flat band `rad c M y z a`: it
is smooth, it is the straight band from `6 * u` on, it is immersed along its centre line, the
first coordinate of the centre line increases from `x₀`, and the other two coordinates stay
within `κ` of `y` and `z`. -/
def IsArm (A : ℝ × ℝ → ℝ × ℝ × ℝ) (x₀ κ u c M y z a : ℝ) : Prop :=
  ContDiff ℝ ∞ A ∧ (∀ s t, 6 * u ≤ s → A (s, t) = rad c M y z a (s, t)) ∧
    (∀ s, 0 ≤ s → Injective (fderiv ℝ A (s, 0))) ∧
    StrictMonoOn (fun s => (A (s, 0)).1) (Ici 0) ∧ (A (0, 0)).1 = x₀ ∧
    (∀ s, 0 ≤ s → |(A (s, 0)).2.1 - y| < κ ∧ |(A (s, 0)).2.2 - z| < κ) ∧ 0 < M ∧ a ≠ 0

/-- The arm of a germ is an arm. -/
theorem IsPortZone.isArm {H : ℝ × ℝ → ℝ × ℝ × ℝ} {κ u : ℝ} (h : IsPortZone H κ u)
    (hout : 0 < (fderiv ℝ H (0, 0) (1, 0)).1) :
    IsArm (arm H u) (H (0, 0)).1 κ u ((H (3 * u, 0)).1 - 2 * (tang H 0).1 * (3 * u))
      (2 * (tang H 0).1) (H (0, 0)).2.1 (H (0, 0)).2.2 (armCoef H u) := by
  have hu := h.1
  refine ⟨contDiff_arm h.2.1 u, fun s t hs => ?_, fun s hs => h.injective_fderiv_arm hs, ?_, ?_,
    fun s hs => ?_, ?_, IsPortZone.armCoef_ne_zero H u⟩
  · rw [arm_of_ge hu hs, rad]
    refine Prod.ext ?_ rfl
    simp only
    ring
  · have e : (fun s => (arm H u (s, 0)).1) = armFst H u := funext fun s => by
      rw [arm_zero hu]
      rfl
    rw [e]
    exact h.strictMonoOn_armFst
  · rw [arm_of_le hu hu.le]
  · rw [arm_zero hu]
    exact h.abs_armCore_lt hs
  · have : 0 < (tang H 0).1 := hout
    positivity

/-! ### The two ends of the closing band -/

section Ends

variable {x₀ κ u : ℝ}

/-- Up to `1 / 8` the track is the first straight flat band. -/
theorem track_of_le {s : ℝ} (hs : s ≤ 1 / 8) (t : ℝ) :
    track X Z c M y z a c' M' y' z' a' (s, t) = rad c M y z a (s, t) := by
  have h1 : step (1 / 8) (1 / 4) s = 0 := step_of_le (by norm_num) hs
  have h2 : step (1 / 8) (1 / 4) (1 - s) = 1 := step_of_ge (by norm_num) (by linarith)
  have h3 : step (3 / 16) (7 / 16) s = 0 := step_of_le (by norm_num) (by linarith)
  have h4 : step (3 / 16) (7 / 16) (1 - s) = 1 := step_of_ge (by norm_num) (by linarith)
  have h5 : step (5 / 16) (11 / 16) s = 0 := step_of_le (by norm_num) (by linarith)
  have h6 : step (3 / 16) (1 / 4) s = 0 := step_of_le (by norm_num) (by linarith)
  have h7 : step (3 / 8) (5 / 8) s = 0 := step_of_le (by norm_num) (by linarith)
  simp only [track, trackX, trackY, trackZ, trackNx, trackNy, rad, h1, h2, h3, h4, h5, h6, h7]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- Near its first end the closing band is the arm there. -/
theorem closing_of_le (hu' : 6 * u ≤ 1 / 16) (hA' : IsArm A' x₀ κ u c' M' y' z' a') {s : ℝ}
    (hs : s ≤ 1 / 8) (t : ℝ) : closing A A' X Z c M y z a c' M' y' z' a' (s, t) = A (s, t) := by
  rw [closing, track_of_le hs, hA'.2.1 (1 - s) t (by linarith)]
  abel

/-- Near its second end the closing band is the arm there, run backwards. -/
theorem closing_of_ge (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a) {s : ℝ}
    (hs : 7 / 8 ≤ s) (t : ℝ) :
    closing A A' X Z c M y z a c' M' y' z' a' (s, t) = A' (1 - s, t) := by
  rw [← closing_one_sub, closing_of_le hu' hA (by linarith)]

/-- Between the two arms the closing band is the track. -/
theorem closing_of_mem (hA : IsArm A x₀ κ u c M y z a) (hA' : IsArm A' x₀ κ u c' M' y' z' a')
    {s : ℝ} (h1 : 6 * u ≤ s) (h2 : s ≤ 1 - 6 * u) (t : ℝ) :
    closing A A' X Z c M y z a c' M' y' z' a' (s, t) =
      track X Z c M y z a c' M' y' z' a' (s, t) := by
  rw [closing, hA.2.1 s t h1, hA'.2.1 (1 - s) t (by linarith)]
  abel

end Ends

/-! ### The centre line of the closing band -/

/-- The centre line of a closing band on the first half of its parameters, in terms of the arm
`A` at its first end: the arm, pushed to the plane `x = X` between `1/8` and `1/4`, lifted to
the height `Z` between `3/16` and `7/16`, and moved towards the line `y = y'` from `5/16` on. -/
def half (A : ℝ × ℝ → ℝ × ℝ × ℝ) (X Z c M y z y' s : ℝ) : ℝ × ℝ × ℝ :=
  ((A (s, 0)).1 + step (1 / 8) (1 / 4) s * (X - (c + M * s)),
    (A (s, 0)).2.1 + step (5 / 16) (11 / 16) s * (y' - y),
    (A (s, 0)).2.2 + step (3 / 16) (7 / 16) s * (Z - z))

section Half

variable {x₀ κ u : ℝ}

/-- The centre line of the closing band on the first half of its parameters. -/
theorem closing_zero (hu' : 6 * u ≤ 1 / 16) (hA' : IsArm A' x₀ κ u c' M' y' z' a') {s : ℝ}
    (hs : s ≤ 1 / 2) :
    closing A A' X Z c M y z a c' M' y' z' a' (s, 0) = half A X Z c M y z y' s := by
  have h2 : step (1 / 8) (1 / 4) (1 - s) = 1 := step_of_ge (by norm_num) (by linarith)
  have h4 : step (3 / 16) (7 / 16) (1 - s) = 1 := step_of_ge (by norm_num) (by linarith)
  rw [closing, hA'.2.1 (1 - s) 0 (by linarith)]
  simp only [track, trackX, trackY, trackZ, rad, half, h2, h4]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

/-- The centre line of the closing band on the second half of its parameters. -/
theorem closing_zero_of_ge (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a) {s : ℝ}
    (hs : 1 / 2 ≤ s) :
    closing A A' X Z c M y z a c' M' y' z' a' (s, 0) = half A' X Z c' M' y' z' y (1 - s) := by
  rw [← closing_one_sub, closing_zero hu' hA (by linarith)]

/-- Before `1/4` the centre line has not reached the plane `x = X`, and it is near the line
through the port. -/
theorem half_of_lt (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a) (hX : c + M / 4 < X)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 4) :
    (half A X Z c M y z y' s).1 < X ∧ |(half A X Z c M y z y' s).2.1 - y| < κ := by
  obtain ⟨-, hrad, -, hmono, -, hnear, hM, -⟩ := hA
  have h5 : step (5 / 16) (11 / 16) s = 0 := step_of_le (by norm_num) (by linarith)
  refine ⟨?_, by simpa [half, h5] using (hnear s hs).1⟩
  simp only [half]
  rcases le_total s (1 / 8) with h8 | h8
  · have h1 : step (1 / 8) (1 / 4) s = 0 := step_of_le (by norm_num) h8
    have h2 : (A (s, 0)).1 ≤ (A (1 / 8, 0)).1 := hmono.monotoneOn hs (by norm_num) h8
    rw [hrad (1 / 8) 0 (by linarith)] at h2
    simp only [rad] at h2
    rw [h1]
    linarith
  · rw [hrad s 0 (by linarith)]
    simp only [rad]
    have h1 : step (1 / 8) (1 / 4) s < 1 := step_lt_one (by norm_num) hs'
    nlinarith [mul_pos (sub_pos.2 h1) (show (0 : ℝ) < X - (c + M * s) by nlinarith)]

/-- From `1/4` on the centre line lies in the plane `x = X`. -/
theorem half_of_ge (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a) {s : ℝ}
    (hs : 1 / 4 ≤ s) :
    half A X Z c M y z y' s =
      (X, y + step (5 / 16) (11 / 16) s * (y' - y), z + step (3 / 16) (7 / 16) s * (Z - z)) := by
  have h1 : step (1 / 8) (1 / 4) s = 1 := step_of_ge (by norm_num) hs
  rw [half, hA.2.1 s 0 (by linarith), h1]
  simp only [rad]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- Up to `1/4` the first coordinate of the centre line increases. -/
theorem half_fst_lt (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a) (hX : c + M / 4 < X)
    {s s' : ℝ} (hs : 0 ≤ s) (hss' : s < s') (hs' : s' ≤ 1 / 4) :
    (half A X Z c M y z y' s).1 < (half A X Z c M y z y' s').1 := by
  obtain ⟨-, hrad, -, hmono, -, -, hM, -⟩ := hA
  -- the case of two parameters on the straight part of the arm
  have key : ∀ σ σ' : ℝ, 1 / 16 ≤ σ → σ < σ' → σ' ≤ 1 / 4 →
      (half A X Z c M y z y' σ).1 < (half A X Z c M y z y' σ').1 := by
    intro σ σ' h1 h2 h3
    simp only [half]
    rw [hrad σ 0 (by linarith), hrad σ' 0 (by linarith)]
    simp only [rad]
    have hm : step (1 / 8) (1 / 4) σ ≤ step (1 / 8) (1 / 4) σ' :=
      monotone_step (by norm_num) h2.le
    have hl : step (1 / 8) (1 / 4) σ < 1 := step_lt_one (by norm_num) (by linarith)
    have hl' := step_le_one (1 / 8) (1 / 4) σ'
    have hX' : 0 < X - (c + M * σ) := by nlinarith
    have hd : 0 < M * σ' - M * σ := by nlinarith
    rcases hl'.eq_or_lt with h1' | h1'
    · rw [h1']
      nlinarith [mul_pos (sub_pos.2 hl) hX']
    · nlinarith [mul_pos hd (sub_pos.2 h1'), mul_nonneg (sub_nonneg.2 hm) hX'.le]
  -- the case of two parameters before the track leaves the arm
  have key' : ∀ σ σ' : ℝ, 0 ≤ σ → σ < σ' → σ' ≤ 1 / 8 →
      (half A X Z c M y z y' σ).1 < (half A X Z c M y z y' σ').1 := by
    intro σ σ' h1 h2 h3
    have e : step (1 / 8) (1 / 4) σ = 0 := step_of_le (by norm_num) (by linarith)
    have e' : step (1 / 8) (1 / 4) σ' = 0 := step_of_le (by norm_num) h3
    simp only [half, e, e', zero_mul, add_zero]
    exact hmono h1 (h1.trans h2.le) h2
  rcases le_or_gt s' (1 / 8) with h8 | h8
  · exact key' s s' hs hss' h8
  · rcases le_total (1 / 16) s with h16 | h16
    · exact key s s' h16 hss' hs'
    · exact (key' s (1 / 8) hs (by linarith) le_rfl).trans (key (1 / 8) s' (by norm_num) h8 hs')

/-- Off the wall the first coordinate of the centre line is larger than on the wall. -/
theorem lt_half_fst (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a) (hX : c + M / 4 < X)
    {s : ℝ} (hs : 0 < s) : x₀ < (half A X Z c M y z y' s).1 := by
  have h0 : (half A X Z c M y z y' 0).1 = x₀ := by
    have e : step (1 / 8) (1 / 4) 0 = 0 := step_of_le (by norm_num) (by norm_num)
    simp only [half, e, zero_mul, add_zero]
    exact hA.2.2.2.2.1
  rcases lt_or_ge s (1 / 4) with h | h
  · rw [← h0]
    exact half_fst_lt hu' hA hX le_rfl hs h.le
  · have h4 := half_fst_lt (Z := Z) (y' := y') hu' hA hX le_rfl (by norm_num : (0 : ℝ) < 1 / 4)
      le_rfl
    rw [h0, half_of_ge hu' hA le_rfl] at h4
    rw [half_of_ge hu' hA h]
    exact h4

/-- While the first coordinate of the centre line is in the lower half of its range, the third
coordinate is near that of the port. -/
theorem half_snd_snd_lt (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a)
    (hX : c + M / 4 < X) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 1 / 4)
    (h : (half A X Z c M y z y' s).1 ≤ (x₀ + X) / 2) :
    (half A X Z c M y z y' s).2.2 < z + κ := by
  obtain ⟨-, hrad, -, hmono, h0, hnear, hM, -⟩ := hA
  have h16 : s < 3 / 16 := by
    by_contra hcon
    rw [not_lt] at hcon
    have h1 : 1 / 2 ≤ step (1 / 8) (1 / 4) s := half_le_step (by norm_num) (by linarith)
    have h2 : x₀ < (A (s, 0)).1 := by
      rw [← h0]
      exact hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hs) (by linarith)
    simp only [half] at h
    rw [hrad s 0 (by linarith)] at h h2
    simp only [rad] at h h2
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ X - (c + M * s) by nlinarith)]
  have h3 : step (3 / 16) (7 / 16) s = 0 := step_of_le (by norm_num) h16.le
  simp only [half, h3, zero_mul, add_zero]
  linarith [(abs_lt.1 (hnear s hs).2).2]

/-- In the plane `x = X` the centre line is on the line through the port or high above it. -/
theorem half_snd_eq_or_le (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a) (hz : z < Z)
    {s : ℝ} (hs : 1 / 4 ≤ s) :
    (half A X Z c M y z y' s).2.1 = y ∨ (z + Z) / 2 ≤ (half A X Z c M y z y' s).2.2 := by
  rw [half_of_ge hu' hA hs]
  rcases le_total s (5 / 16) with h | h
  · left
    simp [step_of_le (by norm_num : (5 / 16 : ℝ) < 11 / 16) h]
  · right
    have h1 : 1 / 2 ≤ step (3 / 16) (7 / 16) s := half_le_step (by norm_num) (by linarith)
    simp only
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hz).le]

/-- In the plane `x = X` the centre line does not meet itself. -/
theorem half_inj (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a) (hz : z < Z)
    (hy : y ≠ y') {s s' : ℝ} (hs : 1 / 4 ≤ s) (hs' : 1 / 4 ≤ s') (hs2 : s ≤ 1 / 2)
    (hs2' : s' ≤ 1 / 2) (h : half A X Z c M y z y' s = half A X Z c M y z y' s') : s = s' := by
  have key : ∀ σ σ' : ℝ, 1 / 4 ≤ σ → σ < σ' → σ' ≤ 1 / 2 →
      half A X Z c M y z y' σ ≠ half A X Z c M y z y' σ' := by
    intro σ σ' h1 h2 h3 he
    rw [half_of_ge hu' hA h1, half_of_ge hu' hA (h1.trans h2.le)] at he
    have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) he
    have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) he
    simp only at e1 e2
    have e1' : step (5 / 16) (11 / 16) σ = step (5 / 16) (11 / 16) σ' :=
      mul_right_cancel₀ (sub_ne_zero.2 hy.symm) (by linarith)
    have e2' : step (3 / 16) (7 / 16) σ = step (3 / 16) (7 / 16) σ' :=
      mul_right_cancel₀ (sub_ne_zero.2 hz.ne') (by linarith)
    rcases lt_or_ge σ (7 / 16) with h7 | h7
    · rcases le_or_gt σ' (7 / 16) with h7' | h7'
      · exact (step_lt_step (by norm_num) (by linarith) h7' h2).ne e2'
      · rw [step_of_ge (by norm_num) h7'.le] at e2'
        exact (step_lt_one (by norm_num) h7).ne e2'
    · exact (step_lt_step (by norm_num) (by linarith) (by linarith) h2).ne e1'
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · exact key s s' hs h' hs2' h
  · exact key s' s hs' h' hs2 h.symm

/-- In the plane `x = X` the two halves of the centre line meet only in the middle. -/
theorem eq_half_of_half_eq_half (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a)
    (hA' : IsArm A' x₀ κ u c' M' y' z' a') (hy : y ≠ y') {s s' : ℝ} (hs : 1 / 4 ≤ s)
    (hs' : 1 / 4 ≤ s') (hs2 : s ≤ 1 / 2) (hs2' : s' ≤ 1 / 2)
    (h : half A X Z c M y z y' s = half A' X Z c' M' y' z' y s') : s = 1 / 2 ∧ s' = 1 / 2 := by
  rw [half_of_ge hu' hA hs, half_of_ge hu' hA' hs'] at h
  have e1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  simp only at e1
  have e : step (5 / 16) (11 / 16) s + step (5 / 16) (11 / 16) s' = 1 :=
    mul_right_cancel₀ (sub_ne_zero.2 hy.symm) (by linarith)
  have l1 : step (5 / 16) (11 / 16) s ≤ 1 / 2 := step_le_half (by norm_num) (by linarith)
  have l2 : step (5 / 16) (11 / 16) s' ≤ 1 / 2 := step_le_half (by norm_num) (by linarith)
  constructor
  · by_contra hne
    have := step_lt_half (a := 5 / 16) (b := 11 / 16) (s := s) (by norm_num)
      (by linarith [lt_of_le_of_ne hs2 hne])
    linarith
  · by_contra hne
    have := step_lt_half (a := 5 / 16) (b := 11 / 16) (s := s') (by norm_num)
      (by linarith [lt_of_le_of_ne hs2' hne])
    linarith

/-- The second coordinate of the centre line stays in an interval containing the second
coordinates of the two ports with a margin. -/
theorem half_snd_fst_mem {lo hi : ℝ} (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a)
    (hy : y ∈ Icc (lo + κ) (hi - κ)) (hy' : y' ∈ Icc (lo + κ) (hi - κ)) {s : ℝ} (hs : 0 ≤ s) :
    (half A X Z c M y z y' s).2.1 ∈ Ioo lo hi := by
  have hnear := (hA.2.2.2.2.2.1 s hs).1
  have hκ : 0 < κ := (abs_nonneg _).trans_lt hnear
  rcases le_total s (5 / 16) with h | h
  · have h5 : step (5 / 16) (11 / 16) s = 0 := step_of_le (by norm_num) h
    simp only [half, h5, zero_mul, add_zero]
    rw [abs_lt] at hnear
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · rw [half_of_ge hu' hA (by linarith)]
    have h0 := step_nonneg (5 / 16) (11 / 16) s
    have h1 := step_le_one (5 / 16) (11 / 16) s
    simp only
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy.1),
        mul_nonneg h0 (sub_nonneg.2 hy'.1)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy.2),
        mul_nonneg h0 (sub_nonneg.2 hy'.2)]

end Half

/-! ### The closing band is immersed along its centre line -/

/-- The transverse derivative of the track along its centre line. -/
theorem hasDerivAt_track_snd (s : ℝ) :
    HasDerivAt (fun t => track X Z c M y z a c' M' y' z' a' (s, t))
      (trackNx s, trackNy a a' s, 0) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => trackX X c M c' M' s + t * trackNx s) (trackNx s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (trackNx s)).const_add (trackX X c M c' M' s)
  have h2 : HasDerivAt (fun t : ℝ => trackY y y' s + t * trackNy a a' s) (trackNy a a' s) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (trackNy a a' s)).const_add (trackY y y' s)
  exact h1.prodMk (h2.prodMk (hasDerivAt_const (0 : ℝ) (trackZ Z z z' s)))

/-- The velocity of the centre line of the track before `9 / 16`. -/
theorem hasDerivAt_track_fst {s : ℝ} (hs : s < 9 / 16) :
    HasDerivAt (fun σ => track X Z c M y z a c' M' y' z' a' (σ, 0))
      (deriv (step (1 / 8) (1 / 4)) s * (X - (c + M * s)) + (1 - step (1 / 8) (1 / 4) s) * M,
        deriv (step (5 / 16) (11 / 16)) s * (y' - y),
        deriv (step (3 / 16) (7 / 16)) s * (Z - z)) s := by
  have hp := hasDerivAt_step (1 / 8) (1 / 4) s
  have hq := hasDerivAt_step (5 / 16) (11 / 16) s
  have hr := hasDerivAt_step (3 / 16) (7 / 16) s
  have h1 : HasDerivAt (fun σ : ℝ => X - (1 - step (1 / 8) (1 / 4) σ) * (X - (c + M * σ)))
      (deriv (step (1 / 8) (1 / 4)) s * (X - (c + M * s)) + (1 - step (1 / 8) (1 / 4) s) * M)
      s := by
    have h := ((((hasDerivAt_const s (1 : ℝ)).sub hp).mul
      ((((hasDerivAt_id s).const_mul M).const_add c).const_sub X)).const_sub X)
    exact h.congr_deriv (by simp; ring)
  have h2 : HasDerivAt (fun σ : ℝ => y + step (5 / 16) (11 / 16) σ * (y' - y))
      (deriv (step (5 / 16) (11 / 16)) s * (y' - y)) s := (hq.mul_const (y' - y)).const_add y
  have h3 : HasDerivAt (fun σ : ℝ => Z - (1 - step (3 / 16) (7 / 16) σ) * (Z - z))
      (deriv (step (3 / 16) (7 / 16)) s * (Z - z)) s := by
    have h := (((hasDerivAt_const s (1 : ℝ)).sub hr).mul_const (Z - z)).const_sub Z
    exact h.congr_deriv (by simp)
  refine (h1.prodMk (h2.prodMk h3)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hs] with σ hσ
  have hσ' : σ < 9 / 16 := hσ
  have e1 : step (1 / 8) (1 / 4) (1 - σ) = 1 := step_of_ge (by norm_num) (by linarith)
  have e2 : step (3 / 16) (7 / 16) (1 - σ) = 1 := step_of_ge (by norm_num) (by linarith)
  simp only [track, trackX, trackY, trackZ, e1, e2, sub_self, zero_mul, sub_zero, add_zero]

/-- Before `1/4` the track is immersed along its centre line. -/
theorem injective_fderiv_track_of_lt (hM : 0 < M) (ha : a ≠ 0) (hX : c + M / 4 < X) {s : ℝ}
    (hs : s < 1 / 4) : Injective (fderiv ℝ (track X Z c M y z a c' M' y' z' a') (s, 0)) := by
  have hd : DifferentiableAt ℝ (track X Z c M y z a c' M' y' z' a') (s, 0) :=
    contDiff_track.differentiable (by simp) _
  refine injective_fderiv_of_hasDerivAt hd (hasDerivAt_track_fst (by linarith))
    (hasDerivAt_track_snd s) fun x w hxw => ?_
  have e1 := congrArg Prod.fst hxw
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hxw
  have hq : deriv (step (5 / 16) (11 / 16)) s = 0 := deriv_step_of_le (by norm_num) (by linarith)
  have hN : trackNy a a' s = a := by
    rw [trackNy, step_of_le (by norm_num) (by linarith), zero_mul, add_zero]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, Prod.snd_add,
    Prod.smul_snd, Prod.snd_zero, hq, hN, zero_mul, mul_zero, zero_add] at e1 e2
  have hw : w = 0 := (mul_eq_zero.1 e2).resolve_right ha
  rw [hw, zero_mul, add_zero] at e1
  have hpos : 0 < deriv (step (1 / 8) (1 / 4)) s * (X - (c + M * s)) +
      (1 - step (1 / 8) (1 / 4) s) * M := by
    have h1 := deriv_step_nonneg (a := 1 / 8) (b := 1 / 4) (by norm_num) s
    have h2 : step (1 / 8) (1 / 4) s < 1 := step_lt_one (by norm_num) hs
    have h3 : 0 < X - (c + M * s) := by nlinarith
    have h4 := mul_nonneg h1 h3.le
    have h5 := mul_pos (sub_pos.2 h2) hM
    linarith
  exact ⟨(mul_eq_zero.1 e1).resolve_right hpos.ne', hw⟩

/-- From `1/4` to `1/2` the track is immersed along its centre line. -/
theorem injective_fderiv_track_of_ge (hz : z < Z) (hy : y ≠ y') {s : ℝ} (hs : 1 / 4 ≤ s)
    (hs' : s ≤ 1 / 2) : Injective (fderiv ℝ (track X Z c M y z a c' M' y' z' a') (s, 0)) := by
  have hd : DifferentiableAt ℝ (track X Z c M y z a c' M' y' z' a') (s, 0) :=
    contDiff_track.differentiable (by simp) _
  refine injective_fderiv_of_hasDerivAt hd (hasDerivAt_track_fst (by linarith))
    (hasDerivAt_track_snd s) fun x w hxw => ?_
  have e1 := congrArg Prod.fst hxw
  have e2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hxw
  have e3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hxw
  have hp : deriv (step (1 / 8) (1 / 4)) s = 0 := deriv_step_of_ge (by norm_num) hs
  have hp' : step (1 / 8) (1 / 4) s = 1 := step_of_ge (by norm_num) hs
  have hN : trackNx s = 1 := by
    rw [trackNx, step_of_ge (by norm_num) hs, step_of_ge (by norm_num) (by linarith), mul_one]
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, Prod.fst_zero, Prod.snd_add,
    Prod.smul_snd, Prod.snd_zero, hp, hp', hN, zero_mul, mul_zero, zero_add, sub_self,
    mul_one, add_zero] at e1 e2 e3
  rw [e1, zero_mul, add_zero] at e2
  refine ⟨?_, e1⟩
  rcases lt_or_ge s (7 / 16) with h7 | h7
  · exact (mul_eq_zero.1 e3).resolve_right (mul_pos (deriv_step_pos (by norm_num) (by linarith) h7)
      (sub_pos.2 hz)).ne'
  · exact (mul_eq_zero.1 e2).resolve_right (mul_ne_zero
      (deriv_step_pos (by norm_num) (by linarith) (by linarith)).ne' (sub_ne_zero.2 hy.symm))

/-- The derivative of a map of the plane read backwards in its first variable is injective where
that of the map is. -/
theorem injective_fderiv_reflect {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : ℝ × ℝ → F} {s t : ℝ} (hh : DifferentiableAt ℝ h (1 - s, t))
    (hinj : Injective (fderiv ℝ h (1 - s, t))) :
    Injective (fderiv ℝ (fun q : ℝ × ℝ => h (1 - q.1, q.2)) (s, t)) := by
  have hr : HasFDerivAt (fun q : ℝ × ℝ => ((1 : ℝ) - q.1, q.2))
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
    (hasFDerivAt_fst.const_sub 1).prodMk hasFDerivAt_snd
  have hc : HasFDerivAt (fun q : ℝ × ℝ => h (1 - q.1, q.2)) _ (s, t) :=
    hh.hasFDerivAt.comp (s, t) hr
  rw [hc.fderiv]
  intro v w hvw
  have h1 : ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) v =
      ((-ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) w := hinj hvw
  simp only [ContinuousLinearMap.prod_apply, neg_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Prod.mk.injEq, neg_inj] at h1
  exact Prod.ext h1.1 h1.2

section Immersion

variable {x₀ κ u : ℝ}

/-- The closing band is immersed along the first half of its centre line. -/
theorem injective_fderiv_closing_of_le (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a)
    (hA' : IsArm A' x₀ κ u c' M' y' z' a') (hX : c + M / 4 < X) (hz : z < Z) (hy : y ≠ y')
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1 / 2) :
    Injective (fderiv ℝ (closing A A' X Z c M y z a c' M' y' z' a') (s, 0)) := by
  rcases lt_or_ge s (1 / 8) with h8 | h8
  · have e : closing A A' X Z c M y z a c' M' y' z' a' =ᶠ[𝓝 (s, 0)] A := by
      have hmem : {q : ℝ × ℝ | q.1 < 1 / 8} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds h8
      filter_upwards [hmem] with q hq
      exact closing_of_le hu' hA' (le_of_lt hq) q.2
    rw [e.fderiv_eq]
    exact hA.2.2.1 s hs
  · have e : closing A A' X Z c M y z a c' M' y' z' a' =ᶠ[𝓝 (s, 0)]
        track X Z c M y z a c' M' y' z' a' := by
      have hmem : {q : ℝ × ℝ | 1 / 16 < q.1 ∧ q.1 < 15 / 16} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
        ((isOpen_lt continuous_const continuous_fst).inter
          (isOpen_lt continuous_fst continuous_const)).mem_nhds
            (show (1 : ℝ) / 16 < s ∧ s < 15 / 16 from ⟨by linarith, by linarith⟩)
      filter_upwards [hmem] with q hq
      exact closing_of_mem hA hA' (by linarith [hq.1]) (by linarith [hq.2]) q.2
    rw [e.fderiv_eq]
    rcases lt_or_ge s (1 / 4) with h4 | h4
    · exact injective_fderiv_track_of_lt hA.2.2.2.2.2.2.1 hA.2.2.2.2.2.2.2 hX h4
    · exact injective_fderiv_track_of_ge hz hy h4 hs'

/-- The closing band is immersed along its centre line. -/
theorem injective_fderiv_closing (hu' : 6 * u ≤ 1 / 16) (hA : IsArm A x₀ κ u c M y z a)
    (hA' : IsArm A' x₀ κ u c' M' y' z' a') (hX : c + M / 4 < X) (hX' : c' + M' / 4 < X)
    (hz : z < Z) (hz' : z' < Z) (hy : y ≠ y') {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Injective (fderiv ℝ (closing A A' X Z c M y z a c' M' y' z' a') (s, 0)) := by
  rcases le_total s (1 / 2) with h | h
  · exact injective_fderiv_closing_of_le hu' hA hA' hX hz hy hs h
  · have e : closing A A' X Z c M y z a c' M' y' z' a' =
        fun q : ℝ × ℝ => closing A' A X Z c' M' y' z' a' c M y z a (1 - q.1, q.2) :=
      funext fun q => by rw [closing_one_sub]
    rw [e]
    exact injective_fderiv_reflect ((contDiff_closing hA'.1 hA.1).differentiable (by simp) _)
      (injective_fderiv_closing_of_le hu' hA' hA hX' hz' hy.symm (by linarith) (by linarith))

end Immersion

end ClosingBand
