/-
The plane curves of the flip at the outgoing end of a cylinder.
-/
import Canon.Bordism.CylinderCollar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The curves of the flip

The flip joins two ends of a cylinder through a coupon in its middle.  In the plane of the height
and the angle of a circle its two curves leave the coupon along the angle at constant heights,
turn towards their ends from the parameter `1 / 2` and come back to the angle `0` only after they
have left the heights around the coupon; from `4 / 5` they run at a constant speed in the depth of
the collars.  The same formulas continue the curves straight into the coupon for negative
parameters.

## Main definitions

* `FieldTheoryResults.RTDefect.flipDepth`, `FieldTheoryResults.RTDefect.flipTurn`: the depth and the angle.
* `FieldTheoryResults.RTDefect.flipHeight`: the height of either curve.

## Main results

* `FieldTheoryResults.RTDefect.flipHeight_inj`: the curves are embedded and apart.
* `FieldTheoryResults.RTDefect.flipHeight_notMem_of_flipTurn_le`: they stay out of the box around the coupon.
* `FieldTheoryResults.RTDefect.deriv_flip_ne_zero`: they are regular.
-/

open Set BordismB Filter
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.RTDefect

/-- The switch from standing at one depth to approaching the end. -/
def flipSwitch (s : ℝ) : ℝ := Real.smoothTransition (10 * s - 5)

/-- The switch from turning away to running at the angle `0`. -/
def flipReturn (s : ℝ) : ℝ := Real.smoothTransition (10 * s - 7)

/-- The progress of a curve of the flip towards its end. -/
def flipProgress (s : ℝ) : ℝ := s * flipSwitch s

/-- The depth of a curve of the flip in the collar of its end. -/
def flipDepth (s : ℝ) : ℝ := 39 / 2 * (1 - flipProgress s)

/-- The angle of a curve of the flip. -/
def flipTurn (s : ℝ) : ℝ := s * (1 - flipReturn s)

/-- The height of the curve of the flip to the outgoing (`true`) or incoming end. -/
def flipHeight (side : Bool) (s : ℝ) : ℝ :=
  if side then 1 - collarProfile (flipDepth s) else collarProfile (flipDepth s)

/-- The switch is smooth. -/
theorem contDiff_flipSwitch : ContDiff ℝ ∞ flipSwitch :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The progress is smooth. -/
theorem contDiff_flipProgress : ContDiff ℝ ∞ flipProgress :=
  contDiff_id.mul contDiff_flipSwitch

/-- The angle is smooth. -/
theorem contDiff_flipTurn : ContDiff ℝ ∞ flipTurn :=
  contDiff_id.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop)))

/-- The switch is off up to `1 / 2`. -/
theorem flipSwitch_of_le {s : ℝ} (h : s ≤ 1 / 2) : flipSwitch s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The switch is on from `3 / 5`. -/
theorem flipSwitch_of_ge {s : ℝ} (h : 3 / 5 ≤ s) : flipSwitch s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The progress stands at `0` up to `1 / 2`. -/
theorem flipProgress_of_le {s : ℝ} (h : s ≤ 1 / 2) : flipProgress s = 0 := by
  simp [flipProgress, flipSwitch_of_le h]

/-- From `3 / 5` the progress is the parameter. -/
theorem flipProgress_of_ge {s : ℝ} (h : 3 / 5 ≤ s) : flipProgress s = s := by
  simp [flipProgress, flipSwitch_of_ge h]

/-- The progress increases after `1 / 2`. -/
theorem deriv_flipProgress_pos {s : ℝ} (h : 1 / 2 < s) : 0 < deriv flipProgress s := by
  have hc : HasDerivAt flipSwitch (deriv flipSwitch s) s :=
    (contDiff_flipSwitch.differentiable (by simp) s).hasDerivAt
  have h' : HasDerivAt flipProgress _ s := (hasDerivAt_id s).mul hc
  rw [h'.deriv]
  have hd : 0 ≤ deriv flipSwitch s :=
    (Real.smoothTransition.monotone.comp fun a b hab => by linarith :
      Monotone flipSwitch).deriv_nonneg
  have hp : 0 < flipSwitch s := Real.smoothTransition.pos_of_pos (by linarith)
  simp only [id_eq, one_mul]
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ s by linarith) hd]

/-- The progress increases strictly from `1 / 2`. -/
theorem strictMonoOn_flipProgress : StrictMonoOn flipProgress (Ici (1 / 2)) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) contDiff_flipProgress.continuous.continuousOn
    fun s hs => by
      rw [interior_Ici] at hs
      exact deriv_flipProgress_pos hs

/-- The progress lies between `0` and `1` up to the end. -/
theorem flipProgress_mem_Icc {s : ℝ} (hs : s ≤ 1) : flipProgress s ∈ Icc (0 : ℝ) 1 := by
  rcases le_or_gt s (1 / 2) with h | h
  · simp [flipProgress_of_le h]
  · have h0 := strictMonoOn_flipProgress.monotoneOn self_mem_Ici h.le h.le
    have h1 := strictMonoOn_flipProgress.monotoneOn (b := 1) h.le (by simp; norm_num) hs
    rw [flipProgress_of_le le_rfl] at h0
    rw [flipProgress_of_ge (by norm_num : (3 : ℝ) / 5 ≤ 1)] at h1
    exact ⟨h0, h1⟩

/-- The depth stays between `0` and the depth of the coupon. -/
theorem flipDepth_mem_Icc {s : ℝ} (hs : s ≤ 1) : flipDepth s ∈ Icc (0 : ℝ) (39 / 2) := by
  obtain ⟨h0, h1⟩ := flipProgress_mem_Icc hs
  constructor <;> unfold flipDepth <;> linarith

/-- Before the end the curve is inside. -/
theorem flipDepth_pos {s : ℝ} (hs : s < 1) : 0 < flipDepth s := by
  rcases le_or_gt s (1 / 2) with h | h
  · simp [flipDepth, flipProgress_of_le h]
  · have h1 := strictMonoOn_flipProgress (b := 1) h.le (by simp; norm_num) hs
    rw [flipProgress_of_ge (by norm_num : (3 : ℝ) / 5 ≤ 1)] at h1
    unfold flipDepth
    linarith

/-- Near its end a curve of the flip runs straight. -/
theorem flipDepth_of_ge {s : ℝ} (h : 3 / 5 ≤ s) : flipDepth s = 39 / 2 * (1 - s) := by
  simp [flipDepth, flipProgress_of_ge h]

/-- Up to `7 / 10` the angle is the parameter. -/
theorem flipTurn_of_le {s : ℝ} (h : s ≤ 7 / 10) : flipTurn s = s := by
  simp [flipTurn, flipReturn, Real.smoothTransition.zero_of_nonpos (show 10 * s - 7 ≤ 0 by linarith)]

/-- Near its end a curve of the flip is at the angle `0`. -/
theorem flipTurn_of_ge {s : ℝ} (h : 4 / 5 ≤ s) : flipTurn s = 0 := by
  simp [flipTurn, flipReturn,
    Real.smoothTransition.one_of_one_le (show 1 ≤ 10 * s - 7 by linarith)]

/-- The angle starts at `0`. -/
@[simp]
theorem flipTurn_zero : flipTurn 0 = 0 := by simp [flipTurn]

/-- The angle keeps between `-1` and `1`. -/
theorem flipTurn_mem_Icc {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) : flipTurn s ∈ Icc (-1 : ℝ) 1 := by
  rcases le_or_gt s (7 / 10) with h | h
  · rwa [flipTurn_of_le h]
  · have h0 := Real.smoothTransition.nonneg (10 * s - 7)
    have h1 := Real.smoothTransition.le_one (10 * s - 7)
    unfold flipTurn flipReturn
    constructor <;> nlinarith [hs.2]

/-- After the start the angle is not negative. -/
theorem flipTurn_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ flipTurn s :=
  mul_nonneg hs (sub_nonneg.2 (Real.smoothTransition.le_one _))

/-- The angle vanishes only at the start and near the end. -/
theorem eq_zero_or_of_flipTurn_eq_zero {s : ℝ} (h : flipTurn s = 0) : s = 0 ∨ 7 / 10 ≤ s := by
  rcases le_or_gt s (7 / 10) with hs | hs
  · exact Or.inl (by rwa [flipTurn_of_le hs] at h)
  · exact Or.inr hs.le

/-- Up to `7 / 10` the angle moves at the speed of the parameter. -/
theorem hasDerivAt_flipTurn {s : ℝ} (h : s < 7 / 10) : HasDerivAt flipTurn 1 s :=
  (hasDerivAt_id s).congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds h) fun _ hu => flipTurn_of_le (le_of_lt hu))

/-- Up to `1 / 2` the height is constant. -/
theorem flipHeight_of_le (side : Bool) {s : ℝ} (h : s ≤ 1 / 2) :
    flipHeight side s = 19 / 40 + (if side then 3 / 4 else 1 / 4) / 20 := by
  cases side <;> simp [flipHeight, flipDepth, flipProgress_of_le h, collarProfile] <;> norm_num

/-- The two curves start at the feet of the coupon. -/
theorem flipHeight_zero (side : Bool) :
    flipHeight side 0 = 19 / 40 + (if side then 3 / 4 else 1 / 4) / 20 :=
  flipHeight_of_le side (by norm_num)

/-- At the start the height is stationary. -/
theorem hasDerivAt_flipHeight_zero (side : Bool) : HasDerivAt (flipHeight side) 0 0 :=
  (hasDerivAt_const (0 : ℝ) (flipHeight side 0)).congr_of_eventuallyEq
    (eventually_of_mem (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)) fun _ hu =>
      (flipHeight_of_le side (le_of_lt hu)).trans (flipHeight_zero side).symm)

/-- The profile of the collars at a depth above `-1 / 2`. -/
theorem hasDerivAt_collarProfile {t : ℝ} (ht : -1 / 2 < t) :
    HasDerivAt collarProfile (1 / (1 + 2 * t) ^ 2) t := by
  have hne : (1 + 2 * t) ≠ 0 := by linarith
  have h := (hasDerivAt_id t).div (((hasDerivAt_id t).const_mul 2).const_add 1) (by simpa using hne)
  refine h.congr_deriv ?_
  simp only [id_eq, one_mul, mul_one]
  ring

/-- The height is smooth on the curve. -/
theorem contDiffAt_flipHeight (side : Bool) {s : ℝ} (hs : s ≤ 1) :
    ContDiffAt ℝ ∞ (flipHeight side) s := by
  have hh : ContDiff ℝ ∞ flipDepth :=
    contDiff_const.mul (contDiff_const.sub contDiff_flipProgress)
  have hne : 1 + 2 * flipDepth s ≠ 0 := by linarith [(flipDepth_mem_Icc hs).1]
  have hp : ContDiffAt ℝ ∞ (fun u => collarProfile (flipDepth u)) s :=
    hh.contDiffAt.div (contDiff_const.add (contDiff_const.mul hh)).contDiffAt hne
  cases side
  · exact hp
  · exact contDiffAt_const.sub hp

/-- The derivative of the height. -/
theorem deriv_flipHeight (side : Bool) {s : ℝ} (hs : s ≤ 1) :
    deriv (flipHeight side) s =
      (if side then -1 else 1) * (1 / (1 + 2 * flipDepth s) ^ 2 * deriv flipDepth s) := by
  have hd : HasDerivAt flipDepth (deriv flipDepth s) s :=
    ((contDiff_const.mul (contDiff_const.sub contDiff_flipProgress) :
      ContDiff ℝ ∞ flipDepth).differentiable (by simp) s).hasDerivAt
  have hp := (hasDerivAt_collarProfile
    (by linarith [(flipDepth_mem_Icc hs).1] : -1 / 2 < flipDepth s)).comp s hd
  cases side
  · rw [show flipHeight false = collarProfile ∘ flipDepth from rfl, hp.deriv]
    simp
  · rw [show flipHeight true = fun u => 1 - (collarProfile ∘ flipDepth) u from rfl,
      (hp.const_sub 1).deriv]
    simp

/-- **The curves are regular**: the height or the angle moves. -/
theorem deriv_flip_ne_zero (side : Bool) {s : ℝ} (hs : s ≤ 1) :
    deriv (flipHeight side) s ≠ 0 ∨ deriv flipTurn s ≠ 0 := by
  rcases le_or_gt s (1 / 2) with h | h
  · exact Or.inr (by rw [(hasDerivAt_flipTurn (by linarith)).deriv]; exact one_ne_zero)
  · refine Or.inl ?_
    have hd : HasDerivAt flipDepth _ s :=
      (((contDiff_flipProgress.differentiable (by simp) s).hasDerivAt).const_sub 1).const_mul
        (39 / 2 : ℝ)
    rw [deriv_flipHeight side hs, hd.deriv]
    have := deriv_flipProgress_pos h
    have h2 : 1 + 2 * flipDepth s ≠ 0 := by linarith [(flipDepth_mem_Icc hs).1]
    cases side <;> simp [h2, this.ne']

/-- The curve to the incoming end stays below the middle, the other above. -/
theorem flipHeight_mem (side : Bool) {s : ℝ} (hs : s ≤ 1) :
    flipHeight side s ∈ (if side then Icc (41 / 80 : ℝ) 1 else Icc 0 (39 / 80)) := by
  obtain ⟨h0, h1⟩ := flipDepth_mem_Icc hs
  have hp : collarProfile (flipDepth s) ∈ Icc (0 : ℝ) (39 / 80) := by
    refine ⟨div_nonneg h0 (by linarith), ?_⟩
    rw [collarProfile, div_le_iff₀ (by linarith)]
    linarith
  obtain ⟨p0, p1⟩ := hp
  cases side
  · simpa [flipHeight] using And.intro p0 p1
  · simp only [flipHeight, ↓reduceIte, mem_Icc]
    constructor <;> linarith

/-- The height is a height of the cylinder. -/
theorem flipHeight_mem_Icc (side : Bool) {s : ℝ} (hs : s ≤ 1) :
    flipHeight side s ∈ Icc (0 : ℝ) 1 := by
  have h := flipHeight_mem side hs
  cases side <;> simp only [Bool.false_eq_true, if_false, if_true, mem_Icc] at h ⊢ <;>
    constructor <;> linarith

/-- Before the end the height is strictly inside. -/
theorem flipHeight_mem_Ioo (side : Bool) {s : ℝ} (hs : s < 1) :
    flipHeight side s ∈ Ioo (0 : ℝ) 1 := by
  have h0 := flipDepth_pos hs
  have hm := flipHeight_mem side hs.le
  have hp : 0 < collarProfile (flipDepth s) := div_pos h0 (by linarith)
  cases side
  · simp only [Bool.false_eq_true, if_false, mem_Icc] at hm
    exact ⟨hp, by linarith⟩
  · simp only [if_true, mem_Icc] at hm
    exact ⟨by linarith, by simp only [flipHeight, ↓reduceIte]; linarith⟩

/-- The height and the angle determine the curve and the parameter. -/
theorem flipHeight_inj {side side' : Bool} {s s' : ℝ} (hs : s ≤ 1) (hs' : s' ≤ 1)
    (h : flipHeight side s = flipHeight side' s') (hw : flipTurn s = flipTurn s') :
    side = side' ∧ s = s' := by
  have hm := flipHeight_mem side hs
  have hm' := flipHeight_mem side' hs'
  obtain rfl : side = side' := by
    cases side <;> cases side' <;>
      simp only [Bool.false_eq_true, if_false, if_true, mem_Icc] at hm hm' <;>
      first | rfl | linarith
  refine ⟨rfl, ?_⟩
  have h' : collarProfile (flipDepth s) = collarProfile (flipDepth s') := by
    cases side <;> simpa [flipHeight] using h
  have h0 := (flipDepth_mem_Icc hs).1
  have h0' := (flipDepth_mem_Icc hs').1
  rw [collarProfile, collarProfile, div_eq_div_iff (by linarith) (by linarith)] at h'
  have hg : flipProgress s = flipProgress s' := by unfold flipDepth at h'; linarith
  have hz : ∀ {u u' : ℝ}, u ≤ 1 / 2 → flipProgress u = flipProgress u' → u' ≤ 1 / 2 := by
    intro u u' hu e
    by_contra! hc
    have := strictMonoOn_flipProgress self_mem_Ici hc.le hc
    rw [flipProgress_of_le le_rfl, ← e, flipProgress_of_le hu] at this
    exact lt_irrefl _ this
  rcases le_or_gt s (1 / 2) with hl | hl
  · rwa [flipTurn_of_le (by linarith), flipTurn_of_le (by linarith [hz hl hg])] at hw
  · rcases le_or_gt s' (1 / 2) with hl' | hl'
    · exact absurd (hz hl' hg.symm) (not_le.2 hl)
    · exact strictMonoOn_flipProgress.injOn hl.le hl'.le hg

/-- Where the angle is at most `2 / 5` after `2 / 5`, the curve is out of the heights around the
coupon. -/
theorem flipHeight_notMem_of_flipTurn_le (side : Bool) {s : ℝ} (h : 2 / 5 < s) (hs : s ≤ 1)
    (hw : flipTurn s ≤ 2 / 5) : flipHeight side s ∉ Icc (37 / 80 : ℝ) (43 / 80) := by
  have h7 : 7 / 10 < s := by
    by_contra! hc
    rw [flipTurn_of_le hc] at hw
    linarith
  have h13 : flipDepth s ≤ 117 / 20 := by rw [flipDepth_of_ge (by linarith)]; linarith
  have h0 := (flipDepth_mem_Icc hs).1
  have hp : collarProfile (flipDepth s) < 37 / 80 := by
    rw [collarProfile, div_lt_iff₀ (by linarith)]
    linarith
  cases side <;> simp only [flipHeight, Bool.false_eq_true, if_false, if_true, mem_Icc, not_and,
    not_le] <;> intro _ <;> linarith

end FieldTheoryResults.RTDefect

end
