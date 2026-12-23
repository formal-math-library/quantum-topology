/-
The zero set of the smooth minimum.
-/
import Canon.Lemmas.Analysis.SoftMin
import Mathlib.Topology.Order.IntermediateValue

/-!
# The zero set of the smooth minimum

The zero set of `Real.softMin 1 a w` in the quadrant `a ≥ 0`, `w ≥ 0` is a rounded corner: it
follows the half-line `w = 0`, `a ≥ 1`, then turns, and follows the half-line `a = 0`, `w ≥ 1`.
Over every `w > 0` it has exactly one point.

## Main statements

* `Real.softMin_eq_zero_iff_of_one_le`, `Real.softMin_eq_zero_iff_of_one_le_right`,
  `Real.softMin_zero_right_eq_zero_iff`: the two straight parts of the corner.
* `Real.exists_softMin_eq_zero`, `Real.eq_of_softMin_eq_zero`: over `w > 0` the corner is a graph.
-/

open Set

namespace Real

/-- The soft ramp is strictly increasing from `-1` on. -/
theorem strictMonoOn_softRamp : StrictMonoOn softRamp (Ici (-1 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) differentiable_softRamp.continuous.continuousOn
    fun x hx => ?_
  rw [interior_Ici] at hx
  rw [deriv_softRamp]
  exact softStep_pos hx

/-- The soft minimum as the second argument minus a ramp. -/
theorem softMin_eq_sub (a w : ℝ) : softMin 1 a w = w - softRamp (w - a) := by
  rw [softMin_comm one_ne_zero, softMin]
  simp

/-- For a fixed second argument the soft minimum is strictly increasing in the first argument
as long as the first argument is at most the second plus one. -/
theorem strictMonoOn_softMin_left (w : ℝ) :
    StrictMonoOn (fun a => softMin 1 a w) (Iic (w + 1)) := by
  intro a ha a' ha' h
  simp only [softMin_eq_sub]
  simp only [mem_Iic] at ha ha'
  have := strictMonoOn_softRamp (a := w - a') (b := w - a) (by simp only [mem_Ici]; linarith)
    (by simp only [mem_Ici]; linarith) (by linarith)
  linarith

/-- The soft minimum of a number that is at least one and a positive number is positive. -/
theorem softMin_pos_of_one_le {a w : ℝ} (ha : 1 ≤ a) (hw : 0 < w) : 0 < softMin 1 a w := by
  rw [softMin_eq_sub]
  rcases le_or_gt (w - a) (-1) with h | h
  · rw [softRamp_of_le h]
    linarith
  · have h1 : softRamp (w - a) ≤ softRamp (w - 1) := monotone_softRamp (by linarith)
    have h2 := softRamp_sub_softRamp_neg (w - 1)
    have h3 : softRamp (-(w - 1)) < 1 := by
      rcases le_or_gt (-(w - 1)) (-1) with h' | h'
      · rw [softRamp_of_le h']
        exact one_pos
      · have := strictMonoOn_softRamp (a := -(w - 1)) (b := 1) (by simp only [mem_Ici]; linarith)
          (by simp) (by linarith)
        rwa [softRamp_of_ge le_rfl] at this
    linarith

/-- A zero of the soft minimum has non-negative arguments. -/
theorem nonneg_of_softMin_eq_zero {a w : ℝ} (h : softMin 1 a w = 0) : 0 ≤ a ∧ 0 ≤ w := by
  have h1 := softMin_le_left one_pos a w
  have h2 := softMin_le_right one_pos a w
  constructor <;> linarith

/-- When the first argument is at least one, the soft minimum vanishes exactly when the second
argument does. -/
theorem softMin_eq_zero_iff_of_one_le {a w : ℝ} (ha : 1 ≤ a) : softMin 1 a w = 0 ↔ w = 0 := by
  constructor
  · intro h
    rcases (nonneg_of_softMin_eq_zero h).2.eq_or_lt with h0 | h0
    · exact h0.symm
    · exact absurd h (softMin_pos_of_one_le ha h0).ne'
  · rintro rfl
    exact softMin_of_ge one_pos (by linarith)

/-- When the second argument vanishes, the soft minimum vanishes exactly when the first argument
is at least one. -/
theorem softMin_zero_right_eq_zero_iff {a : ℝ} : softMin 1 a 0 = 0 ↔ 1 ≤ a := by
  constructor
  · intro h
    by_contra hlt
    rw [softMin] at h
    have := lt_softRamp (s := a) (not_le.1 hlt)
    simp at h
    linarith
  · intro h
    exact softMin_of_ge one_pos (by linarith)

/-- When the second argument is at least one, the soft minimum vanishes exactly when the first
argument does. -/
theorem softMin_eq_zero_iff_of_one_le_right {a w : ℝ} (hw : 1 ≤ w) :
    softMin 1 a w = 0 ↔ a = 0 := by
  rw [softMin_comm one_ne_zero]
  exact softMin_eq_zero_iff_of_one_le hw

/-- For a positive second argument the soft minimum has at most one zero in the first
argument. -/
theorem eq_of_softMin_eq_zero {a a' w : ℝ} (hw : 0 < w) (h : softMin 1 a w = 0)
    (h' : softMin 1 a' w = 0) : a = a' := by
  have key : ∀ b, softMin 1 b w = 0 → b ∈ Iic (w + 1) := by
    intro b hb
    by_contra hb'
    simp only [mem_Iic, not_le] at hb'
    exact absurd hb (softMin_pos_of_one_le (by linarith) hw).ne'
  exact (strictMonoOn_softMin_left w).injOn (key a h) (key a' h') (h.trans h'.symm)

/-- For a positive second argument the soft minimum has a zero in the first argument, between
`0` and `1`. -/
theorem exists_softMin_eq_zero {w : ℝ} (hw : 0 < w) :
    ∃ a, 0 ≤ a ∧ a < 1 ∧ softMin 1 a w = 0 := by
  have hc : ContinuousOn (fun a => softMin 1 a w) (Icc 0 1) :=
    ((contDiff_id.softMin (E := ℝ) 1 contDiff_const).continuous).continuousOn
  have h0 : softMin 1 0 w ≤ 0 := softMin_le_left one_pos 0 w
  have h1 : 0 < softMin 1 1 w := softMin_pos_of_one_le le_rfl hw
  obtain ⟨a, ha, hz⟩ := intermediate_value_Icc zero_le_one hc ⟨h0, h1.le⟩
  refine ⟨a, ha.1, lt_of_le_of_ne ha.2 ?_, hz⟩
  rintro rfl
  exact h1.ne' hz

end Real
