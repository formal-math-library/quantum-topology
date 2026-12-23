/-
The loop around a pole in the window of a cap.
-/
import Canon.Lemmas.DefectTQFT.FRS.Net.Polar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The window of a cap

The small figure around a pole of a cut is drawn in a window of the plane: a loop, in the
coordinates `(x, y - x² / 2)` the circle with centre `(0, 3)` and radius `2`, and its exit along
the vertical line from the top of the loop.  In the window the loop has a lowest point, a dip at
its top and two highest points beside it, so that upright rectangles there are left by it upwards,
upwards and downwards.

## Main definitions

* `DefectTQFT.FRS.CapPiece.box`, `DefectTQFT.FRS.CapPiece.net`: the window and the figure.
* `DefectTQFT.FRS.CapPiece.window`, `DefectTQFT.FRS.CapPiece.figure`: those of a cap and, with
  `ring`, those round a circle: without the centre of the loop, with a line into it from below.
* `DefectTQFT.FRS.CapPiece.loop t`: the point of the loop at the angle `t`.
* `DefectTQFT.FRS.CapPiece.toDisc`, `DefectTQFT.FRS.CapPiece.fromDisc`: the coordinates in which
  the loop is a circle, moved into the half plane.

## Main results

* `DefectTQFT.FRS.CapPiece.mem_net_iff`: the points of the figure.
* `DefectTQFT.FRS.CapPiece.hasDerivAt_loop`: the velocity of the loop.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane polar dir)

/-- The window of a cap. -/
def box : Set Plane :=
  {z | z 0 ∈ Ioo (-3 : ℝ) 3 ∧ z 1 ∈ Ioo (-2 : ℝ) 8}

theorem isOpen_box : IsOpen box :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : Plane => z 0)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : Plane => z 1))

theorem convex_box : Convex ℝ box :=
  ((convex_Ioo _ _).linear_preimage
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap).inter
    ((convex_Ioo _ _).linear_preimage
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap)

theorem nonempty_box : box.Nonempty :=
  ⟨!₂[0, 1], by norm_num [box]⟩

/-- The loop with its exit: in `(x, y - x² / 2)` the circle of centre `(0, 3)` and radius `2`. -/
def net : Set Plane :=
  {z | z 0 ^ 2 + (z 1 - z 0 ^ 2 / 2 - 3) ^ 2 = 4} ∪ {z | z 0 = 0 ∧ 5 ≤ z 1}

/-- The window of a cap, and round a circle (`ring`) without the centre of the loop. -/
def window (ring : Bool) : Set Plane :=
  if ring then box \ {!₂[0, 3]} else box

/-- The figure of a cap, and round a circle with the line from the bottom into the centre. -/
def figure (ring : Bool) : Set Plane :=
  if ring then net ∪ {z | z 0 = 0 ∧ 1 ≤ z 1 ∧ z 1 < 3} else net

theorem isOpen_window (ring : Bool) : IsOpen (window ring) := by
  cases ring
  exacts [isOpen_box, isOpen_box.sdiff isClosed_singleton]

theorem window_subset (ring : Bool) : window ring ⊆ box := by
  cases ring
  exacts [subset_rfl, sdiff_subset]

/-- The point of the loop at the angle `t`. -/
def loop (t : ℝ) : Plane :=
  !₂[2 * cos t, 3 + 2 * sin t + 2 * cos t ^ 2]

/-- The height of the loop as a function of the sine of the angle. -/
def height (s : ℝ) : ℝ :=
  5 + 2 * s - 2 * s ^ 2

@[simp]
theorem loop_zero_apply (t : ℝ) : loop t 0 = 2 * cos t := rfl

theorem loop_one_apply (t : ℝ) : loop t 1 = height (sin t) := by
  show 3 + 2 * sin t + 2 * cos t ^ 2 = 5 + 2 * sin t - 2 * sin t ^ 2
  linear_combination 2 * sin_sq_add_cos_sq t

/-- Up to the sine `1 / 2` the height grows. -/
theorem height_lt_height {s s' : ℝ} (h : s < s') (h' : s' ≤ 1 / 2) : height s < height s' := by
  simp only [height]
  nlinarith

theorem loop_mem_net (t : ℝ) : loop t ∈ net := by
  left
  show (2 * cos t) ^ 2 +
    (3 + 2 * sin t + 2 * cos t ^ 2 - (2 * cos t) ^ 2 / 2 - 3) ^ 2 = 4
  linear_combination 4 * sin_sq_add_cos_sq t

theorem loop_mem_box (t : ℝ) : loop t ∈ box := by
  have h := sin_sq_add_cos_sq t
  have h1 := sq_nonneg (sin t - 1 / 2)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [loop_zero_apply, loop_one_apply, height] <;> nlinarith [neg_one_le_sin t,
      sin_le_one t, neg_one_le_cos t, cos_le_one t]

/-- The coordinates in which the loop is a circle, moved into the half plane. -/
def toDisc (z : Plane) : Plane :=
  !₂[z 0 + 4, z 1 - z 0 ^ 2 / 2]

/-- Their inverse. -/
def fromDisc (p : Plane) : Plane :=
  !₂[p 0 - 4, p 1 + (p 0 - 4) ^ 2 / 2]

theorem fromDisc_toDisc (z : Plane) : fromDisc (toDisc z) = z := by
  ext i
  fin_cases i <;> simp [fromDisc, toDisc]

theorem toDisc_fromDisc (p : Plane) : toDisc (fromDisc p) = p := by
  ext i
  fin_cases i <;> simp [fromDisc, toDisc]

theorem contDiff_toDisc : ContDiff ℝ ∞ toDisc := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [toDisc] <;> fun_prop

theorem contDiff_fromDisc : ContDiff ℝ ∞ fromDisc := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [fromDisc] <;> fun_prop

/-- In these coordinates the loop is a circle. -/
theorem toDisc_loop (t : ℝ) : toDisc (loop t) = polar !₂[4, 3] 2 t := by
  ext i
  fin_cases i <;> simp [toDisc, loop, polar] <;> ring

theorem loop_eq_fromDisc (t : ℝ) : loop t = fromDisc (polar !₂[4, 3] 2 t) := by
  rw [← toDisc_loop, fromDisc_toDisc]

/-- The points of the figure are those of the loop and those of the exit. -/
theorem mem_net_iff {z : Plane} : z ∈ net ↔ (∃ t, loop t = z) ∨ z 0 = 0 ∧ 5 ≤ z 1 := by
  refine ⟨fun h => h.imp (fun h => ?_) id, fun h => ?_⟩
  · obtain ⟨t, ht⟩ := Net.exists_polar_eq !₂[4, 3] (toDisc z)
    have hd : dist (toDisc z) !₂[4, 3] = 2 := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two,
        show (4 : ℝ) = 2 ^ 2 by norm_num] at *
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [sqrt_sq zero_le_two]]
      congr 1
      simp [toDisc, Real.dist_eq, sq_abs]
      linarith [show z 0 ^ 2 + (z 1 - z 0 ^ 2 / 2 - 3) ^ 2 = 2 ^ 2 from h]
    exact ⟨t, by rw [loop_eq_fromDisc, ← hd, ht, fromDisc_toDisc]⟩
  · rcases h with ⟨t, rfl⟩ | h
    exacts [loop_mem_net t, Or.inr h]

theorem mem_figure_iff {ring : Bool} {z : Plane} : z ∈ figure ring ↔
    (∃ t, loop t = z) ∨ z 0 = 0 ∧ (5 ≤ z 1 ∨ ring = true ∧ 1 ≤ z 1 ∧ z 1 < 3) := by
  cases ring
  · simpa [figure] using mem_net_iff
  · simp only [figure, if_true, mem_union, mem_net_iff, mem_ofPred_eq]
    tauto

theorem loop_mem_figure (ring : Bool) (t : ℝ) : loop t ∈ figure ring :=
  mem_figure_iff.2 (Or.inl ⟨t, rfl⟩)

theorem loop_mem_window (ring : Bool) (t : ℝ) : loop t ∈ window ring := by
  cases ring
  · exact loop_mem_box t
  · refine ⟨loop_mem_box t, fun h => ?_⟩
    rw [mem_singleton_iff] at h
    have h0 := congrArg (fun z : Plane => z 0) h
    have h1 := congrArg (fun z : Plane => z 1) h
    simp only [loop_zero_apply, loop_one_apply, height] at h0 h1
    simp at h0 h1
    nlinarith [sin_sq_add_cos_sq t, sin_le_one t, neg_one_le_sin t]

/-- Two angles give one point of the loop exactly when they differ by whole turns. -/
theorem loop_eq_loop_iff {s t : ℝ} : loop s = loop t ↔ ∃ k : ℤ, t = s + k * (2 * π) := by
  rw [← Net.dir_eq_dir_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := congrArg toDisc h
    rw [toDisc_loop, toDisc_loop, polar, polar] at h'
    exact smul_right_injective Plane (two_ne_zero (α := ℝ)) (add_left_cancel h')
  · rw [loop_eq_fromDisc, loop_eq_fromDisc, polar, polar, h]

/-- The velocity of the loop at the angle `t`. -/
def loopVel (t : ℝ) : Plane :=
  !₂[-(2 * sin t), (2 - 4 * sin t) * cos t]

theorem hasDerivAt_loop (t : ℝ) : HasDerivAt loop (loopVel t) t := by
  have h : HasDerivAt (fun u => (2 * cos u) • (!₂[1, 0] : Plane) +
      (3 + 2 * sin u + 2 * cos u ^ 2) • (!₂[0, 1] : Plane))
      ((2 * -sin t) • !₂[1, 0] + (2 * cos t + 2 * (2 * cos t * -sin t)) • !₂[0, 1]) t := by
    refine (((hasDerivAt_cos t).const_mul 2).smul_const _).add (HasDerivAt.smul_const ?_ _)
    have h1 := ((hasDerivAt_sin t).const_mul 2).const_add 3
    have h2 := ((hasDerivAt_cos t).pow 2).const_mul 2
    exact (h1.add h2).congr_deriv (by simp)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u => ?_)).congr_deriv ?_
  · ext i
    fin_cases i <;> simp [loop]
  · ext i
    fin_cases i <;> simp [loopVel]
    ring

theorem contDiff_loop : ContDiff ℝ ∞ loop := by
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i <;> simp [loop] <;> fun_prop

theorem loopVel_ne_zero (t : ℝ) : loopVel t ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : Plane => z 0) h
  have h1 := congrArg (fun z : Plane => z 1) h
  have hs : sin t = 0 := by simpa [loopVel] using h0
  have hc : cos t = 0 := by simpa [loopVel, hs] using h1
  simpa [hs, hc] using sin_sq_add_cos_sq t

end DefectTQFT.FRS.CapPiece

end
