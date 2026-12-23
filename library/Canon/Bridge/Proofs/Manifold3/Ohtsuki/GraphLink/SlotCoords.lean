/-
Coordinates of a slot in which the half-planes beyond the three lines are vertical half-planes.
-/
import Canon.Bridge.Proofs.Clasper.Model.Scalar
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Model.Straighten

/-!
# Slot coordinates

In the model of a Y-graph the three coordinate planes carry three fingers and the lines at
distance `7/3` from the origin, and each plane goes on beyond its line.  The straightening of the
lines is followed by five shears, after which the lines stand over `(1, 0)`, `(4, 0)`, `(3, 0)`
and, near each line, each plane goes on upwards: the coordinates are affine there.

## Main definitions

* `GraphLink.slotBend u`: the shears, scaled by `u`; `GraphLink.slotMap`: the coordinates.
* `GraphLink.slotPoint j a b h`: the point with coordinates `a`, `b` in the plane `j`, at height
  `h` over it.
* `GraphLink.slotTarget`: the affine formula of the coordinates near the line `j`.

## Main results

* `GraphLink.slotMap_slotPoint`: the coordinates are affine near the three lines.
* `GraphLink.det_fderiv_slotMap_pos`: they preserve the orientation.
* `GraphLink.slotMap_planar_below`: short of the lines the axes stay below the positions.
-/

noncomputable section

open Set Function Real Filter Module
open scoped ContDiff Topology

namespace Manifold3.GraphLink

open Canon.UnknotTube (V contDiff_coord)
open Canon.YGraphModel
open Clasper.ModelBridge (step step_nonneg step_le_one step_eq_zero step_eq_one contDiff_step
  monotone_step)

/-! ### The shears -/

/-- The lift of the part on the right. -/
def liftRow (X : ℝ) : ℝ := step (11 / 5) (14 / 5) X * (2 + 7 / 3 * (X - 3))

/-- The push to the right of the part below. -/
def pushRight (Y : ℝ) : ℝ := 2 * (1 - step (-(11 / 5)) (-(9 / 5)) Y)

/-- The tilt of the part above. -/
def tiltRow (Y : ℝ) : ℝ := step 1 (3 / 2) Y * (3 / 7 * (Y - 2))

/-- The drop of the part on the right. -/
def dropRow (X : ℝ) : ℝ := 2 * step (6 / 5) (5 / 2) X

/-- The weight of the height in the change of time. -/
def timeWeight (X : ℝ) : ℝ :=
  1 / 5 - 3 / 10 * step (3 / 2) (5 / 2) X + 1 / 5 * step (16 / 5) (19 / 5) X

/-- The five shears and the change of time, scaled by `u`. -/
def slotBend (u : ℝ) (q : V) : V :=
  let Y₁ := q 1 + u * (7 / 3 * (flatten (q 0) - 1))
  let X₁ := q 0 + u * pushRight Y₁
  let Y₂ := Y₁ + u * liftRow X₁
  let X₂ := X₁ - u * tiltRow Y₂
  let Y₃ := Y₂ - u * dropRow X₂
  !₂[X₂, Y₃, q 2 - u * (timeWeight X₂ * Y₃)]

/-- The shears undone. -/
def slotUnbend (u : ℝ) (r : V) : V :=
  let s := r 2 + u * (timeWeight (r 0) * r 1)
  let Y₂ := r 1 + u * dropRow (r 0)
  let X₁ := r 0 + u * tiltRow Y₂
  let Y₁ := Y₂ - u * liftRow X₁
  let X := X₁ - u * pushRight Y₁
  !₂[X, Y₁ - u * (7 / 3 * (flatten X - 1)), s]

/-- The undone shears are a left inverse of the shears at every scale. -/
theorem slotUnbend_slotBend (u : ℝ) (q : V) : slotUnbend u (slotBend u q) = q := by
  ext i
  fin_cases i <;> simp [slotBend, slotUnbend]

/-- The shears are injective at every scale. -/
theorem injective_slotBend (u : ℝ) : Injective (slotBend u) :=
  LeftInverse.injective (slotUnbend_slotBend u)

/-- At the scale `0` the shears do nothing. -/
theorem slotBend_zero (q : V) : slotBend 0 q = q := by
  ext i
  fin_cases i <;> simp [slotBend]

/-- The lift of the part on the right is smooth. -/
theorem contDiff_liftRow : ContDiff ℝ ∞ liftRow :=
  contDiff_step.mul (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)))

/-- The push to the right of the part below is smooth. -/
theorem contDiff_pushRight : ContDiff ℝ ∞ pushRight :=
  contDiff_const.mul (contDiff_const.sub contDiff_step)

/-- The tilt of the part above is smooth. -/
theorem contDiff_tiltRow : ContDiff ℝ ∞ tiltRow :=
  contDiff_step.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- The drop of the part on the right is smooth. -/
theorem contDiff_dropRow : ContDiff ℝ ∞ dropRow :=
  contDiff_const.mul contDiff_step

/-- The weight of the height in the change of time is smooth. -/
theorem contDiff_timeWeight : ContDiff ℝ ∞ timeWeight :=
  (contDiff_const.sub (contDiff_const.mul contDiff_step)).add
    (contDiff_const.mul contDiff_step)

/-- The shears are smooth in the point and the scale. -/
theorem contDiff_slotBend : ContDiff ℝ ∞ fun x : ℝ × V => slotBend x.1 x.2 := by
  have h₀ : ContDiff ℝ ∞ fun x : ℝ × V => x.2 0 := (contDiff_coord 0).comp contDiff_snd
  have h₁ : ContDiff ℝ ∞ fun x : ℝ × V => x.2 1 := (contDiff_coord 1).comp contDiff_snd
  have h₂ : ContDiff ℝ ∞ fun x : ℝ × V => x.2 2 := (contDiff_coord 2).comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun x : ℝ × V => x.1 := contDiff_fst
  have y₁ := h₁.add (hu.mul (contDiff_const (c := (7 / 3 : ℝ)) |>.mul
    ((contDiff_flatten.comp h₀).sub (contDiff_const (c := (1 : ℝ))))))
  have x₁ := h₀.add (hu.mul (contDiff_pushRight.comp y₁))
  have y₂ := y₁.add (hu.mul (contDiff_liftRow.comp x₁))
  have x₂ := x₁.sub (hu.mul (contDiff_tiltRow.comp y₂))
  have y₃ := y₂.sub (hu.mul (contDiff_dropRow.comp x₂))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [slotBend] <;> simp
  · exact x₂
  · exact y₃
  · exact h₂.sub (hu.mul ((contDiff_timeWeight.comp x₂).mul y₃))

/-- The undone shears are smooth at each scale. -/
theorem contDiff_slotUnbend (u : ℝ) : ContDiff ℝ ∞ (slotUnbend u) := by
  have h₀ := contDiff_coord 0
  have h₁ := contDiff_coord 1
  have cu : ContDiff ℝ ∞ fun _ : V => u := contDiff_const
  have y₂ := h₁.add (cu.mul (contDiff_dropRow.comp h₀))
  have x₁ := h₀.add (cu.mul (contDiff_tiltRow.comp y₂))
  have y₁ := y₂.sub (cu.mul (contDiff_liftRow.comp x₁))
  have x := x₁.sub (cu.mul (contDiff_pushRight.comp y₁))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp only [slotUnbend] <;> simp
  · exact x
  · exact y₁.sub (cu.mul (contDiff_const.mul ((contDiff_flatten.comp x).sub contDiff_const)))
  · exact (contDiff_coord 2).add (cu.mul ((contDiff_timeWeight.comp h₀).mul h₁))

/-! ### The coordinates -/

/-- The coordinates of a slot. -/
def slotMap (p : V) : V := slotBend 1 (straightenMap p)

/-- The way back from the coordinates of a slot. -/
def slotInv (r : V) : V := straightenInv (slotUnbend 1 r)

/-- The way back undoes the coordinates of a slot. -/
theorem slotInv_slotMap (p : V) : slotInv (slotMap p) = p := by
  rw [slotInv, slotMap, slotUnbend_slotBend, straightenInv_straightenMap]

/-- The coordinates of a slot are injective. -/
theorem injective_slotMap : Injective slotMap :=
  LeftInverse.injective slotInv_slotMap

/-- The coordinates of a slot are smooth. -/
theorem contDiff_slotMap : ContDiff ℝ ∞ slotMap :=
  contDiff_slotBend.comp (contDiff_const.prodMk contDiff_straightenMap)

/-- The way back from the coordinates of a slot is smooth. -/
theorem contDiff_slotInv : ContDiff ℝ ∞ slotInv :=
  contDiff_straightenInv.comp (contDiff_slotUnbend 1)

/-- The point with coordinates `a`, `b` in the plane `j`, at height `h` over it. -/
def slotPoint (j : Fin 3) (a b h : ℝ) : V :=
  WithLp.toLp 2 fun i => if i = j then a else if i = j + 1 then b else h

/-- At height `0` the point is that of the coordinate plane. -/
theorem slotPoint_zero_height (j : Fin 3) (a b : ℝ) : slotPoint j a b 0 = planar j a b := rfl

/-- The position over which the line `j` stands. -/
def slotPos : Fin 3 → ℝ := ![1, 4, 3]

/-- The time of the middle of the line `j`. -/
def slotTime : Fin 3 → ℝ := ![7 / 15, 7 / 15, -(7 / 15)]

/-- The affine formula of the coordinates near the line `j`. -/
def slotTarget (j : Fin 3) (a b h : ℝ) : V :=
  !₂[slotPos j + ![6 / 7, -(3 / 7), 3 / 7] j * h,
    ![1, 2, 2] j * (a - 7 / 3) + ![0, 3, -1] j * h,
    slotTime j + (![1, -1, 1] j * b + ![-1, -(1 / 2), 1 / 2] j * h) / 5]

/-- Near a line the coordinates are affine: the plane goes on upwards. -/
theorem slotMap_slotPoint {j : Fin 3} {a b h : ℝ} (hh : |h| ≤ 1 / 16) (ha : 11 / 5 ≤ a)
    (ha' : j = 0 → a ≤ 10 / 3) (hb : j = 1 → b ≤ 1 / 2) :
    slotMap (slotPoint j a b h) = slotTarget j a b h := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hh
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · have ha2 := ha' rfl
    have hz : turnRatio h = 0 := turnRatio_eq_zero (by linarith)
    have hT : transverse (slotPoint 0 a b h) = a := by simp [transverse, slotPoint, hz]
    have hX : rowCoord (slotPoint 0 a b h) = 1 + 6 / 7 * h := by
      rw [rowCoord, hT, shiftWeight_eq_zero (by linarith)]; simp [slotPoint]
    have hF : flatten (1 + 6 / 7 * h) = 1 :=
      flatten_eq_one (by rw [abs_of_neg (by linarith)]; linarith)
    have hP : pushRight (a - 7 / 3) = 0 := by
      rw [pushRight, step_eq_one (by norm_num) (by linarith)]; ring
    have hL : liftRow (1 + 6 / 7 * h) = 0 := by
      rw [liftRow, step_eq_zero (by norm_num) (by linarith)]; ring
    have hN : tiltRow (a - 7 / 3) = 0 := by
      rw [tiltRow, step_eq_zero (by norm_num) (by linarith)]; ring
    have hD : dropRow (1 + 6 / 7 * h) = 0 := by
      rw [dropRow, step_eq_zero (by norm_num) (by linarith)]; ring
    have hW : timeWeight (1 + 6 / 7 * h) = 1 / 5 := by
      rw [timeWeight, step_eq_zero (by norm_num) (by linarith),
        step_eq_zero (by norm_num) (by linarith)]
      ring
    ext i
    fin_cases i <;>
      simp [slotMap, slotBend, straightenMap, slotTarget, slotPos, slotTime, hT, hX, hF, hP, hL,
        hN, hD, hW] <;>
      (simp [slotPoint]; ring)
  · have hz : turnRatio b = 0 := turnRatio_eq_zero (by linarith [hb rfl])
    have hT : transverse (slotPoint 1 a b h) = h := by simp [transverse, slotPoint, hz]
    have hX : rowCoord (slotPoint 1 a b h) = 2 + 6 / 7 * (h + a - 7 / 3) := by
      rw [rowCoord, hT, shiftWeight_eq_one (by linarith)]; simp [slotPoint]; ring
    set X := 2 + 6 / 7 * (h + a - 7 / 3) with hXdef
    have hP : pushRight (h - 7 / 3) = 2 := by
      rw [pushRight, step_eq_zero (by norm_num) (by linarith)]; ring
    have hL : liftRow (X + 2) = 2 + 7 / 3 * (X - 1) := by
      rw [liftRow, step_eq_one (by norm_num) (by linarith)]; ring
    have hN : tiltRow (h - 7 / 3 + (2 + 7 / 3 * (X - 1))) =
        3 / 7 * (h - 7 / 3 + (2 + 7 / 3 * (X - 1)) - 2) := by
      rw [tiltRow, step_eq_one (by norm_num) (by linarith)]; ring
    have hX₂ : X + 2 - 3 / 7 * (h - 7 / 3 + (2 + 7 / 3 * (X - 1)) - 2) = 4 - 3 / 7 * h := by
      rw [hXdef]; ring
    have hD : dropRow (4 - 3 / 7 * h) = 2 := by
      rw [dropRow, step_eq_one (by norm_num) (by linarith)]; ring
    have hW : timeWeight (4 - 3 / 7 * h) = 1 / 10 := by
      rw [timeWeight, step_eq_one (by norm_num) (by linarith),
        step_eq_one (by norm_num) (by linarith)]
      ring
    have hY : straightenMap (slotPoint 1 a b h) 1 + 7 / 3 * (flatten X - 1) = h - 7 / 3 := by
      simp [straightenMap, hT, hX]; ring
    have h0 : straightenMap (slotPoint 1 a b h) 0 = X := by simp [straightenMap, hX]
    ext i
    fin_cases i <;>
      simp only [slotMap, slotBend, one_mul, h0, hY, hP, hL, hN, hX₂, hD, hW] <;>
      simp [straightenMap, slotPoint, slotTarget, slotPos, slotTime, hXdef] <;> ring
  · have hz : turnRatio a = 1 := turnRatio_eq_one (by linarith)
    have hT : transverse (slotPoint 2 a b h) = 7 / 3 - h := by simp [transverse, slotPoint, hz]
    have hX : rowCoord (slotPoint 2 a b h) = 1 + 6 / 7 * a := by
      rw [rowCoord, hT, shiftWeight_eq_zero (by linarith)]; simp [slotPoint]
    have hF : flatten (1 + 6 / 7 * a) = 1 :=
      flatten_eq_one (by rw [abs_of_pos (by linarith)]; linarith)
    have hP : pushRight (-h) = 0 := by
      rw [pushRight, step_eq_one (by norm_num) (by linarith)]; ring
    have hL : liftRow (1 + 6 / 7 * a) = 2 * a - 8 / 3 := by
      rw [liftRow, step_eq_one (by norm_num) (by linarith)]; ring
    have hN : tiltRow (-h + (2 * a - 8 / 3)) = 3 / 7 * (-h + (2 * a - 8 / 3) - 2) := by
      rw [tiltRow, step_eq_one (by norm_num) (by linarith)]; ring
    have hX₂ : 1 + 6 / 7 * a - 3 / 7 * (-h + (2 * a - 8 / 3) - 2) = 3 + 3 / 7 * h := by ring
    have hD : dropRow (3 + 3 / 7 * h) = 2 := by
      rw [dropRow, step_eq_one (by norm_num) (by linarith)]; ring
    have hW : timeWeight (3 + 3 / 7 * h) = -(1 / 10) := by
      rw [timeWeight, step_eq_one (by norm_num) (by linarith),
        step_eq_zero (by norm_num) (by linarith)]
      ring
    have hY : straightenMap (slotPoint 2 a b h) 1 + 7 / 3 * (flatten (1 + 6 / 7 * a) - 1) = -h := by
      simp [straightenMap, hT, hX, hF]
    have h0 : straightenMap (slotPoint 2 a b h) 0 = 1 + 6 / 7 * a := by simp [straightenMap, hX]
    ext i
    fin_cases i <;>
      simp only [slotMap, slotBend, one_mul, h0, hY, hP, add_zero, hL, hN, hX₂, hD, hW] <;>
      simp [straightenMap, slotPoint, slotTarget, slotPos, slotTime] <;> ring

/-- The three lines stand over their positions. -/
theorem slotMap_line (j : Fin 3) (b : ℝ) :
    slotMap (line j b) = !₂[slotPos j, 0, slotTime j + ![1, -1, 1] j * b / 5] := by
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · have hP : pushRight 0 = 0 := by rw [pushRight, step_eq_one (by norm_num) (by norm_num)]; ring
    have hL : liftRow 1 = 0 := by rw [liftRow, step_eq_zero (by norm_num) (by norm_num)]; ring
    have hN : tiltRow 0 = 0 := by rw [tiltRow, step_eq_zero (by norm_num) (by norm_num)]; ring
    have hD : dropRow 1 = 0 := by rw [dropRow, step_eq_zero (by norm_num) (by norm_num)]; ring
    have hF : flatten 1 = 1 := flatten_eq_one (by norm_num)
    ext i
    fin_cases i <;>
      simp [slotMap, slotBend, straighten_line_zero, slotPos, slotTime, hP, hL, hN, hD, hF]
    ring
  · have hP : pushRight (-(7 / 3)) = 2 := by
      rw [pushRight, step_eq_zero (by norm_num) (by norm_num)]; ring
    have hL : liftRow 4 = 13 / 3 := by
      rw [liftRow, step_eq_one (by norm_num) (by norm_num)]; ring
    have hN : tiltRow 2 = 0 := by simp [tiltRow]
    have hD : dropRow 4 = 2 := by rw [dropRow, step_eq_one (by norm_num) (by norm_num)]; ring
    ext i
    fin_cases i <;>
      norm_num [slotMap, slotBend, straighten_line_one, slotPos, slotTime, flatten_two, hP, hL,
        hN, hD, Matrix.cons_val_two]
    ring
  · have hP : pushRight 0 = 0 := by rw [pushRight, step_eq_one (by norm_num) (by norm_num)]; ring
    have hL : liftRow 3 = 2 := by rw [liftRow, step_eq_one (by norm_num) (by norm_num)]; ring
    have hN : tiltRow 2 = 0 := by simp [tiltRow]
    have hD : dropRow 3 = 2 := by rw [dropRow, step_eq_one (by norm_num) (by norm_num)]; ring
    have hF : flatten 3 = 1 := flatten_eq_one (by norm_num)
    ext i
    fin_cases i <;>
      norm_num [slotMap, slotBend, straighten_line_two, slotPos, slotTime, hP, hL, hN, hD, hF,
        Matrix.cons_val_two]
    ring

/-- The coordinates of a slot preserve the orientation. -/
theorem det_fderiv_slotMap_pos (p : V) : 0 < (fderiv ℝ slotMap p).toLinearMap.det := by
  set c : V := slotPoint 0 (8 / 3) 0 0
  let L : V →L[ℝ] V := LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[6 / 7 * v 2, v 0, (v 1 - v 2) / 5]
      map_add' := fun v w => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring }
  have hL : HasFDerivAt slotMap L c := by
    have hat : HasFDerivAt (fun q : V => (!₂[1, -(7 / 3), 7 / 15] : V) + L q) L c :=
      L.hasFDerivAt.const_add _
    refine hat.congr_of_eventuallyEq ?_
    have hc₀ : c 0 = 8 / 3 := by simp [c, slotPoint]
    have hc₂ : c 2 = 0 := by simp [c, slotPoint]
    have hU : ∀ᶠ q : V in 𝓝 c, (|q 2| < 1 / 16 ∧ 11 / 5 < q 0) ∧ q 0 < 10 / 3 :=
      (((contDiff_coord 2).continuous.abs.continuousAt.eventually
        (gt_mem_nhds (show |c 2| < 1 / 16 by simp [hc₂]))).and
        ((contDiff_coord 0).continuous.continuousAt.eventually
          (lt_mem_nhds (show 11 / 5 < c 0 by rw [hc₀]; norm_num)))).and
        ((contDiff_coord 0).continuous.continuousAt.eventually
          (gt_mem_nhds (show c 0 < 10 / 3 by rw [hc₀]; norm_num)))
    filter_upwards [hU] with q ⟨⟨h2, h0⟩, h0'⟩
    have e : q = slotPoint 0 (q 0) (q 1) (q 2) := by
      ext i; fin_cases i <;> simp [slotPoint]
    conv_lhs => rw [e, slotMap_slotPoint h2.le h0.le (fun _ => h0'.le) fun h => absurd h
        (by decide)]
    ext i
    fin_cases i <;> simp [slotTarget, slotPos, slotTime, L] <;> ring
  have hdet : 0 < L.toLinearMap.det := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
    simp [L, LinearMap.toMatrix_apply]
  have hne : ∀ x, (fderiv ℝ slotMap x).toLinearMap.det ≠ 0 := fun x => by
    have h1 : (fderiv ℝ slotInv (slotMap x)).comp (fderiv ℝ slotMap x) =
        ContinuousLinearMap.id ℝ V := by
      rw [← fderiv_comp x (contDiff_slotInv.differentiable (by simp) _)
        (contDiff_slotMap.differentiable (by simp) _),
        show slotInv ∘ slotMap = id from funext slotInv_slotMap, fderiv_id]
    intro h0
    have := congrArg (fun A : V →L[ℝ] V => A.toLinearMap.det) h1
    simp [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h0] at this
  by_contra hneg
  obtain ⟨x, hx⟩ := intermediate_value_univ p c
    (ContinuousLinearMap.continuous_det.comp (contDiff_slotMap.continuous_fderiv (by simp)))
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hneg, (hL.fderiv ▸ hdet).le⟩)
  exact hne x hx

/-- The lift stays below a bound that is not negative once its affine formula does. -/
theorem liftRow_le {X c : ℝ} (hc : 0 ≤ c) (h : 2 + 7 / 3 * (X - 3) ≤ c) : liftRow X ≤ c := by
  have h₀ : 0 ≤ step (11 / 5) (14 / 5) X := step_nonneg
  have h₁ : step (11 / 5) (14 / 5) X ≤ 1 := step_le_one
  rw [liftRow]
  nlinarith [mul_nonneg h₀ (sub_nonneg.2 h), mul_nonneg (sub_nonneg.2 h₁) hc]

/-- Up to the height `2` the tilt is not positive. -/
theorem tiltRow_nonpos {Y : ℝ} (h : Y ≤ 2) : tiltRow Y ≤ 0 :=
  mul_nonpos_of_nonneg_of_nonpos step_nonneg (by linarith)

/-- The drop is not negative. -/
theorem dropRow_nonneg (X : ℝ) : 0 ≤ dropRow X :=
  mul_nonneg zero_le_two step_nonneg

/-- Right of `6/5` the drop is positive. -/
theorem dropRow_pos {X : ℝ} (h : 6 / 5 < X) : 0 < dropRow X :=
  mul_pos two_pos (smoothTransition.pos_of_pos (div_pos (by linarith) (by norm_num)))

/-- From `37/20` on the drop is at least `1`. -/
theorem one_le_dropRow {X : ℝ} (h : 37 / 20 ≤ X) : 1 ≤ dropRow X := by
  have hm := monotone_step (show (6 / 5 : ℝ) < 5 / 2 by norm_num) h
  have hh : step (6 / 5) (5 / 2) (37 / 20 : ℝ) = 1 / 2 := by
    rw [step, show ((37 / 20 : ℝ) - 6 / 5) / (5 / 2 - 6 / 5) = 1 / 2 by norm_num,
      smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
    field_simp
    ring
  rw [dropRow]
  linarith

/-- Short of the lines the axes are below the positions. -/
theorem slotMap_planar_below (j : Fin 3) {a : ℝ} (ha : a < 7 / 3) :
    slotMap (planar j a 0) 1 < 0 := by
  have hrow : ∀ q : V, slotBend 1 q 1 =
      q 1 + 7 / 3 * (flatten (q 0) - 1) +
        liftRow (q 0 + pushRight (q 1 + 7 / 3 * (flatten (q 0) - 1))) -
      dropRow (q 0 + pushRight (q 1 + 7 / 3 * (flatten (q 0) - 1)) -
        tiltRow (q 1 + 7 / 3 * (flatten (q 0) - 1) +
          liftRow (q 0 + pushRight (q 1 + 7 / 3 * (flatten (q 0) - 1))))) := fun q => by
    simp [slotBend]
  have hY : ∀ p : V, straightenMap p 1 + 7 / 3 * (flatten (straightenMap p 0) - 1) =
      transverse p - 7 / 3 := fun p => by simp [straightenMap]; ring
  have h0 : ∀ p : V, straightenMap p 0 = rowCoord p := fun p => by simp [straightenMap]
  rw [slotMap, hrow, hY, h0]
  have hpush : ∀ Y : ℝ, pushRight Y ≤ 2 ∧ (-(9 / 5) ≤ Y → pushRight Y = 0) := fun Y => by
    have h₀ : 0 ≤ step (-(11 / 5)) (-(9 / 5)) Y := step_nonneg
    exact ⟨by rw [pushRight]; linarith,
      fun h => by rw [pushRight, step_eq_one (by norm_num) h]; ring⟩
  have hlift : ∀ X : ℝ, X ≤ 11 / 5 → liftRow X = 0 := fun X h => by
    rw [liftRow, step_eq_zero (by norm_num) h]; ring
  have hzero : ∀ {Y : ℝ}, Y ≤ 1 → tiltRow Y = 0 := fun {Y} h => by
    rw [tiltRow, step_eq_zero (by norm_num) h]; ring
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  · have hT : transverse (planar 0 a 0) = a := by
      simp [transverse, planar, turnRatio_eq_zero]
    rw [hT]
    set X := rowCoord (planar 0 a 0) with hXdef
    have hX : X = 1 + shiftWeight a * (1 + 6 / 7 * (a - 7 / 3)) := by
      rw [hXdef, rowCoord, hT]; simp [planar]; ring
    have hd := dropRow_nonneg (X + pushRight (a - 7 / 3) -
      tiltRow (a - 7 / 3 + liftRow (X + pushRight (a - 7 / 3))))
    have hw := shiftWeight_mem a
    rcases le_or_gt (-(9 / 5)) (a - 7 / 3) with h | h
    · rw [(hpush _).2 h] at hd ⊢
      rw [hlift (X + 0) (by rw [hX]; nlinarith [hw.1, hw.2])] at hd ⊢
      linarith
    · have hX' : X = 6 / 7 * a := by
        rw [hX, shiftWeight_eq_one (by linarith)]; ring
      have := liftRow_le (X := X + pushRight (a - 7 / 3)) (c := max 0 (2 * a - 1 / 3))
        (le_max_left _ _) (le_max_of_le_right (by linarith [(hpush (a - 7 / 3)).1]))
      rcases max_choice 0 (2 * a - 1 / 3) with e | e <;> rw [e] at this <;> linarith
  · have hT : transverse (planar 1 a 0) = 0 := by
      simp [transverse, planar, turnRatio_eq_zero]
    have hX : rowCoord (planar 1 a 0) = 6 / 7 * a := by
      rw [rowCoord, hT, shiftWeight_eq_one (by norm_num)]; simp [planar]; ring
    rw [hT, hX]
    have hP : pushRight (0 - 7 / 3) = 2 := by
      rw [pushRight, step_eq_zero (by norm_num) (by norm_num)]; ring
    rw [hP]
    have h2 := liftRow_le (X := 6 / 7 * a + 2) (c := max 0 (2 * a - 1 / 3))
      (le_max_left _ _) (le_max_of_le_right (by linarith))
    set L := liftRow (6 / 7 * a + 2) with hL
    rcases lt_or_ge L (7 / 3) with h | h
    · linarith [dropRow_nonneg (6 / 7 * a + 2 - tiltRow (0 - 7 / 3 + L))]
    · have ha' : 4 / 3 ≤ a := by
        rcases max_choice 0 (2 * a - 1 / 3) with e | e <;> rw [e] at h2 <;> linarith
      have e : L = 2 * a - 1 / 3 := by
        rw [hL, liftRow, step_eq_one (by norm_num) (by linarith)]; ring
      have hN := tiltRow_nonpos (show 0 - 7 / 3 + L ≤ 2 by linarith)
      have hD : dropRow (6 / 7 * a + 2 - tiltRow (0 - 7 / 3 + L)) = 2 := by
        rw [dropRow, step_eq_one (by norm_num) (by linarith)]; ring
      rw [hD]
      linarith
  · have hT : transverse (planar 2 a 0) = turnRatio a * (7 / 3) := by
      simp [transverse, planar]
    rw [hT]
    set T := turnRatio a * (7 / 3) with hTdef
    set X := rowCoord (planar 2 a 0) with hXdef
    have hX : X = (1 - shiftWeight T) * (1 + 6 / 7 * a) := by
      rw [hXdef, rowCoord, hT]; simp [planar]; ring
    have hT1 : T ≤ 7 / 3 := by
      have : turnRatio a ≤ 1 := smoothTransition.le_one _
      rw [hTdef]; linarith
    rcases lt_or_ge T (14 / 9) with hT2 | hT2
    · have ha' : a < 5 / 8 := by
        by_contra h
        rw [hTdef, turnRatio_eq_one (not_lt.1 h)] at hT2
        norm_num at hT2
      have hw := shiftWeight_mem T
      have hX1 : X + pushRight (T - 7 / 3) ≤ 11 / 5 := by
        rcases le_or_gt (-(9 / 5)) (T - 7 / 3) with h | h
        · rw [(hpush _).2 h, hX]; nlinarith [hw.1, hw.2]
        · rw [hX, shiftWeight_eq_one (by linarith)]; linarith [(hpush (T - 7 / 3)).1]
      rw [hlift _ hX1]
      linarith [dropRow_nonneg
        (X + pushRight (T - 7 / 3) - tiltRow (T - 7 / 3 + 0))]
    · have ha' : 1 / 2 < a := by
        by_contra h
        rw [hTdef, turnRatio_eq_zero (not_lt.1 h)] at hT2
        norm_num at hT2
      have hX' : X = 1 + 6 / 7 * a := by rw [hX, shiftWeight_eq_zero hT2]; ring
      rw [(hpush _).2 (by linarith), add_zero, hX']
      have h2 := liftRow_le (X := 1 + 6 / 7 * a) (c := max 0 (2 * a - 8 / 3))
        (le_max_left _ _) (le_max_of_le_right (by linarith))
      set L := liftRow (1 + 6 / 7 * a) with hL
      rcases le_or_gt (1 + 6 / 7 * a) (11 / 5) with h | h
      · rw [show L = 0 from hlift _ h, hzero (by linarith), sub_zero]
        linarith [dropRow_pos (show 6 / 5 < 1 + 6 / 7 * a by linarith)]
      · rcases le_or_gt (1 + 6 / 7 * a) (5 / 2) with h' | h'
        · have hL' : L ≤ 5 / 6 := by
            rcases max_choice 0 (2 * a - 8 / 3) with e | e <;> rw [e] at h2 <;> linarith
          rw [hzero (by linarith), sub_zero]
          linarith [one_le_dropRow (show 37 / 20 ≤ 1 + 6 / 7 * a by linarith)]
        · have hL' : L < 2 := by
            rcases max_choice 0 (2 * a - 8 / 3) with e | e <;> rw [e] at h2 <;> linarith
          have hN := tiltRow_nonpos (show T - 7 / 3 + L ≤ 2 by linarith)
          have hD : dropRow (1 + 6 / 7 * a - tiltRow (T - 7 / 3 + L)) = 2 := by
            rw [dropRow, step_eq_one (by norm_num) (by linarith)]; ring
          rw [hD]
          linarith

end Manifold3.GraphLink
