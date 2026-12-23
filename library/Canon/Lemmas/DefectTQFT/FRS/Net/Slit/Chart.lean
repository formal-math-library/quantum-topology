/-
The chart of a slit ring of the plane.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Twist

/-!
# The chart of a slit ring

The ring `r < dist z c < R` without the ray of angle `α` is the plane: the radius goes to a line by
`s ↦ s / √(1 - s ^ 2)` and the angle by the tangent of its half.

## Main definitions

* `DefectTQFT.Net.slitSet`, `DefectTQFT.Net.slitBoundary`, `DefectTQFT.Net.slitChart`: the slit
  ring, its boundary and its chart.

## Main results

* `DefectTQFT.Net.contDiffOn_slitCoord`, `DefectTQFT.Net.contDiff_slitPoint`: the coordinates are
  smooth both ways.
* `DefectTQFT.Net.slit_isCompact_level`: the sublevels of the squared norm of the chart are
  compact.
-/

open Set Metric Real Filter
open scoped ContDiff Topology

noncomputable section

namespace DefectTQFT.Net

/-- Turning forth. -/
theorem turn_turn_neg (α : ℝ) (v : Plane) : turn α (turn (-α) v) = v := by
  simpa using turn_neg_turn (-α) v

/-- Turns are smooth. -/
theorem contDiff_turn (α : ℝ) : ContDiff ℝ ∞ (turn α) := by
  refine contDiff_piLp' 2 fun i => ?_
  have hi : ∀ i : Fin 2, ContDiff ℝ ∞ fun v : Plane => v i := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
  fin_cases i
  · exact (contDiff_const.mul (hi 0)).sub (contDiff_const.mul (hi 1))
  · exact (contDiff_const.mul (hi 0)).add (contDiff_const.mul (hi 1))

variable (c : Plane) (α r R : ℝ)

/-- The vector from `c` to `z`, turned so that the slit of angle `α` points to the left. -/
def slitFrame (z : Plane) : Plane := turn (-(α + π)) (z - c)

/-- The slit ring. -/
def slitSet : Set Plane := {z | dist z c ∈ Ioo r R ∧ 0 < dist z c + slitFrame c α z 0}

/-- The boundary of the slit ring. -/
def slitBoundary : Set Plane :=
  {z | dist z c ∈ Icc r R ∧ (dist z c = r ∨ dist z c = R ∨ dist z c + slitFrame c α z 0 = 0)}

/-- The place of a radius between `r` and `R`, from `-1` to `1`. -/
def slitLevel (ρ : ℝ) : ℝ := (2 * ρ - r - R) / (R - r)

/-- The coordinates of the slit ring. -/
def slitCoord (z : Plane) : Plane :=
  !₂[slitLevel r R (dist z c) / √(1 - slitLevel r R (dist z c) ^ 2),
    slitFrame c α z 1 / (dist z c + slitFrame c α z 0)]

/-- The point of the slit ring with given coordinates. -/
def slitPoint (w : Plane) : Plane :=
  c + turn (α + π) (((r + R) / 2 + (R - r) / 2 * (w 0 / √(1 + w 0 ^ 2))) •
    !₂[(1 - w 1 ^ 2) / (1 + w 1 ^ 2), 2 * w 1 / (1 + w 1 ^ 2)])

variable {c α r R}

/-- The frame keeps the norm. -/
theorem norm_slitFrame (z : Plane) : ‖slitFrame c α z‖ = dist z c := by
  rw [slitFrame, norm_turn, dist_eq_norm]

/-- The frame undone. -/
theorem turn_slitFrame (z : Plane) : c + turn (α + π) (slitFrame c α z) = z := by
  rw [slitFrame, turn_turn_neg, add_sub_cancel]

theorem contDiff_slitFrame (i : Fin 2) : ContDiff ℝ ∞ fun z => slitFrame c α z i :=
  (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff.comp
    ((contDiff_turn _).comp (contDiff_id.sub contDiff_const))

/-- The square of the distance in the frame. -/
theorem sq_slitFrame (z : Plane) :
    slitFrame c α z 0 ^ 2 + slitFrame c α z 1 ^ 2 = dist z c ^ 2 := by
  rw [← norm_slitFrame (c := c) (α := α) z, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [sq_abs]

/-- Inside, the place of the radius is strictly between `-1` and `1`. -/
theorem slitLevel_sq_lt_one {ρ : ℝ} (h : ρ ∈ Ioo r R) : slitLevel r R ρ ^ 2 < 1 := by
  have hd : 0 < R - r := by linarith [h.1.trans h.2]
  rw [slitLevel, sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos hd, div_lt_one hd, abs_lt]
  constructor <;> linarith [h.1, h.2]

theorem isOpen_slitSet : IsOpen (slitSet c α r R) :=
  (isOpen_Ioo.preimage (f := fun z : Plane => dist z c) (by fun_prop)).inter
    (isOpen_lt continuous_const ((by fun_prop : Continuous fun z : Plane => dist z c).add
      (contDiff_slitFrame 0).continuous))

/-- The coordinates are inverse to the point, and the point lies in the ring. -/
theorem slitCoord_slitPoint (hr : 0 < r) (hrR : r < R) (w : Plane) :
    slitPoint c α r R w ∈ slitSet c α r R ∧ slitCoord c α r R (slitPoint c α r R w) = w := by
  set q := w 0 / √(1 + w 0 ^ 2) with hq
  set ρ := (r + R) / 2 + (R - r) / 2 * q with hρ
  set e : Plane := !₂[(1 - w 1 ^ 2) / (1 + w 1 ^ 2), 2 * w 1 / (1 + w 1 ^ 2)] with he
  have h1 : (0 : ℝ) < 1 + w 0 ^ 2 := by positivity
  have h2 : (0 : ℝ) < 1 + w 1 ^ 2 := by positivity
  have hq2 : q ^ 2 = w 0 ^ 2 / (1 + w 0 ^ 2) := by rw [hq, div_pow, sq_sqrt h1.le]
  have hqlt : |q| < 1 := by
    rw [← sq_lt_one_iff_abs_lt_one, hq2, div_lt_one h1]
    linarith
  obtain ⟨hql, hqr⟩ := abs_lt.1 hqlt
  have hmem : ρ ∈ Ioo r R := ⟨by rw [hρ]; nlinarith, by rw [hρ]; nlinarith⟩
  have hρ0 : 0 < ρ := hr.trans hmem.1
  have hne : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [he, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    rw [show (((1 - w 1 ^ 2) / (1 + w 1 ^ 2)) ^ 2 + (2 * w 1 / (1 + w 1 ^ 2)) ^ 2) = 1 by
      field_simp
      ring, sqrt_one]
  have hv : slitFrame c α (slitPoint c α r R w) = ρ • e := by
    rw [slitFrame, slitPoint, add_sub_cancel_left, turn_neg_turn]
  have hd : dist (slitPoint c α r R w) c = ρ := by
    rw [← norm_slitFrame (α := α), hv, norm_smul, hne, Real.norm_eq_abs, abs_of_pos hρ0, mul_one]
  have h0 : slitFrame c α (slitPoint c α r R w) 0 = ρ * ((1 - w 1 ^ 2) / (1 + w 1 ^ 2)) := by
    simp [hv, he]
  have h3 : slitFrame c α (slitPoint c α r R w) 1 = ρ * (2 * w 1 / (1 + w 1 ^ 2)) := by
    simp [hv, he]
  have hsum : ρ + ρ * ((1 - w 1 ^ 2) / (1 + w 1 ^ 2)) = ρ * (2 / (1 + w 1 ^ 2)) := by
    field_simp
    ring
  refine ⟨⟨hd.symm ▸ hmem, ?_⟩, ?_⟩
  · rw [hd, h0, hsum]
    positivity
  · have hlev : slitLevel r R ρ = q := by
      rw [slitLevel, hρ, div_eq_iff (sub_pos.2 hrR).ne']
      ring
    ext i
    fin_cases i
    · simp only [slitCoord, hd, hlev, Fin.zero_eta, Matrix.cons_val_zero]
      have h4 : √(1 - q ^ 2) = 1 / √(1 + w 0 ^ 2) := by
        rw [hq2, show 1 - w 0 ^ 2 / (1 + w 0 ^ 2) = 1 / (1 + w 0 ^ 2) by field_simp; ring,
          sqrt_div' _ h1.le, sqrt_one]
      rw [h4, hq]
      field_simp
    · simp only [slitCoord, hd, h0, h3, hsum, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      field_simp

/-- The point is inverse to the coordinates on the ring. -/
theorem slitPoint_slitCoord (hr : 0 < r) (hrR : r < R) {z : Plane}
    (hz : z ∈ slitSet c α r R) : slitPoint c α r R (slitCoord c α r R z) = z := by
  obtain ⟨hρ, hpos⟩ := hz
  set ρ := dist z c
  set q := slitLevel r R ρ with hq
  set a := slitFrame c α z 0
  set b := slitFrame c α z 1
  have h1 : 0 < 1 - q ^ 2 := sub_pos.2 (slitLevel_sq_lt_one hρ)
  have hsq : a ^ 2 + b ^ 2 = ρ ^ 2 := sq_slitFrame z
  have hρ0 : 0 < ρ := hr.trans hρ.1
  have hdR : (0 : ℝ) < R - r := sub_pos.2 hrR
  have hfirst : q / √(1 - q ^ 2) / √(1 + (q / √(1 - q ^ 2)) ^ 2) = q := by
    rw [div_pow, sq_sqrt h1.le, show 1 + q ^ 2 / (1 - q ^ 2) = 1 / (1 - q ^ 2) by field_simp; ring,
      sqrt_div' _ h1.le, sqrt_one]
    field_simp
  have hρeq : (r + R) / 2 + (R - r) / 2 * q = ρ := by
    rw [hq, slitLevel]
    field_simp
    ring
  have hden : 1 + (b / (ρ + a)) ^ 2 = 2 * ρ / (ρ + a) := by
    rw [div_pow, show b ^ 2 = (ρ - a) * (ρ + a) by linear_combination hsq]
    field_simp
    ring
  conv_rhs => rw [← turn_slitFrame (c := c) (α := α) z]
  rw [slitPoint]
  refine congrArg (fun v => c + turn (α + π) v) ?_
  have hnum : 1 - (b / (ρ + a)) ^ 2 = 2 * a / (ρ + a) := by
    rw [show 1 - (b / (ρ + a)) ^ 2 = 2 - (1 + (b / (ρ + a)) ^ 2) by ring, hden]
    field_simp
    ring
  ext i
  fin_cases i
  · show ((r + R) / 2 + (R - r) / 2 * (q / √(1 - q ^ 2) / √(1 + (q / √(1 - q ^ 2)) ^ 2))) *
      ((1 - (b / (ρ + a)) ^ 2) / (1 + (b / (ρ + a)) ^ 2)) = a
    rw [hfirst, hρeq, hden, hnum]
    field_simp
  · show ((r + R) / 2 + (R - r) / 2 * (q / √(1 - q ^ 2) / √(1 + (q / √(1 - q ^ 2)) ^ 2))) *
      (2 * (b / (ρ + a)) / (1 + (b / (ρ + a)) ^ 2)) = b
    rw [hfirst, hρeq, hden]
    field_simp

/-- The coordinates are smooth on the ring. -/
theorem contDiffOn_slitCoord (hr : 0 < r) :
    ContDiffOn ℝ ∞ (slitCoord c α r R) (slitSet c α r R) := fun z hz => by
  have hne : z ≠ c := fun e => by
    have := hz.1.1
    rw [e, dist_self] at this
    linarith
  have hd : ContDiffAt ℝ ∞ (fun z : Plane => dist z c) z :=
    contDiffAt_id.dist ℝ contDiffAt_const hne
  have hl : ContDiffAt ℝ ∞ (fun z : Plane => slitLevel r R (dist z c)) z :=
    (((contDiffAt_const.mul hd).sub contDiffAt_const).sub contDiffAt_const).div_const _
  refine ((contDiffAt_piLp' 2) fun i => ?_).contDiffWithinAt
  fin_cases i
  · exact hl.div ((contDiffAt_const.sub (hl.pow 2)).sqrt
      (sub_pos.2 (slitLevel_sq_lt_one hz.1)).ne')
      (sqrt_pos.2 (sub_pos.2 (slitLevel_sq_lt_one hz.1))).ne'
  · exact (contDiff_slitFrame 1).contDiffAt.div (hd.add (contDiff_slitFrame 0).contDiffAt)
      hz.2.ne'

/-- The point is smooth. -/
theorem contDiff_slitPoint : ContDiff ℝ ∞ (slitPoint c α r R) := by
  have hi : ∀ i : Fin 2, ContDiff ℝ ∞ fun w : Plane => w i := fun i =>
    (EuclideanSpace.proj i : Plane →L[ℝ] ℝ).contDiff
  have h1 : ∀ i : Fin 2, ∀ w : Plane, (0 : ℝ) < 1 + w i ^ 2 := fun i w => by positivity
  refine contDiff_const.add ((contDiff_turn _).comp (ContDiff.fun_smul ?_ ?_))
  · exact contDiff_const.add (contDiff_const.mul ((hi 0).div
      ((contDiff_const.add ((hi 0).pow 2)).sqrt fun w => (h1 0 w).ne')
      fun w => (sqrt_pos.2 (h1 0 w)).ne'))
  · refine contDiff_piLp' 2 fun i => ?_
    fin_cases i
    · exact (contDiff_const.sub ((hi 1).pow 2)).div (contDiff_const.add ((hi 1).pow 2))
        fun w => (h1 1 w).ne'
    · exact (contDiff_const.mul (hi 1)).div (contDiff_const.add ((hi 1).pow 2))
        fun w => (h1 1 w).ne'

/-- **The chart of the slit ring.** -/
@[simps -fullyApplied]
def slitChart (c : Plane) (α : ℝ) {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    OpenPartialHomeomorph Plane Plane where
  toFun := slitCoord c α r R
  invFun := slitPoint c α r R
  source := slitSet c α r R
  target := univ
  map_source' _ _ := mem_univ _
  map_target' w _ := (slitCoord_slitPoint hr hrR w).1
  left_inv' _ hz := slitPoint_slitCoord hr hrR hz
  right_inv' w _ := (slitCoord_slitPoint hr hrR w).2
  open_source := isOpen_slitSet
  open_target := isOpen_univ
  continuousOn_toFun := (contDiffOn_slitCoord hr).continuousOn
  continuousOn_invFun := contDiff_slitPoint.continuous.continuousOn

/-- The squared norm of the coordinates is continuous on the ring. -/
theorem continuousOn_slitNorm (hr : 0 < r) :
    ContinuousOn (fun z => ‖slitCoord c α r R z‖ ^ 2) (slitSet c α r R) :=
  (contDiffOn_slitCoord hr).continuousOn.norm.pow 2

/-- **The sublevels are compact.** -/
theorem slit_isCompact_level (hr : 0 < r) (hrR : r < R) (H : ℝ) :
    IsCompact {z ∈ slitSet c α r R | ‖slitCoord c α r R z‖ ^ 2 ≤ H} := by
  rcases lt_or_ge H 0 with hH | hH
  · convert isCompact_empty
    exact eq_empty_of_forall_notMem fun z hz => (hH.trans_le (sq_nonneg _)).not_ge hz.2
  · suffices e : {z ∈ slitSet c α r R | ‖slitCoord c α r R z‖ ^ 2 ≤ H} =
        slitPoint c α r R '' closedBall (0 : Plane) (√H) by
      rw [e]
      exact (isCompact_closedBall _ _).image contDiff_slitPoint.continuous
    ext z
    refine ⟨fun hz => ⟨_, ?_, slitPoint_slitCoord hr hrR hz.1⟩, ?_⟩
    · rw [mem_closedBall_zero_iff]
      exact Real.le_sqrt_of_sq_le hz.2
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨h1, h2⟩ := slitCoord_slitPoint (c := c) (α := α) hr hrR w
      refine ⟨h1, ?_⟩
      show ‖slitCoord c α r R (slitPoint c α r R w)‖ ^ 2 ≤ H
      rw [h2]
      exact (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hw) 2).trans_eq
        (sq_sqrt hH)

end DefectTQFT.Net

end
