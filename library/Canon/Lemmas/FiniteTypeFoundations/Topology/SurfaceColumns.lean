/-
The vertical lines through half of a standard surface, drawn in a round-holed disc.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.FiniteTypeFoundations.StandardSurface
import Canon.Lemmas.Surface.RoundDouble

/-!
# The columns of the half of a standard surface

Half of `F_g`, flattened, is cut by the lines on which the first coordinate is constant into the
columns from the bottom edge up to the top of a handle, with a gap inside a handle.  They are
drawn in the upper half of the unit disc with `g` round holes over the diameter: the lower part of
a column goes up to `columnMid`, the part on the handle from there to the circle.

## Main results

* `FiniteTypeFoundations.SurfaceDouble.profile_nonneg_iff`, `profile_eq_zero_iff`: the holed disc
  in terms of the columns.
-/

open Set Metric Topology

noncomputable section

namespace FiniteTypeFoundations.SurfaceDouble

variable {g : ℕ} {x : ℝ} {i : Fin g}

/-- The stretched coordinate of `x` measured from the centre of the handle `i`. -/
def coord (g : ℕ) (i : Fin g) (x : ℝ) : ℝ := ((g : ℝ) + 1) / 2 * (x + 1) - ((i : ℕ) + 1)

/-- The height over `x` of the half circles of radius `R` about the centres of the handles. -/
def arches (g : ℕ) (R x : ℝ) : ℝ := ∑ i : Fin g, √(R ^ 2 - coord g i x ^ 2)

/-- The width over `x` of the feet of the handles. -/
def feet (g : ℕ) (x : ℝ) : ℝ := ∑ i : Fin g, √((1 / 12) ^ 2 - (|coord g i x| - 1 / 4) ^ 2)

/-- The radius of the holes of the disc. -/
def radius (g : ℕ) : ℝ := 1 / (3 * ((g : ℝ) + 1))

/-- The centres of the holes of the disc. -/
def centre (g : ℕ) (i : Fin g) : EuclideanSpace ℝ (Fin 2) :=
  Surface.planePoint (2 * ((i : ℕ) + 1) / ((g : ℝ) + 1) - 1) (2 * radius g)

/-- The function whose non-negative part is the holed disc. -/
def profile (g : ℕ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  Surface.roundProfile (centre g) fun _ => radius g

/-- The unit circle over `x`. -/
def outer (x : ℝ) : ℝ := √(1 - x ^ 2)

/-- Half the height of a hole over `x`. -/
def holeHalf (g : ℕ) (x : ℝ) : ℝ := 2 / ((g : ℝ) + 1) * arches g (1 / 6) x

/-- The distance down from the circle of the top of the lower part of the column over `x`. -/
def columnDrop (g : ℕ) (x : ℝ) : ℝ :=
  (outer x - 2 * radius g) * min 1 (arches g (1 / 3) x / √(1 / 12)) + holeHalf g x

/-- The top of the lower part of the column over `x`. -/
def columnMid (g : ℕ) (x : ℝ) : ℝ := outer x - columnDrop g x

/-- The compression of the lower part of the column over `x`. -/
def lowerSlope (g : ℕ) (x : ℝ) : ℝ := 1 - columnDrop g x / max (outer x) (3 * radius g)

/-- The stretch of the part of the column over `x` on a handle. -/
def upperSlope (g : ℕ) (x : ℝ) : ℝ :=
  (outer x - 2 * radius g - holeHalf g x) /
    (max (arches g (1 / 3) x) √(1 / 12) - arches g (1 / 6) x)

theorem continuous_coord (i : Fin g) : Continuous (coord g i) := by unfold coord; fun_prop

theorem continuous_arches (g : ℕ) (R : ℝ) : Continuous (arches g R) := by
  unfold arches coord; fun_prop

theorem continuous_feet (g : ℕ) : Continuous (feet g) := by unfold feet coord; fun_prop

theorem radius_pos (g : ℕ) : 0 < radius g := by unfold radius; positivity

/-- Centres of different handles are at least one apart. -/
theorem one_le_abs_coord_add {i j : Fin g} (h : i ≠ j) (x : ℝ) :
    1 ≤ |coord g i x| + |coord g j x| := by
  have e : coord g j x - coord g i x = ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := by
    simp only [coord]; ring
  have := abs_sub (coord g j x) (coord g i x)
  rw [e] at this
  linarith [one_le_abs_index_sub h]

/-- Near a handle only its own term of the arches is not zero. -/
theorem arches_eq {R : ℝ} (hR : |R| ≤ 1 / 2) (hi : |coord g i x| ≤ 1 / 2) :
    arches g R x = √(R ^ 2 - coord g i x ^ 2) :=
  Finset.sum_eq_single i (fun j _ hj => Real.sqrt_eq_zero'.2 <| by
    nlinarith [one_le_abs_coord_add hj x, sq_abs (coord g j x), sq_abs R, abs_nonneg R])
    fun h => absurd (Finset.mem_univ i) h

/-- Near a handle only its own feet count. -/
theorem feet_eq (hi : |coord g i x| ≤ 1 / 2) :
    feet g x = √((1 / 12) ^ 2 - (|coord g i x| - 1 / 4) ^ 2) :=
  Finset.sum_eq_single i (fun j _ hj => Real.sqrt_eq_zero'.2 <| by
    nlinarith [one_le_abs_coord_add hj x])
    fun h => absurd (Finset.mem_univ i) h

/-- Away from the handles the arches and the feet vanish. -/
theorem eq_zero_of_far (h : ∀ i : Fin g, 1 / 3 ≤ |coord g i x|) :
    arches g (1 / 3) x = 0 ∧ arches g (1 / 6) x = 0 ∧ feet g x = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Finset.sum_eq_zero fun i _ => Real.sqrt_eq_zero'.2 ?_ <;>
    nlinarith [h i, sq_abs (coord g i x)]

/-- Every column is near one handle or away from all of them. -/
theorem near_or_far (g : ℕ) (x : ℝ) :
    (∃ i : Fin g, |coord g i x| < 1 / 3) ∨ ∀ i : Fin g, 1 / 3 ≤ |coord g i x| := by
  by_contra h
  push Not at h
  obtain ⟨h1, i, h2⟩ := h
  linarith [h1 i]

/-- A column near a handle meets the disc above height `3 r`. -/
theorem three_radius_lt_outer (hi : |coord g i x| ≤ 1 / 3) : 3 * radius g < outer x := by
  have hn : (0 : ℝ) < (g : ℝ) + 1 := by positivity
  have h2 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have h3 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hg : (1 : ℝ) ≤ g := le_trans (by linarith) h2
  obtain ⟨hc1, hc2⟩ := abs_le.1 hi
  rw [coord] at hc1 hc2
  have hr : 3 * radius g * ((g : ℝ) + 1) = 1 := by rw [radius]; field_simp
  have hx1 : x * ((g : ℝ) + 1) ≤ ((g : ℝ) + 1) - 4 / 3 := by linarith
  have hx2 : -(((g : ℝ) + 1) - 4 / 3) ≤ x * ((g : ℝ) + 1) := by linarith
  rw [outer, Real.lt_sqrt (by linarith [radius_pos g])]
  by_contra hc
  nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) (sq_nonneg ((g : ℝ) + 1)),
    congrArg (· ^ 2) hr]

theorem outer_nonneg (x : ℝ) : 0 ≤ outer x := Real.sqrt_nonneg _

theorem sq_outer (hx : |x| ≤ 1) : outer x ^ 2 = 1 - x ^ 2 :=
  Real.sq_sqrt (by nlinarith [sq_abs x, abs_nonneg x])

theorem arches_nonneg (g : ℕ) (R x : ℝ) : 0 ≤ arches g R x :=
  Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

theorem arches_le (g : ℕ) (x : ℝ) : arches g (1 / 6) x ≤ 1 / 6 := by
  rcases near_or_far g x with ⟨i, hi⟩ | h
  · rw [arches_eq (i := i) (by norm_num) (by linarith)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
  · rw [(eq_zero_of_far h).2.1]; norm_num

theorem holeHalf_le (g : ℕ) (x : ℝ) : holeHalf g x ≤ radius g := by
  have h := arches_le g x
  rw [holeHalf, radius]
  calc 2 / ((g : ℝ) + 1) * arches g (1 / 6) x ≤ 2 / ((g : ℝ) + 1) * (1 / 6) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by field_simp; ring

theorem holeHalf_nonneg (g : ℕ) (x : ℝ) : 0 ≤ holeHalf g x :=
  mul_nonneg (by positivity) (arches_nonneg g _ x)

theorem lt_sqrt_twelfth : (1 / 6 : ℝ) < √(1 / 12) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)

theorem upperDenom_pos (g : ℕ) (x : ℝ) :
    0 < max (arches g (1 / 3) x) √(1 / 12) - arches g (1 / 6) x := by
  linarith [le_max_right (arches g (1 / 3) x) √(1 / 12), arches_le g x,
    lt_sqrt_twelfth]

theorem upperSlope_pos (hi : |coord g i x| ≤ 1 / 3) : 0 < upperSlope g x :=
  div_pos (by linarith [three_radius_lt_outer hi, holeHalf_le g x]) (upperDenom_pos g x)

theorem continuous_holeHalf (g : ℕ) : Continuous (holeHalf g) := by
  have := continuous_arches g (1 / 6)
  unfold holeHalf; fun_prop

theorem continuous_columnDrop (g : ℕ) : Continuous (columnDrop g) := by
  have := continuous_arches g (1 / 3)
  have := continuous_holeHalf g
  unfold columnDrop outer; fun_prop

theorem continuous_columnMid (g : ℕ) : Continuous (columnMid g) := by
  have := continuous_columnDrop g
  unfold columnMid outer; fun_prop

theorem continuous_lowerSlope (g : ℕ) : Continuous (lowerSlope g) := by
  have := continuous_columnDrop g
  unfold lowerSlope
  refine continuous_const.sub (this.div ?_ fun x => ?_)
  · unfold outer; fun_prop
  · exact (lt_max_of_lt_right (by linarith [radius_pos g])).ne'

theorem continuous_upperSlope (g : ℕ) : Continuous (upperSlope g) := by
  have := continuous_arches g (1 / 3)
  have := continuous_arches g (1 / 6)
  have := continuous_holeHalf g
  unfold upperSlope
  exact Continuous.div (by unfold outer; fun_prop) (by fun_prop) fun x =>
    (upperDenom_pos g x).ne'

/-- Within the span of a hole the column jumps from the bottom to the top of the hole. -/
theorem column_of_hole (hi : |coord g i x| ≤ 1 / 6) :
    columnMid g x = 2 * radius g - holeHalf g x ∧
      outer x - (arches g (1 / 3) x - arches g (1 / 6) x) * upperSlope g x =
        2 * radius g + holeHalf g x := by
  have hT : √(1 / 12) ≤ arches g (1 / 3) x := by
    rw [arches_eq (i := i) (by norm_num) (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_abs (coord g i x), abs_nonneg (coord g i x)])
  constructor
  · rw [columnMid, columnDrop, min_eq_left ((one_le_div (by positivity)).2 hT)]
    ring
  · rw [upperSlope, max_eq_left hT, mul_div_cancel₀]
    · ring
    · have := upperDenom_pos g x
      rw [max_eq_left hT] at this
      exact this.ne'

/-- Outside the spans of the holes the two parts of a column meet. -/
theorem column_of_noHole (h : ∀ i : Fin g, 1 / 6 ≤ |coord g i x|) :
    holeHalf g x = 0 ∧ arches g (1 / 6) x = 0 ∧
      columnMid g x = outer x - arches g (1 / 3) x * upperSlope g x := by
  have hS : arches g (1 / 6) x = 0 := Finset.sum_eq_zero fun i _ => Real.sqrt_eq_zero'.2
    (by nlinarith [h i, sq_abs (coord g i x)])
  have hs : holeHalf g x = 0 := by rw [holeHalf, hS, mul_zero]
  have hT : arches g (1 / 3) x ≤ √(1 / 12) := by
    rcases near_or_far g x with ⟨i, hi⟩ | hf
    · rw [arches_eq (i := i) (by norm_num) (by linarith)]
      exact Real.sqrt_le_sqrt (by nlinarith [h i, sq_abs (coord g i x)])
    · rw [(eq_zero_of_far hf).1]; positivity
  refine ⟨hs, hS, ?_⟩
  rw [columnMid, columnDrop, upperSlope, hs, hS, max_eq_right hT,
    min_eq_right ((div_le_one (by positivity)).2 hT)]
  have : (0 : ℝ) < √(1 / 12) := by positivity
  field_simp
  ring

/-- The lower part of a column lies in the upper half of the disc. -/
theorem columnMid_mem (g : ℕ) (x : ℝ) :
    0 ≤ columnMid g x ∧ columnMid g x ≤ outer x ∧
      lowerSlope g x * outer x = columnMid g x ∧ 0 < lowerSlope g x := by
  rcases near_or_far g x with ⟨i, hi⟩ | hf
  · have h3 := three_radius_lt_outer hi.le
    have hr := radius_pos g
    have hs := holeHalf_le g x
    have hM : 0 < columnMid g x ∧ columnMid g x ≤ outer x := by
      rw [columnMid, columnDrop]
      rcases le_or_gt |coord g i x| (1 / 6) with h6 | h6
      · have := (column_of_hole h6).1
        rw [columnMid, columnDrop] at this
        exact ⟨by linarith, by linarith [holeHalf_nonneg g x]⟩
      · have hs0 : holeHalf g x = 0 := (column_of_noHole fun j => by
          by_cases hj : j = i
          · rw [hj]; exact h6.le
          · linarith [one_le_abs_coord_add hj x]).1
        have h0 : 0 ≤ min 1 (arches g (1 / 3) x / √(1 / 12)) :=
          le_min zero_le_one (div_nonneg (arches_nonneg g _ x) (Real.sqrt_nonneg _))
        have h1 : min 1 (arches g (1 / 3) x / √(1 / 12)) ≤ 1 := min_le_left _ _
        rw [hs0]
        constructor <;> nlinarith
    have hm : lowerSlope g x * outer x = columnMid g x := by
      rw [lowerSlope, max_eq_left h3.le, columnMid]
      field_simp [(show (outer x) ≠ 0 by linarith)]
    refine ⟨hM.1.le, hM.2, hm, ?_⟩
    by_contra hc
    nlinarith [not_lt.1 hc]
  · obtain ⟨hT, hS, -⟩ := eq_zero_of_far hf
    have hD : columnDrop g x = 0 := by rw [columnDrop, holeHalf, hT, hS]; simp
    simp [columnMid, lowerSlope, hD, outer_nonneg]

/-- The centre of a hole, measured along a column. -/
theorem centre_sub (g : ℕ) (i : Fin g) (x : ℝ) :
    x - centre g i 0 = 2 / ((g : ℝ) + 1) * coord g i x := by
  simp only [centre, Surface.planePoint_zero, coord]
  field_simp
  ring

theorem pairwise_radius_lt : Pairwise fun i j : Fin g =>
    radius g + radius g < dist (centre g i) (centre g j) := fun i j hij => by
  have h0 : dist (centre g i 0) (centre g j 0) ≤ dist (centre g i) (centre g j) :=
    PiLp.dist_apply_le _ _ _
  refine lt_of_lt_of_le ?_ h0
  rw [Real.dist_eq, centre, centre, Surface.planePoint_zero, Surface.planePoint_zero,
    show 2 * (((i : ℕ) : ℝ) + 1) / ((g : ℝ) + 1) - 1 - (2 * (((j : ℕ) : ℝ) + 1) / ((g : ℝ) + 1) - 1)
      = 2 / ((g : ℝ) + 1) * (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 / ((g : ℝ) + 1))]
  have h1 := mul_le_mul_of_nonneg_left (one_le_abs_index_sub hij)
    (by positivity : (0 : ℝ) ≤ 2 / ((g : ℝ) + 1))
  have h2 : radius g + radius g = 2 / ((g : ℝ) + 1) * (1 / 3) := by rw [radius]; field_simp; ring
  have : (0 : ℝ) < 2 / ((g : ℝ) + 1) := by positivity
  nlinarith

theorem norm_centre_add_radius_lt (i : Fin g) : ‖centre g i‖ + radius g < 1 := by
  set n : ℝ := (g : ℝ) + 1 with hn'
  have hn : 0 < n := by positivity
  have h2 : ((i : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast i.isLt
  have h3 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn2 : 2 ≤ n := by linarith
  have hr : radius g * (3 * n) = 1 := by rw [radius]; field_simp; ring
  have hr6 : radius g ≤ 1 / 6 := by nlinarith
  have ha : |centre g i 0| ≤ 1 - 6 * radius g := by
    rw [centre, Surface.planePoint_zero, abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; nlinarith
    · rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith
  have hb : centre g i 1 = 2 * radius g := Surface.planePoint_one _ _
  have hsq : ‖centre g i‖ ^ 2 = centre g i 0 ^ 2 + centre g i 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have : ‖centre g i‖ ^ 2 < (1 - radius g) ^ 2 := by
    rw [hsq, hb, ← sq_abs (centre g i 0)]
    nlinarith [mul_self_le_mul_self (abs_nonneg _) ha, radius_pos g]
  linarith [abs_le_of_sq_le_sq' this.le (by linarith) |>.2, (pow_lt_pow_iff_left₀ (norm_nonneg _)
    (by linarith : (0 : ℝ) ≤ 1 - radius g) two_ne_zero).1 this]

theorem dist_centre_sq (i : Fin g) (u v : ℝ) :
    dist (Surface.planePoint u v) (centre g i) ^ 2 =
      (2 / ((g : ℝ) + 1) * coord g i u) ^ 2 + (v - 2 * radius g) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs,
    Surface.planePoint_zero, Surface.planePoint_one, centre_sub]
  simp [centre]

/-- A point is in an open hole exactly when it is in the gap of its column. -/
theorem exists_dist_lt_iff (g : ℕ) (u v : ℝ) :
    (∃ i, dist (Surface.planePoint u v) (centre g i) < radius g) ↔
      |v - 2 * radius g| < holeHalf g u := by
  have hk : (0 : ℝ) < 2 / ((g : ℝ) + 1) := by positivity
  have hr : radius g = 2 / ((g : ℝ) + 1) * (1 / 6) := by rw [radius]; field_simp; ring
  have key : ∀ i : Fin g, |coord g i u| ≤ 1 / 2 →
      (dist (Surface.planePoint u v) (centre g i) < radius g ↔
        |v - 2 * radius g| < holeHalf g u) := by
    intro i hi
    rw [holeHalf, arches_eq (by norm_num) hi, ← pow_lt_pow_iff_left₀ dist_nonneg
      (radius_pos g).le two_ne_zero, dist_centre_sq, ← Real.sqrt_sq hk.le,
      ← Real.sqrt_mul (sq_nonneg _), Real.lt_sqrt (abs_nonneg _), sq_abs, Real.sqrt_sq hk.le, hr]
    ring_nf
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨i, hi⟩
    refine (key i ?_).1 hi
    have h1 := pow_lt_pow_left₀ hi dist_nonneg two_ne_zero
    rw [dist_centre_sq] at h1
    refine abs_le_of_sq_le_sq (le_of_mul_le_mul_left ?_ (pow_pos hk 2)) (by norm_num)
    rw [← mul_pow, ← mul_pow]
    nlinarith [pow_pos hk 2, congrArg (· ^ 2) hr]
  · intro h
    rcases near_or_far g u with ⟨i, hi⟩ | hf
    · exact ⟨i, (key i (by linarith)).2 h⟩
    · rw [holeHalf, (eq_zero_of_far hf).2.1, mul_zero] at h
      exact absurd h (abs_nonneg _).not_gt

/-- A point is in a closed hole exactly when it is in the closed gap of a column of a hole. -/
theorem exists_dist_le_iff (g : ℕ) (u v : ℝ) :
    (∃ i, dist (Surface.planePoint u v) (centre g i) ≤ radius g) ↔
      ∃ i : Fin g, |coord g i u| ≤ 1 / 6 ∧ |v - 2 * radius g| ≤ holeHalf g u := by
  have hk : (0 : ℝ) < 2 / ((g : ℝ) + 1) := by positivity
  have hr : radius g = 2 / ((g : ℝ) + 1) * (1 / 6) := by rw [radius]; field_simp; ring
  refine exists_congr fun i => ?_
  constructor
  · intro hi
    have h1 := pow_le_pow_left₀ dist_nonneg hi 2
    rw [dist_centre_sq] at h1
    have hc : |coord g i u| ≤ 1 / 6 := by
      refine abs_le_of_sq_le_sq (le_of_mul_le_mul_left ?_ (pow_pos hk 2)) (by norm_num)
      rw [← mul_pow, ← mul_pow, ← hr]; nlinarith
    refine ⟨hc, ?_⟩
    rw [holeHalf, arches_eq (i := i) (by norm_num) (by linarith), ← Real.sqrt_sq hk.le,
      ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs, mul_sub, ← mul_pow, ← hr]
    nlinarith
  · rintro ⟨hc, h⟩
    rw [holeHalf, arches_eq (i := i) (by norm_num) (by linarith), ← Real.sqrt_sq hk.le,
      ← Real.sqrt_mul (sq_nonneg _), Real.le_sqrt (abs_nonneg _), sq_abs, mul_sub, ← mul_pow,
      ← hr] at h
    · rw [← pow_le_pow_iff_left₀ dist_nonneg (radius_pos g).le two_ne_zero, dist_centre_sq]
      nlinarith
    · exact mul_nonneg (sq_nonneg _) (by nlinarith [sq_abs (coord g i u), abs_nonneg (coord g i u)])

/-- The holed disc over an abscissa. -/
theorem profile_nonneg_iff {u v : ℝ} (hv : 0 ≤ v) (hu : |u| ≤ 1) :
    0 ≤ profile g (Surface.planePoint u v) ↔
      v ≤ outer u ∧ holeHalf g u ≤ |v - 2 * radius g| := by
  rw [← not_lt, profile, Surface.roundProfile_neg_iff (fun _ => radius_pos g)
    norm_centre_add_radius_lt pairwise_radius_lt, exists_dist_lt_iff, not_or, not_lt, not_lt]
  refine and_congr_left' ?_
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Surface.planePoint_zero,
    Surface.planePoint_one, outer, Real.le_sqrt hv (by nlinarith [sq_abs u, abs_nonneg u])]
  constructor <;> intro h <;> linarith

/-- The points of the boundary circles over an abscissa. -/
theorem profile_eq_zero_iff {u v : ℝ} (hv : 0 ≤ v) (hu : |u| ≤ 1)
    (h : 0 ≤ profile g (Surface.planePoint u v)) :
    profile g (Surface.planePoint u v) = 0 ↔ v = outer u ∨
      ∃ i : Fin g, |coord g i u| ≤ 1 / 6 ∧ |v - 2 * radius g| = holeHalf g u := by
  obtain ⟨hv', hs⟩ := (profile_nonneg_iff hv hu).1 h
  rw [← h.ge_iff_eq', profile, Surface.roundProfile_nonpos_iff (fun _ => radius_pos g)
    norm_centre_add_radius_lt pairwise_radius_lt, exists_dist_le_iff]
  refine or_congr ?_ (exists_congr fun i => and_congr_right fun _ => hs.ge_iff_eq.trans eq_comm)
  rw [← pow_le_pow_iff_left₀ zero_le_one (norm_nonneg _) two_ne_zero,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Surface.planePoint_zero,
    Surface.planePoint_one]
  have := sq_outer hu
  have := outer_nonneg u
  exact ⟨fun h => by nlinarith, fun h => by rw [h]; linarith⟩

end FiniteTypeFoundations.SurfaceDouble

end
