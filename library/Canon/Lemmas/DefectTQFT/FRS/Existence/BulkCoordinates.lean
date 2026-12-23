/-
Coordinates in which a small circle around a bulk insertion is a parabola.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.StarSquare
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Charted
import Canon.Lemmas.DefectTQFT.FRS.Net.Star

/-!
# Coordinates at a bulk insertion

Around an insertion whose surrounding decomposition is a circle and sectors along the germ there
are coordinates with the insertion at the origin, the germ along the second axis and the circle
the parabola `x = 3/2 + (y - 1/2)² / 2`, a part of which is a star with two rays.

## Main definitions

* `DefectTQFT.FRS.BulkPiece.parabola`, `DefectTQFT.FRS.BulkPiece.coordMap`,
  `DefectTQFT.FRS.BulkPiece.box`, `DefectTQFT.FRS.BulkPiece.arcAngle`.

## Main results

* `DefectTQFT.FRS.BulkPiece.mem_iff_parabola`, `DefectTQFT.FRS.BulkPiece.isStar_arc`.
-/

open Set Metric Real
open scoped ContDiff RealInnerProductSpace Manifold

noncomputable section

namespace DefectTQFT.FRS.BulkPiece

open Net (Plane dir polar Disc)

/-- The second coordinate axis is crossed by this parabola at `y = 1/2`, furthest to the left. -/
def parabola (y : ℝ) : ℝ := 3 / 2 + (y - 1 / 2) ^ 2 / 2

theorem three_halves_le_parabola (y : ℝ) : 3 / 2 ≤ parabola y := by
  unfold parabola
  nlinarith [sq_nonneg (y - 1 / 2)]

theorem parabola_pos (y : ℝ) : 0 < parabola y :=
  lt_of_lt_of_le (by norm_num) (three_halves_le_parabola y)

theorem hasDerivAt_parabola (y : ℝ) : HasDerivAt parabola (y - 1 / 2) y := by
  have h := ((((hasDerivAt_id y).sub_const (1 / 2)).pow 2).div_const 2).const_add (3 / 2 : ℝ)
  exact h.congr_deriv (by simp)

theorem contDiff_parabola : ContDiff ℝ ∞ parabola := by
  unfold parabola
  fun_prop

/-- The coordinates with the origin at `c`, the second axis along `dir τ` and, for `|y|` small,
the parabola on the circle of radius `r`; `s = ±1` chooses the side of the first axis. -/
def coordMap (c : Plane) (r τ s : ℝ) (z : Plane) : Plane :=
  c + ((r * sin (z 1 / 4)) • dir τ +
    (-s * (z 0 * (r * cos (z 1 / 4) / parabola (z 1)))) • dir (τ + π / 2))

/-- The part of the plane used. -/
def box : Set Plane :=
  {z | z 0 ∈ Icc (-1 / 4 : ℝ) (17 / 4) ∧ z 1 ∈ Icc (-1 / 4 : ℝ) (9 / 4)}

/-- Its inner points. -/
def openBox : Set Plane :=
  {z | z 0 ∈ Ioo (-1 / 4 : ℝ) (17 / 4) ∧ z 1 ∈ Ioo (-1 / 4 : ℝ) (9 / 4)}

theorem openBox_subset : openBox ⊆ box := fun _ h =>
  ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩

theorem isOpen_openBox : IsOpen openBox :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : Plane => z 0)).inter
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : Plane => z 1))

theorem convex_box : Convex ℝ box :=
  ((convex_Icc _ _).linear_preimage
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap).inter
    ((convex_Icc _ _).linear_preimage
      (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).toLinearMap)

theorem nonempty_interior_box : (interior box).Nonempty :=
  ⟨!₂[1, 1], mem_interior.2 ⟨openBox, openBox_subset, isOpen_openBox, by norm_num [openBox]⟩⟩

theorem box_mem_nhds {z : Plane} (hz : z ∈ openBox) : box ∈ nhds z :=
  Filter.mem_of_superset (isOpen_openBox.mem_nhds hz) openBox_subset

theorem isCompact_box : IsCompact box := by
  refine Metric.isCompact_of_isClosed_isBounded
    ((isClosed_Icc.preimage (by fun_prop : Continuous fun z : Plane => z 0)).inter
      (isClosed_Icc.preimage (by fun_prop : Continuous fun z : Plane => z 1)))
    (Metric.isBounded_iff_subset_closedBall (0 : Plane) |>.2 ⟨20, fun z hz => ?_⟩)
  rw [mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num),
    Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]

theorem abs_quarter_le {z : Plane} (hz : z ∈ box) : |z 1 / 4| ≤ 9 / 16 := by
  rw [abs_le]
  constructor <;> linarith [hz.2.1, hz.2.2]

theorem quarter_mem {z : Plane} (hz : z ∈ box) : z 1 / 4 ∈ Ioo (-(π / 2)) (π / 2) := by
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_quarter_le hz)
  constructor <;> linarith [pi_gt_three]

theorem cos_quarter_ge {z : Plane} (hz : z ∈ box) : 4 / 5 < cos (z 1 / 4) := by
  refine lt_of_lt_of_le ?_ (one_sub_sq_div_two_le_cos (x := z 1 / 4))
  have h := abs_quarter_le hz
  nlinarith [sq_abs (z 1 / 4), abs_nonneg (z 1 / 4)]

/-- The norm of a combination of the unit vectors of an orthogonal frame. -/
theorem norm_sq_combination (φ u v : ℝ) :
    ‖u • dir φ + v • dir (φ + π / 2)‖ ^ 2 = u ^ 2 + v ^ 2 := by
  obtain ⟨hu, hv⟩ := Net.inner_combination φ u v
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hu, hv]
  ring

theorem dir_add_eq (φ t : ℝ) : dir (φ + t) = cos t • dir φ + sin t • dir (φ + π / 2) := by
  ext i
  fin_cases i <;> simp [cos_add, sin_add] <;> ring

variable {c : Plane} {r τ s : ℝ}

theorem inner_coordMap (z : Plane) :
    ⟪coordMap c r τ s z - c, dir (τ + π / 2)⟫ =
      -s * (z 0 * (r * cos (z 1 / 4) / parabola (z 1))) := by
  rw [coordMap, add_sub_cancel_left]
  exact (Net.inner_combination τ _ _).2

theorem dist_sq_coordMap (hs : s = 1 ∨ s = -1) (z : Plane) :
    dist (coordMap c r τ s z) c ^ 2 =
      (r * sin (z 1 / 4)) ^ 2 + (z 0 * (r * cos (z 1 / 4) / parabola (z 1))) ^ 2 := by
  rw [coordMap, dist_self_add_left, norm_sq_combination]
  rcases hs with rfl | rfl <;> ring

theorem coordMap_origin : coordMap c r τ s 0 = c := by
  simp [coordMap]

/-- The angle of the point of the circle at the height `y`. -/
def circleAngle (τ s y : ℝ) : ℝ := τ + s * (y / 4 - π / 2)

/-- The parabola goes to the circle. -/
theorem coordMap_parabola (hs : s = 1 ∨ s = -1) (y : ℝ) :
    coordMap c r τ s !₂[parabola y, y] = polar c r (circleAngle τ s y) := by
  have hg := (parabola_pos y).ne'
  simp only [coordMap, polar, circleAngle, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [dir_add_eq τ (s * (y / 4 - π / 2)), smul_add, smul_smul, smul_smul]
  rcases hs with rfl | rfl
  · rw [one_mul, cos_sub_pi_div_two, sin_sub_pi_div_two]
    congr 3
    field_simp
  · rw [show -1 * (y / 4 - π / 2) = π / 2 - y / 4 by ring, cos_pi_div_two_sub,
      sin_pi_div_two_sub]
    congr 3
    field_simp

theorem contDiff_coordMap : ContDiff ℝ ∞ (coordMap c r τ s) := by
  have h0 : ContDiff ℝ ∞ fun z : Plane => z 0 := by fun_prop
  have h1 : ContDiff ℝ ∞ fun z : Plane => z 1 := by fun_prop
  refine contDiff_const.add (ContDiff.add ?_ ?_)
  · exact (contDiff_const.mul (Real.contDiff_sin.comp (h1.div_const 4))).smul contDiff_const
  · refine (contDiff_const.mul (h0.mul ?_)).smul contDiff_const
    exact (contDiff_const.mul (Real.contDiff_cos.comp (h1.div_const 4))).div
      (contDiff_parabola.comp h1) fun z => (parabola_pos _).ne'

/-- The coordinates are injective on the box. -/
theorem injOn_coordMap (hr : 0 < r) (hs : s = 1 ∨ s = -1) : InjOn (coordMap c r τ s) box := by
  intro z hz z' hz' e
  have e' := add_left_cancel e
  have hu := congrArg (fun w => ⟪w, dir τ⟫) e'
  have hv := congrArg (fun w => ⟪w, dir (τ + π / 2)⟫) e'
  simp only [(Net.inner_combination τ _ _).1, (Net.inner_combination τ _ _).2] at hu hv
  have h1 : z 1 / 4 = z' 1 / 4 := Real.injOn_sin (Ioo_subset_Icc_self (quarter_mem hz))
    (Ioo_subset_Icc_self (quarter_mem hz')) (mul_left_cancel₀ hr.ne' hu)
  have h1' : z 1 = z' 1 := by linarith
  rw [← h1'] at hv
  have hk : 0 < r * cos (z 1 / 4) / parabola (z 1) :=
    div_pos (mul_pos hr (by linarith [cos_quarter_ge hz])) (parabola_pos _)
  have hs0 : -s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have h0 : z 0 = z' 0 := mul_right_cancel₀ hk.ne' (mul_left_cancel₀ hs0 hv)
  ext i
  fin_cases i
  exacts [h0, h1']

/-- The coordinates scale areas by a factor of the sign `s`. -/
theorem exists_area_fderiv (hr : 0 < r) {z : Plane} (hz : z ∈ box) :
    ∃ J > (0 : ℝ), ∀ u v : Plane,
      area (fderiv ℝ (coordMap c r τ s) z u) (fderiv ℝ (coordMap c r τ s) z v) =
        s * J * area u v := by
  set k : ℝ → ℝ := fun y => r * cos (y / 4) / parabola y with hkdef
  have hkd : DifferentiableAt ℝ k (z 1) := by
    refine DifferentiableAt.div (by fun_prop) ?_ (parabola_pos _).ne'
    exact (hasDerivAt_parabola _).differentiableAt
  set k' := deriv k (z 1)
  set p0 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  set p1 : Plane →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hp1 : HasFDerivAt (fun w : Plane => w 1) p1 z := p1.hasFDerivAt
  have hp0 : HasFDerivAt (fun w : Plane => w 0) p0 z := p0.hasFDerivAt
  have hBy : HasDerivAt (fun y => r * sin (y / 4)) (r * cos (z 1 / 4) / 4) (z 1) :=
    (((hasDerivAt_id' (z 1)).div_const 4).sin.const_mul r).congr_deriv (by ring)
  have hB : HasFDerivAt (fun w : Plane => r * sin (w 1 / 4)) ((r * cos (z 1 / 4) / 4) • p1) z :=
    hBy.comp_hasFDerivAt (f := fun w : Plane => w 1) z hp1
  have hA : HasFDerivAt (fun w : Plane => -s * (w 0 * k (w 1)))
      ((-s) • (z 0 • (k' • p1) + k (z 1) • p0)) z :=
    (hp0.mul (hkd.hasDerivAt.comp_hasFDerivAt z hp1)).const_mul (-s)
  have h : HasFDerivAt (coordMap c r τ s)
      (((r * cos (z 1 / 4) / 4) • p1).smulRight (dir τ) +
        ((-s) • (z 0 • (k' • p1) + k (z 1) • p0)).smulRight (dir (τ + π / 2))) z :=
    ((hB.smul_const (dir τ)).add (hA.smul_const (dir (τ + π / 2)))).const_add c
  have hk : 0 < k (z 1) :=
    div_pos (mul_pos hr (by linarith [cos_quarter_ge hz])) (parabola_pos _)
  refine ⟨r * cos (z 1 / 4) / 4 * k (z 1),
    mul_pos (by have := cos_quarter_ge hz; positivity) hk, fun u v => ?_⟩
  have hsc := sin_sq_add_cos_sq τ
  rw [h.fderiv]
  simp only [area, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Net.dir_zero_apply, Net.dir_one_apply,
    cos_add_pi_div_two, sin_add_pi_div_two, p0, p1, EuclideanSpace.coe_proj]
  linear_combination
    (s * (r * cos (z 1 / 4) / 4) * k (z 1) * (u 0 * v 1 - u 1 * v 0)) * hsc

theorem injective_fderiv_coordMap (hr : 0 < r) (hs : s = 1 ∨ s = -1) {z : Plane} (hz : z ∈ box) :
    Function.Injective (fderiv ℝ (coordMap c r τ s) z) := by
  obtain ⟨J, hJ, hA⟩ := exists_area_fderiv (c := c) (τ := τ) (s := s) hr hz
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  have hzero : ∀ v, area u v = 0 := fun v => by
    have h := hA u v
    rw [hu, show area 0 (fderiv ℝ (coordMap c r τ s) z v) = 0 by simp [area]] at h
    rcases hs with rfl | rfl <;> nlinarith [h]
  ext i
  fin_cases i
  · simpa [area] using hzero (EuclideanSpace.single 1 1)
  · simpa [area] using hzero (EuclideanSpace.single 0 1)

theorem dist_coordMap_lt (hr : 0 < r) (hs : s = 1 ∨ s = -1) {z : Plane} (hz : z ∈ box) :
    dist (coordMap c r τ s z) c < 3 * r := by
  refine (le_abs_self _).trans_lt ((sq_lt_sq.1 ?_).trans_eq (abs_of_pos (by positivity)))
  rw [dist_sq_coordMap hs]
  have hB : (r * sin (z 1 / 4)) ^ 2 ≤ r ^ 2 * (9 / 16) ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.2 ((abs_sin_le_abs).trans
      ((abs_quarter_le hz).trans_eq (abs_of_pos (by norm_num)).symm))) (sq_nonneg r)
  have hk : |r * cos (z 1 / 4) / parabola (z 1)| ≤ 2 / 3 * r := by
    rw [abs_div, abs_mul, abs_of_pos hr, abs_of_pos (parabola_pos _), div_le_iff₀ (parabola_pos _)]
    nlinarith [abs_cos_le_one (z 1 / 4), three_halves_le_parabola (z 1), abs_nonneg (cos (z 1 / 4))]
  have hA : (z 0 * (r * cos (z 1 / 4) / parabola (z 1))) ^ 2 ≤ (17 / 4) ^ 2 * (2 / 3 * r) ^ 2 := by
    rw [mul_pow]
    refine mul_le_mul (sq_le_sq.2 ?_) (sq_le_sq.2 (hk.trans (le_abs_self _))) (sq_nonneg _)
      (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 17 / 4), abs_le]
    constructor <;> linarith [hz.1.1, hz.1.2]
  nlinarith

/-- A point is in no sector along the axis when it is far enough from it. -/
theorem not_sector {A B D : ℝ} (hD : D ^ 2 = B ^ 2 + A ^ 2) (h : B ^ 2 < 15 * A ^ 2) :
    ¬ |A| ≤ D / 4 := fun hle => by
  have := pow_le_pow_left₀ (abs_nonneg A) hle 2
  rw [sq_abs, div_pow, hD] at this
  linarith

/-- In the box the parabola is outside the sectors. -/
theorem parabola_not_sector (hr : 0 < r) (hs : s = 1 ∨ s = -1) {z : Plane} (hz : z ∈ box)
    (h0 : parabola (z 1) ≤ z 0) :
    dist (coordMap c r τ s z) c / 4 < |⟪coordMap c r τ s z - c, dir (τ + π / 2)⟫| := by
  rw [inner_coordMap, abs_mul, show |-s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul]
  refine not_le.1 (not_sector (dist_sq_coordMap hs z) ?_)
  have hc := cos_quarter_ge hz
  have hA : r * (4 / 5) ≤ z 0 * (r * cos (z 1 / 4) / parabola (z 1)) := by
    have h1 : 1 ≤ z 0 / parabola (z 1) := (one_le_div (parabola_pos _)).2 h0
    calc r * (4 / 5) ≤ 1 * (r * cos (z 1 / 4)) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_left hc.le hr.le
      _ ≤ z 0 / parabola (z 1) * (r * cos (z 1 / 4)) :=
          mul_le_mul_of_nonneg_right h1 (mul_nonneg hr.le (by linarith))
      _ = z 0 * (r * cos (z 1 / 4) / parabola (z 1)) := by ring
  nlinarith [sin_sq_le_one (z 1 / 4), pow_le_pow_left₀ (by positivity) hA 2]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {E : Disc X} {G : Set X}

/-- The coordinates of the box lie in a large disc. -/
theorem coordMap_mem (hs : s = 1 ∨ s = -1) (hr : 0 < r) (hlt : 3 * r < E.radius)
    (hoff : E.radius < E.centre 0) {z : Plane} (hz : z ∈ box) :
    coordMap E.centre r τ s z ∈ closedBall E.centre E.radius ∩ Net.upper := by
  have h := (dist_coordMap_lt (c := E.centre) (τ := τ) hr hs hz).le.trans hlt.le
  refine ⟨mem_closedBall.2 h, ?_⟩
  have h0 := (abs_le.1 ((PiLp.dist_apply_le (p := 2) _ _ 0).trans h |>.trans' (le_of_eq
    (Real.dist_eq (coordMap E.centre r τ s z 0) (E.centre 0)).symm))).1
  show 0 ≤ coordMap E.centre r τ s z 0
  linarith

variable (hs : s = 1 ∨ s = -1) (hr : 0 < r) (hlt : 3 * r < E.radius)
  (hoff : E.radius < E.centre 0)
include hs hr hlt hoff

theorem coord_symm_mem {z : Plane} (hz : z ∈ box) :
    E.coord.symm (coordMap E.centre r τ s z) ∈ E.carrier ∧
      E.coord (E.coord.symm (coordMap E.centre r τ s z)) = coordMap E.centre r τ s z :=
  have hm := coordMap_mem hs hr hlt hoff hz
  ⟨E.carrier_eq_image ▸ mem_image_of_mem _ hm, E.coord.right_inv (E.subset_target hm)⟩

variable (hcircle : ∀ y ∈ E.carrier, dist (E.coord y) E.centre = r → y ∈ G)
  (haround : ∀ y ∈ E.carrier, y ∈ G → dist (E.coord y) E.centre = r ∨
    r ≤ dist (E.coord y) E.centre ∧
      |⟪E.coord y - E.centre, dir (τ + π / 2)⟫| ≤ dist (E.coord y) E.centre / 4)

include haround hcircle in
/-- **In the box the set is the parabola.** -/
theorem mem_iff_parabola {z : Plane} (hz : z ∈ box) :
    E.coord.symm (coordMap E.centre r τ s z) ∈ G ↔ z 0 = parabola (z 1) := by
  obtain ⟨hy, hc⟩ := coord_symm_mem (τ := τ) hs hr hlt hoff hz
  constructor
  · intro hG
    have hk : 0 < cos (z 1 / 4) := by linarith [cos_quarter_ge hz]
    have hd := dist_sq_coordMap (c := E.centre) (r := r) (τ := τ) hs z
    have hsc := sin_sq_add_cos_sq (z 1 / 4)
    have hg := parabola_pos (z 1)
    rcases lt_trichotomy (z 0) (parabola (z 1)) with h | h | h
    · -- inside the circle
      have hlt' : dist (coordMap E.centre r τ s z) E.centre < r := by
        refine (le_abs_self _).trans_lt ((sq_lt_sq.1 ?_).trans_eq (abs_of_pos hr))
        rw [hd, mul_div_assoc', div_pow, mul_pow, mul_pow, mul_pow]
        have : (z 0) ^ 2 < parabola (z 1) ^ 2 := sq_lt_sq.2 <| by
          rw [abs_of_pos hg]
          exact abs_lt.2 ⟨by linarith [hz.1.1, three_halves_le_parabola (z 1)], h⟩
        have h2 : z 0 ^ 2 * (r ^ 2 * cos (z 1 / 4) ^ 2) / parabola (z 1) ^ 2 <
            r ^ 2 * cos (z 1 / 4) ^ 2 :=
          (div_lt_iff₀ (pow_pos hg 2)).2 (by nlinarith [mul_pos (pow_pos hr 2) (pow_pos hk 2)])
        nlinarith
      rcases haround _ hy hG with e | ⟨e, -⟩ <;> rw [hc] at e <;> linarith
    · exact h
    · -- outside, off the sectors
      have hn := parabola_not_sector (c := E.centre) (τ := τ) hr hs hz h.le
      rcases haround _ hy hG with e | ⟨-, e⟩ <;> rw [hc] at e
      · refine absurd hd (ne_of_lt ?_)
        rw [e, mul_div_assoc', div_pow, mul_pow, mul_pow, mul_pow]
        have h2 : r ^ 2 * cos (z 1 / 4) ^ 2 <
            z 0 ^ 2 * (r ^ 2 * cos (z 1 / 4) ^ 2) / parabola (z 1) ^ 2 :=
          (lt_div_iff₀ (pow_pos hg 2)).2 (by
            nlinarith [mul_pos (pow_pos hr 2) (pow_pos hk 2), pow_lt_pow_left₀ h hg.le two_ne_zero])
        nlinarith
      · linarith
  · intro h
    refine hcircle _ hy ?_
    rw [hc, show z = !₂[parabola (z 1), z 1] from PiLp.ext fun i => by
      fin_cases i <;> simp [h], coordMap_parabola hs, Net.dist_polar, abs_of_pos hr]

omit hs hr hlt hoff

/-- The side of a ray along the parabola: `0` upwards, `1` downwards. -/
def raySide : Fin 2 → ℝ := ![1, -1]

/-- The height reached by the ray after the distance `ρ` from the point of height `1`. -/
def rayHeight (r : ℝ) (j : Fin 2) (ρ : ℝ) : ℝ := 1 + raySide j * (8 * arcsin (ρ / (2 * r)))

/-- The directions of the two rays. -/
def arcAngle (r τ s : ℝ) (j : Fin 2) (ρ : ℝ) : ℝ :=
  circleAngle τ s 1 + s * raySide j * (arcsin (ρ / (2 * r)) + π / 2)

/-- The rays run along the parabola. -/
theorem polar_arcAngle (hs : s = 1 ∨ s = -1) (hr : 0 < r) (j : Fin 2) {ρ : ℝ}
    (hρ : |ρ| ≤ 2 * r) :
    polar (coordMap c r τ s !₂[parabola 1, 1]) ρ (arcAngle r τ s j ρ) =
      coordMap c r τ s !₂[parabola (rayHeight r j ρ), rayHeight r j ρ] := by
  rw [coordMap_parabola hs, coordMap_parabola hs]
  set α := arcsin (ρ / (2 * r)) with hα
  set κ := s * raySide j with hκ
  have hκ1 : κ = 1 ∨ κ = -1 := by
    rcases hs with rfl | rfl <;> fin_cases j <;> simp [hκ, raySide]
  have hsin : 2 * r * sin α = ρ := by
    have hd : |ρ / (2 * r)| ≤ 1 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_one (by positivity)]
      exact hρ
    rw [hα, sin_arcsin (abs_le.1 hd).1 (abs_le.1 hd).2]
    field_simp
  have e : circleAngle τ s (rayHeight r j ρ) = circleAngle τ s 1 + 2 * κ * α := by
    simp only [circleAngle, rayHeight, hκ, hα]
    ring
  rw [e, show arcAngle r τ s j ρ = circleAngle τ s 1 + κ * (α + π / 2) from rfl]
  set γ := circleAngle τ s 1
  simp only [polar]
  rw [add_assoc, add_right_inj, dir_add_eq γ, dir_add_eq γ (2 * κ * α), ← hsin]
  ext i
  rcases hκ1 with h | h <;> rw [h] <;>
    simp only [one_mul, neg_mul, cos_neg, sin_neg, cos_add_pi_div_two, sin_add_pi_div_two,
      mul_one, mul_neg, cos_two_mul, sin_two_mul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    linear_combination (-2 * r * dir γ i) * sin_sq_add_cos_sq α

include hs hr hlt hoff

/-- The disc at the point of height `1` on the parabola. -/
def arcDisc (τ : ℝ) : Disc X where
  chart := E.chart
  chart_mem := E.chart_mem
  centre := coordMap E.centre r τ s !₂[parabola 1, 1]
  centre_mem := (coordMap_mem hs hr hlt hoff
    ⟨by norm_num [parabola], by norm_num⟩).2
  radius := r / 4
  radius_pos := by positivity
  subset_target z hz := by
    refine E.subset_target ⟨mem_closedBall.2 ?_, hz.2⟩
    refine (dist_triangle _ (coordMap E.centre r τ s !₂[parabola 1, 1]) _).trans ?_
    rw [coordMap_parabola hs, Net.dist_polar, abs_of_pos hr]
    have := mem_closedBall.1 hz.1
    rw [coordMap_parabola hs] at this
    linarith
  centred := by
    refine Or.inr ?_
    have h := (PiLp.dist_apply_le (p := 2) (coordMap E.centre r τ s !₂[parabola 1, 1])
      E.centre 0).trans_eq (by rw [coordMap_parabola hs, Net.dist_polar, abs_of_pos hr])
    rw [Real.dist_eq] at h
    linarith [(abs_le.1 h).1]

theorem arcDisc_carrier_subset : (arcDisc hs hr hlt hoff τ).carrier ⊆ E.carrier := by
  rintro y ⟨hy, hd⟩
  refine ⟨hy, mem_closedBall.2 
    ((dist_triangle _ (coordMap E.centre r τ s !₂[parabola 1, 1]) _).trans
    ?_)⟩
  rw [show dist (coordMap E.centre r τ s !₂[parabola 1, 1]) E.centre = r by
    rw [coordMap_parabola hs, Net.dist_polar, abs_of_pos hr]]
  have : dist (E.coord y) (coordMap E.centre r τ s !₂[parabola 1, 1]) ≤ r / 4 := hd
  linarith

/-- Near the point of height `1` the sectors are not met. -/
theorem arcDisc_not_sector {y : X} (hy : y ∈ (arcDisc hs hr hlt hoff τ).carrier) :
    dist (E.coord y) E.centre / 4 < |⟪E.coord y - E.centre, dir (τ + π / 2)⟫| := by
  have hz : (!₂[parabola 1, 1] : Plane) ∈ box := ⟨by norm_num [parabola], by norm_num⟩
  set w := E.coord y with hw
  set q := coordMap E.centre r τ s !₂[parabola 1, 1]
  have hd : ‖w - q‖ ≤ r / 4 := dist_eq_norm w q ▸ hy.2
  set B := ⟪w - E.centre, dir τ⟫
  set A := ⟪w - E.centre, dir (τ + π / 2)⟫
  have hdist : dist w E.centre ^ 2 = B ^ 2 + A ^ 2 := by
    rw [dist_eq_norm]
    conv_lhs => rw [Net.eq_combination τ (w - E.centre)]
    exact norm_sq_combination τ _ _
  refine not_le.1 (not_sector hdist ?_)
  have hproj : ∀ v : Plane, ‖v‖ = 1 → |⟪w - E.centre, v⟫ - ⟪q - E.centre, v⟫| ≤ r / 4 := by
    intro v hv
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact hd)
  have hq1 : |⟪q - E.centre, dir (τ + π / 2)⟫| = r * cos (1 / 4) := by
    have hg := (parabola_pos 1).ne'
    rw [inner_coordMap, abs_mul, show |-s| = 1 by rcases hs with rfl | rfl <;> simp, one_mul]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [mul_div_cancel₀ _ hg, abs_of_pos]
    exact mul_pos hr (lt_trans (by norm_num) (cos_quarter_ge hz))
  have hq0 : |⟪q - E.centre, dir τ⟫| ≤ r / 4 := by
    rw [show q - E.centre = _ from add_sub_cancel_left _ _, (Net.inner_combination τ _ _).1,
      abs_mul, abs_of_pos hr]
    simp only [Matrix.cons_val_one]
    exact (mul_le_mul_of_nonneg_left abs_sin_le_abs hr.le).trans (by norm_num; linarith)
  have hA : r * (1 / 3) ≤ |A| := by
    have h1 := hproj _ (Net.norm_dir (τ + π / 2))
    have h2 := abs_sub_abs_le_abs_sub (⟪q - E.centre, dir (τ + π / 2)⟫) A
    rw [abs_sub_comm] at h1
    have h3 : (4 / 5 : ℝ) < cos (1 / 4) := by simpa using cos_quarter_ge hz
    nlinarith
  have hB : |B| ≤ r * (13 / 20) := by
    have h1 := hproj _ (Net.norm_dir τ)
    linarith [abs_sub_abs_le_abs_sub B (⟪q - E.centre, dir τ⟫)]
  nlinarith [sq_abs A, sq_abs B, pow_le_pow_left₀ (by positivity) hA 2,
    pow_le_pow_left₀ (abs_nonneg B) hB 2]

/-- The disc around the point of height `1` is in the coordinates. -/
theorem arcDisc_subset_image {y : X} (hy : y ∈ (arcDisc hs hr hlt hoff τ).carrier) :
    ∃ z ∈ openBox, y = E.coord.symm (coordMap E.centre r τ s z) := by
  have hz : (!₂[parabola 1, 1] : Plane) ∈ box := ⟨by norm_num [parabola], by norm_num⟩
  set w := E.coord y with hw
  set q := coordMap E.centre r τ s !₂[parabola 1, 1] with hq
  have hd : ‖w - q‖ ≤ r / 4 := dist_eq_norm w q ▸ hy.2
  set B := ⟪w - E.centre, dir τ⟫
  set A := ⟪w - E.centre, dir (τ + π / 2)⟫
  have hproj : ∀ v : Plane, ‖v‖ = 1 → |⟪w - E.centre, v⟫ - ⟪q - E.centre, v⟫| ≤ r / 4 := by
    intro v hv
    rw [← inner_sub_left, sub_sub_sub_cancel_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [hv, mul_one]; exact hd)
  have hB := abs_le.1 (hproj _ (Net.norm_dir τ))
  rw [show q - E.centre = _ from add_sub_cancel_left _ _, (Net.inner_combination τ _ _).1] at hB
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hB
  have hA := abs_le.1 (hproj _ (Net.norm_dir (τ + π / 2)))
  rw [inner_coordMap] at hA
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_div_cancel₀ _ (parabola_pos 1).ne'] at hA
  -- the height
  have hsin : sin (1 / 4) ≤ 1 / 4 := sin_le (by norm_num)
  have hsin' : 1 / 4 - 1 / 32 ≤ sin (1 / 4) := by
    refine le_trans ?_ (sin_ge_sub_cube (by norm_num))
    norm_num
  have hb1 : B / r ≤ 1 / 2 := by rw [div_le_iff₀ hr]; nlinarith [hB.2]
  have hb0 : -(1 / 32) ≤ B / r := by rw [le_div_iff₀ hr]; nlinarith [hB.1]
  set β := arcsin (B / r) with hβ
  have hβs : sin β = B / r := sin_arcsin (by linarith) (by linarith)
  have hpi := pi_lt_d2
  have hpi' := pi_gt_three
  have hβ1 : β ≤ π / 6 := by
    rw [hβ, show π / 6 = arcsin (sin (π / 6)) from (arcsin_sin (by linarith) (by linarith)).symm,
      sin_pi_div_six]
    exact monotone_arcsin hb1
  have hβ0 : -(1 / 16) < β := by
    refine lt_of_lt_of_le ?_ (monotone_arcsin hb0)
    have h2 : (1 / 32 : ℝ) < sin (1 / 16) := by
      refine lt_of_lt_of_le ?_ (mul_le_sin (by norm_num) (by linarith))
      rw [div_mul_eq_mul_div, lt_div_iff₀ pi_pos]
      linarith
    refine (lt_arcsin_iff_sin_lt ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).2 ?_
    rw [sin_neg]
    linarith
  have hc : 0.857 < cos β := by
    refine lt_of_lt_of_le ?_ one_sub_sq_div_two_le_cos
    have : β ^ 2 ≤ (π / 6) ^ 2 := sq_le_sq' (by linarith) hβ1
    nlinarith
  have hg1 := three_halves_le_parabola (4 * β)
  have hg : parabola (4 * β) ≤ 2.84 := by
    unfold parabola
    have : (4 * β - 1 / 2) ^ 2 ≤ 2.68 := by nlinarith
    linarith
  have hsc : cos (1 / 4) ≤ 1 := cos_le_one _
  have hc4 : (4 / 5 : ℝ) < cos (1 / 4) := by simpa using cos_quarter_ge hz
  have hs2 : -s * -s = 1 := by rcases hs with rfl | rfl <;> norm_num
  set a := -s * A with ha
  have ha' : r * cos (1 / 4) - r / 4 ≤ a ∧ a ≤ r * cos (1 / 4) + r / 4 := by
    rcases hs with e | e <;> rw [ha, e] <;> rw [e] at hA <;> constructor <;>
      linarith [hA.1, hA.2]
  have hk : 0 < r * cos β / parabola (4 * β) := div_pos (mul_pos hr (by linarith)) (parabola_pos _)
  set x := a / (r * cos β / parabola (4 * β)) with hx
  have hx0 : 0 ≤ x := div_nonneg (by nlinarith [ha'.1]) hk.le
  have hx1 : x < 17 / 4 := by
    rw [hx, div_lt_iff₀ hk, mul_div_assoc', lt_div_iff₀ (parabola_pos _)]
    have h1 : a * parabola (4 * β) ≤ 5 / 4 * r * 2.84 :=
      mul_le_mul (by nlinarith [ha'.2]) hg (parabola_pos _).le (by positivity)
    nlinarith [mul_lt_mul_of_pos_left hc hr]
  refine ⟨!₂[x, 4 * β], ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  iterate 4 (simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith)
  have hxk : x * (r * cos β / parabola (4 * β)) = a := div_mul_cancel₀ _ hk.ne'
  have hwe : coordMap E.centre r τ s !₂[x, 4 * β] = w := by
    simp only [coordMap, Matrix.cons_val_zero, Matrix.cons_val_one,
      show 4 * β / 4 = β by ring, hxk, hβs, mul_div_cancel₀ _ hr.ne']
    rw [ha, ← mul_assoc, hs2, one_mul, ← Net.eq_combination τ (w - E.centre), add_sub_cancel]
  rw [hwe]
  exact (E.coord.left_inv (E.coord_source ▸ hy.1)).symm

include haround hcircle in
/-- **The set near the point of height `1` is a star with the two rays along the parabola.** -/
theorem isStar_arc :
    Net.IsStar G (arcDisc hs hr hlt hoff τ) (arcAngle r τ s) where
  pos := two_pos
  continuous j := continuous_const.add (continuous_const.mul
    ((continuous_arcsin.comp (continuous_id.div_const _)).add continuous_const))
  smooth j := by
    refine contDiffOn_const.add (contDiffOn_const.mul (ContDiffOn.add ?_ contDiffOn_const))
    intro ρ hρ
    have hρ' : ρ ≤ r / 4 := hρ.2
    have h1 : ρ / (2 * r) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h2 : (-1 : ℝ) < ρ / (2 * r) :=
      lt_of_lt_of_le (by norm_num) (div_nonneg hρ.1 (by positivity))
    exact ((contDiffAt_arcsin h2.ne' h1.ne).comp ρ
      (contDiffAt_id.div_const _)).contDiffWithinAt
  separated ρ hρ i j hij := by
    by_contra hne
    obtain ⟨m, hm⟩ := Net.dir_eq_dir_iff.1 hij
    have hρ' : ρ ≤ r / 4 := hρ.2
    set α := arcsin (ρ / (2 * r))
    have ha : 0 ≤ α := arcsin_nonneg.2 (div_nonneg hρ.1 (by positivity))
    have ha' : α < π / 2 := arcsin_lt_pi_div_two.2 (by rw [div_lt_one (by positivity)]; linarith)
    have key : ((m : ℝ) * (2 * π) = 2 * α + π) ∨ ((m : ℝ) * (2 * π) = -(2 * α + π)) := by
      simp only [arcAngle] at hm
      rcases hs with rfl | rfl <;> fin_cases i <;> fin_cases j <;>
        first
          | exact absurd rfl hne
          | (simp [raySide] at hm; first | exact Or.inl (by linarith) | exact Or.inr (by linarith))
    have hpi := pi_pos
    rcases key with e | e
    · have h1 : (0 : ℝ) < m := by nlinarith
      have h2 : (m : ℝ) < 1 := by nlinarith
      have : 0 < m ∧ m < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      omega
    · have h1 : (m : ℝ) < 0 := by nlinarith
      have h2 : (-1 : ℝ) < m := by nlinarith
      have : -1 < m ∧ m < 0 := ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
      omega
  image_eq := by
    set q := coordMap E.centre r τ s !₂[parabola 1, 1] with hq
    set W := arcDisc hs hr hlt hoff τ
    have hq' : q = polar E.centre r (circleAngle τ s 1) := coordMap_parabola hs 1
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, ⟨hyG, hyW⟩, rfl⟩
      have hyE := arcDisc_carrier_subset hs hr hlt hoff hyW
      rcases haround y hyE hyG with hd | ⟨-, hd⟩
      swap
      · exact absurd hd (not_le.2 (arcDisc_not_sector hs hr hlt hoff hyW))
      obtain ⟨φ, hφ⟩ := Net.exists_polar_eq E.centre (E.coord y)
      rw [hd] at hφ
      set γ := circleAngle τ s 1
      set δ := toIocMod two_pi_pos (-π) (φ - γ) with hδ
      have hδm := toIocMod_mem_Ioc two_pi_pos (-π) (φ - γ)
      have hyδ : E.coord y = polar E.centre r (γ + δ) := by
        have hdir : dir (γ + δ) = dir φ := Net.dir_eq_dir_iff.2
          ⟨toIocDiv two_pi_pos (-π) (φ - γ), by rw [hδ, toIocMod, zsmul_eq_mul]; ring⟩
        rw [← hφ]
        simp only [polar, hdir]
      rcases eq_or_ne δ 0 with h0 | h0
      · left
        show E.coord y = q
        rw [hyδ, h0, add_zero, hq']
      right
      -- the side and the distance
      obtain ⟨j, α, hα, hδα⟩ : ∃ j, ∃ α ∈ Ioc (0 : ℝ) (π / 2),
          δ = 2 * (s * raySide j) * α := by
        rcases lt_or_gt_of_ne h0 with hneg | hpos
        · refine ⟨if s = 1 then 1 else 0, -δ / 2, ⟨by linarith, by linarith [hδm.1]⟩, ?_⟩
          rcases hs with rfl | rfl <;> norm_num [raySide] <;> ring
        · refine ⟨if s = 1 then 0 else 1, δ / 2, ⟨by linarith, by linarith [hδm.2]⟩, ?_⟩
          rcases hs with rfl | rfl <;> norm_num [raySide] <;> ring
      set ρ := 2 * r * sin α with hρdef
      have hsin : 0 ≤ sin α := sin_nonneg_of_nonneg_of_le_pi hα.1.le (by linarith [hα.2, pi_pos])
      have harc : arcsin (ρ / (2 * r)) = α := by
        rw [hρdef, mul_div_cancel_left₀ _ (by positivity)]
        exact arcsin_sin (by linarith [hα.1, pi_pos]) hα.2
      have hρ0 : 0 ≤ ρ := by positivity
      have hρ2 : |ρ| ≤ 2 * r := by
        rw [abs_of_nonneg hρ0]
        nlinarith [sin_le_one α]
      have hpt : polar q ρ (arcAngle r τ s j ρ) = E.coord y := by
        rw [hq, polar_arcAngle hs hr j hρ2, coordMap_parabola hs, hyδ, hδα]
        congr 1
        simp only [γ, circleAngle, rayHeight, harc]
        ring
      refine mem_iUnion.2 ⟨j, ρ, ⟨hρ0, ?_⟩, hpt⟩
      have hle : dist (E.coord y) q ≤ r / 4 := hyW.2
      rw [← hpt, Net.dist_polar, abs_of_nonneg hρ0] at hle
      exact hle
    · intro z hz
      have hzb : z ∈ closedBall q W.radius :=
        Net.rays_subset_closedBall _ _ W.radius_pos.le hz
      have hzc : dist z E.centre = r := by
        rcases hz with rfl | hz
        · rw [show W.centre = q from rfl, hq', Net.dist_polar, abs_of_pos hr]
        · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hz
          have hρ' : ρ ≤ r / 4 := hρ.2
          beta_reduce
          rw [show W.centre = coordMap E.centre r τ s !₂[parabola 1, 1] from rfl,
            polar_arcAngle hs hr j (by rw [abs_of_nonneg hρ.1]; linarith), coordMap_parabola hs,
            Net.dist_polar, abs_of_pos hr]
      have hzu : z ∈ Net.upper := by
        have h := (PiLp.dist_apply_le (p := 2) z E.centre 0).trans_eq hzc
        rw [Real.dist_eq] at h
        show 0 ≤ z 0
        linarith [(abs_le.1 h).1]
      have hzE : z ∈ closedBall E.centre E.radius ∩ Net.upper :=
        ⟨mem_closedBall.2 (by linarith), hzu⟩
      have hinv : E.coord (E.coord.symm z) = z := E.coord.right_inv (E.subset_target hzE)
      have hyE : E.coord.symm z ∈ E.carrier := E.carrier_eq_image ▸ mem_image_of_mem _ hzE
      refine ⟨E.coord.symm z, ⟨hcircle _ hyE (by rw [hinv]; exact hzc), hyE.1, ?_⟩, hinv⟩
      show E.coord (E.coord.symm z) ∈ closedBall q W.radius
      rwa [hinv]

end DefectTQFT.FRS.BulkPiece

end
