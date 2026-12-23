/-
The dual ribbon graph inside one ordered tetrahedron.
-/
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The dual graph in the model tetrahedron

The model tetrahedron has the edge from `1` to `3` at the height `-1` and the edge from `0` to `2`
at the height `1`.  The part of the dual ribbon graph in it is a coupon at the centre with four
legs to the barycentres of the faces: the faces `013` and `123` below, left and right, the faces
`023` and `012` above, left and right.  The legs turn by a quarter turn around the vertical axis,
run straight towards the centre near the faces and are framed there by the difference of the
first and last vertex of their face.  With the heights read downwards this is the graph in a
tetrahedron of the other orientation.

## Main results

* `DefectTQFT.DualModel.leg_mem_openTetrahedron`, `DefectTQFT.DualModel.leg_injective`,
  `DefectTQFT.DualModel.square_injective`: the piece is embedded in the open tetrahedron.
* `DefectTQFT.DualModel.linearIndependent_legFraming`: the legs are framed.
* `DefectTQFT.DualModel.isLegAt_leg`: they are attached to the coupon.
-/

open Set RibbonGraphB
open scoped ContDiff

noncomputable section

namespace DefectTQFT.DualModel

/-- The vertices of the model tetrahedron. -/
def vertex : Fin 4 → ℝ × ℝ × ℝ :=
  ![(0, -1, 1), (1, 0, -1), (0, 1, 1), (-1, 0, -1)]

/-- The barycentric coordinates in the model tetrahedron. -/
def bary (p : ℝ × ℝ × ℝ) : Fin 4 → ℝ :=
  ![(1 + p.2.2) / 4 - p.2.1 / 2, (1 - p.2.2) / 4 + p.1 / 2,
    (1 + p.2.2) / 4 + p.2.1 / 2, (1 - p.2.2) / 4 - p.1 / 2]

/-- The open model tetrahedron. -/
def openTetrahedron : Set (ℝ × ℝ × ℝ) :=
  {p | ∀ i, 0 < bary p i}

/-- The angle of the piece at a height: a quarter turn in two equal steps. -/
def angle (z : ℝ) : ℝ :=
  -(Real.pi / 4) *
    (Real.smoothTransition (10 * z + 2) + Real.smoothTransition (10 * z - 1))

/-- The distance of the legs from the axis at a height: `1 / 10` near the coupon and the height
near the faces. -/
def radius (z : ℝ) : ℝ :=
  1 / 10 + Real.smoothTransition (20 * z - 4) * (z - 1 / 10) +
    Real.smoothTransition (-20 * z - 4) * (-z - 1 / 10)

/-- The point at the signed distance `r` from the axis in the turned plane at the height `z`. -/
def turn (z r : ℝ) : ℝ × ℝ × ℝ :=
  (-r * Real.sin (angle z), r * Real.cos (angle z), z)

/-- The front of the turned plane at a height. -/
def front (z : ℝ) : ℝ × ℝ × ℝ :=
  (Real.cos (angle z), Real.sin (angle z), 0)

/-- The side of the leg to the face opposite a vertex: `-1` on the left and `1` on the right. -/
def side : Fin 4 → ℝ :=
  ![1, -1, -1, 1]

/-- Whether the leg to the face opposite a vertex leaves the coupon upwards. -/
def isUpper : Fin 4 → Bool :=
  ![false, true, false, true]

/-- The height on a leg: from the coupon at `0` to the face at `1`. -/
def height (j : Fin 4) (t : ℝ) : ℝ :=
  outward (isUpper j) * (1 / 20 + 17 / 60 * t)

/-- The leg to the face opposite the vertex `j`, from the coupon to the barycentre of the face. -/
def leg (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  turn (height j t) (side j * radius (height j t))

/-- The first vertex of the face opposite `j`. -/
def firstVertex : Fin 4 → Fin 4 :=
  ![1, 0, 0, 0]

/-- The last vertex of the face opposite `j`. -/
def lastVertex : Fin 4 → Fin 4 :=
  ![3, 3, 3, 2]

/-- The step from `0` to `1` between the heights `1 / 4` and `3 / 10`, in absolute value. -/
def blend (z : ℝ) : ℝ :=
  Real.smoothTransition (20 * z - 5) + Real.smoothTransition (-20 * z - 5)

/-- The framing of a leg: the front of the turned plane near the coupon, half the difference of
the first and the last vertex of the face near the face. -/
def legFraming (j : Fin 4) (t : ℝ) : ℝ × ℝ × ℝ :=
  (1 - blend (height j t)) • front (height j t) +
    (blend (height j t) / 2) • (vertex (firstVertex j) - vertex (lastVertex j))

/-- The coupon, in the plane of the middle angle. -/
def square (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2), 3 / 5 * (q.1 - 1 / 2) * (Real.sqrt 2 / 2),
    (q.2 - 1 / 2) / 10)

/-- The port of the leg to the face opposite a vertex. -/
def port (j : Fin 4) : ℝ :=
  (3 + side j) / 6

theorem bary_vertex (i j : Fin 4) : bary (vertex i) j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [bary, vertex] <;> norm_num

theorem sum_bary (p : ℝ × ℝ × ℝ) : ∑ i, bary p i = 1 := by
  simp [Fin.sum_univ_four, bary]
  ring

theorem sum_bary_smul_vertex (p : ℝ × ℝ × ℝ) : ∑ i, bary p i • vertex i = p := by
  simp [Fin.sum_univ_four, bary, vertex]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

theorem isOpen_openTetrahedron : IsOpen openTetrahedron := by
  simp only [openTetrahedron, ofPred_forall]
  refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const ?_
  fin_cases i <;> simp [bary] <;> fun_prop

section Angle

theorem angle_eq_zero {z : ℝ} (h : z ≤ -1 / 5) : angle z = 0 := by
  rw [angle, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  simp

theorem angle_eq_middle {z : ℝ} (h : |z| ≤ 1 / 10) : angle z = -(Real.pi / 4) := by
  rw [abs_le] at h
  rw [angle, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem angle_eq_quarter {z : ℝ} (h : 1 / 5 ≤ z) : angle z = -(Real.pi / 2) := by
  rw [angle, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem radius_eq_tenth {z : ℝ} (h : |z| ≤ 1 / 5) : radius z = 1 / 10 := by
  rw [abs_le] at h
  rw [radius, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem radius_eq_abs {z : ℝ} (h : 1 / 4 ≤ |z|) : radius z = |z| := by
  rcases le_abs'.1 h with h | h
  · rw [radius, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), abs_of_neg (by linarith)]
    ring
  · rw [radius, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), abs_of_pos (by linarith)]
    ring

theorem tenth_le_radius (z : ℝ) : 1 / 10 ≤ radius z ∧ radius z ≤ max (1 / 10) |z| := by
  have a₀ := Real.smoothTransition.nonneg (20 * z - 4)
  have a₁ := Real.smoothTransition.le_one (20 * z - 4)
  have b₀ := Real.smoothTransition.nonneg (-20 * z - 4)
  have b₁ := Real.smoothTransition.le_one (-20 * z - 4)
  rcases lt_trichotomy |z| (1 / 5) with h | h | h
  · rw [radius_eq_tenth h.le]
    exact ⟨le_rfl, le_max_left _ _⟩
  · rw [radius_eq_tenth h.le]
    exact ⟨le_rfl, le_max_left _ _⟩
  · rw [max_eq_right (by linarith)]
    rcases lt_abs.1 h with h' | h'
    · rw [radius, Real.smoothTransition.zero_of_nonpos (by linarith : -20 * z - 4 ≤ 0),
        abs_of_pos (by linarith)]
      constructor <;> nlinarith
    · rw [radius, Real.smoothTransition.zero_of_nonpos (by linarith : 20 * z - 4 ≤ 0),
        abs_of_neg (by linarith)]
      constructor <;> nlinarith

theorem radius_pos (z : ℝ) : 0 < radius z :=
  lt_of_lt_of_le (by norm_num) (tenth_le_radius z).1

theorem contDiff_angle : ContDiff ℝ ∞ angle := by
  unfold angle
  exact contDiff_const.mul ((Real.smoothTransition.contDiff.comp (by fun_prop)).add
    (Real.smoothTransition.contDiff.comp (by fun_prop)))

theorem contDiff_radius : ContDiff ℝ ∞ radius := by
  unfold radius
  exact (contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (by fun_prop))).add ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul (by fun_prop))

theorem contDiff_blend : ContDiff ℝ ∞ blend := by
  unfold blend
  exact (Real.smoothTransition.contDiff.comp (by fun_prop)).add
    (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem blend_mem_Icc (z : ℝ) : blend z ∈ Icc (0 : ℝ) 1 := by
  have a₀ := Real.smoothTransition.nonneg (20 * z - 5)
  have a₁ := Real.smoothTransition.le_one (20 * z - 5)
  have b₀ := Real.smoothTransition.nonneg (-20 * z - 5)
  have b₁ := Real.smoothTransition.le_one (-20 * z - 5)
  rcases le_total 0 z with h | h
  · rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith : -20 * z - 5 ≤ 0)]
    constructor <;> linarith
  · rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith : 20 * z - 5 ≤ 0)]
    constructor <;> linarith

theorem blend_eq_zero {z : ℝ} (h : |z| ≤ 1 / 4) : blend z = 0 := by
  rw [abs_le] at h
  rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

theorem blend_eq_one {z : ℝ} (h : 3 / 10 ≤ |z|) : blend z = 1 := by
  rcases le_abs'.1 h with h | h
  · rw [blend, Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), zero_add]
  · rw [blend, Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]

end Angle

section Leg

theorem abs_outward (e : Bool) : |outward e| = 1 := by
  cases e <;> simp [outward]

theorem abs_side (j : Fin 4) : |side j| = 1 := by
  fin_cases j <;> simp [side]

theorem leg_snd_snd (j : Fin 4) (t : ℝ) : (leg j t).2.2 = height j t :=
  rfl

theorem abs_height {j : Fin 4} {t : ℝ} (ht : 0 ≤ t) : |height j t| = 1 / 20 + 17 / 60 * t := by
  rw [height, abs_mul, abs_outward, one_mul, abs_of_nonneg (by positivity)]

theorem contDiff_height (j : Fin 4) : ContDiff ℝ ∞ (height j) := by
  unfold height
  fun_prop

theorem deriv_height (j : Fin 4) (t : ℝ) :
    deriv (height j) t = outward (isUpper j) * (17 / 60) := by
  have h : HasDerivAt (height j) (outward (isUpper j) * (17 / 60 * 1)) t :=
    (((hasDerivAt_id t).const_mul (17 / 60 : ℝ)).const_add (1 / 20 : ℝ)).const_mul _
  simpa using h.deriv

theorem contDiff_leg (j : Fin 4) : ContDiff ℝ ∞ (leg j) := by
  have ha := contDiff_angle.comp (contDiff_height j)
  have hr := contDiff_const (c := side j) |>.mul (contDiff_radius.comp (contDiff_height j))
  exact (hr.neg.mul ha.sin).prodMk ((hr.mul ha.cos).prodMk (contDiff_height j))

theorem contDiff_legFraming (j : Fin 4) : ContDiff ℝ ∞ (legFraming j) := by
  have ha := contDiff_angle.comp (contDiff_height j)
  have hb := contDiff_blend.comp (contDiff_height j)
  exact ((contDiff_const.sub hb).smul (ha.cos.prodMk (ha.sin.prodMk (contDiff_const (c := (0 : ℝ)))))).add
    ((hb.div_const 2).smul contDiff_const)

theorem leg_one (j : Fin 4) :
    leg j 1 = (3 : ℝ)⁻¹ • (∑ i ∈ Finset.univ.erase j, vertex i : ℝ × ℝ × ℝ) := by
  have hd : ∀ j, |height j 1| = 1 / 3 := fun j => by
    rw [abs_height zero_le_one]; norm_num
  have ha : angle (height j 1) = if isUpper j then -(Real.pi / 2) else 0 := by
    cases h : isUpper j <;> simp only [height, h, outward]
    · exact angle_eq_zero (by norm_num)
    · exact angle_eq_quarter (by norm_num)
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ j), Fin.sum_univ_four, leg,
    radius_eq_abs (by rw [hd]; norm_num), hd, turn, ha]
  fin_cases j <;> simp [height, side, isUpper, outward, vertex] <;> norm_num

/-- A leg lies in the open tetrahedron up to its end. -/
theorem leg_mem_openTetrahedron (j : Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    leg j t ∈ openTetrahedron := by
  set z := height j t with hz
  have hz3 : |z| < 1 / 3 := by rw [hz, abs_height ht.1]; linarith [ht.2]
  have hr : radius z < 1 / 3 := (tenth_le_radius z).2.trans_lt (max_lt (by norm_num) hz3)
  have key : ∀ c : ℝ, |c| ≤ 1 → |side j * radius z * c| ≤ radius z := fun c hc => by
    rw [abs_mul, abs_mul, abs_side, one_mul, abs_of_pos (radius_pos z)]
    exact mul_le_of_le_one_right (radius_pos z).le hc
  have hs := abs_le.1 (key _ (Real.abs_sin_le_one (angle z)))
  have hc := abs_le.1 (key _ (Real.abs_cos_le_one (angle z)))
  have hz' := abs_lt.1 hz3
  intro i
  fin_cases i <;> simp only [leg, turn, bary, ← hz] <;> simp <;> linarith

/-- Two points of legs are one only if they are the same. -/
theorem leg_injective {j j' : Fin 4} {t t' : ℝ} (ht : 0 ≤ t) (ht' : 0 ≤ t')
    (h : leg j t = leg j' t') : j = j' ∧ t = t' := by
  have hz : height j t = height j' t' := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have hup : isUpper j = isUpper j' := by
    simp only [height] at hz
    cases hj : isUpper j <;> cases hj' : isUpper j' <;>
      simp only [hj, hj', outward] at hz ⊢ <;> simp at hz ⊢ <;> linarith
  have he : t = t' := by
    have := congrArg abs hz
    rw [abs_height ht, abs_height ht'] at this
    linarith
  refine ⟨?_, he⟩
  have h₁ := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
  have h₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  simp only [leg, turn, ← hz] at h₁ h₂
  have hside : side j = side j' := by
    refine mul_right_cancel₀ (radius_pos (height j t)).ne' ?_
    linear_combination (-Real.sin (angle (height j t))) * h₁ + Real.cos (angle (height j t)) * h₂ -
      (side j * radius (height j t) - side j' * radius (height j t)) *
        Real.sin_sq_add_cos_sq (angle (height j t))
  fin_cases j <;> fin_cases j' <;> simp [side, isUpper] at hside hup ⊢ <;> norm_num at hside

theorem deriv_leg_snd_snd (j : Fin 4) (t : ℝ) :
    (deriv (leg j) t).2.2 = outward (isUpper j) * (17 / 60) := by
  rw [← deriv_height j t]
  exact (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
      ((contDiff_leg j).differentiable (by simp) t).hasDerivAt).deriv.symm

end Leg

section Square

theorem contDiff_square : ContDiff ℝ ∞ square := by
  unfold square
  fun_prop

theorem fderiv_square (q w : ℝ × ℝ) : fderiv ℝ square q w =
    (3 / 5 * w.1 * (Real.sqrt 2 / 2), 3 / 5 * w.1 * (Real.sqrt 2 / 2), w.2 / 10) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    ((3 / 5 * (Real.sqrt 2 / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (((3 / 5 * (Real.sqrt 2 / 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((10 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ))
  have e : square = fun p => L p + square 0 := by
    funext p
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [L, square] <;> ring
  have h : HasFDerivAt square L q := by
    rw [e]
    exact L.hasFDerivAt.add_const _
  rw [h.fderiv]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [L] <;> ring

theorem square_injective : Function.Injective square := by
  intro p q h
  have h₁ := congrArg (fun x : ℝ × ℝ × ℝ => x.1) h
  have h₂ := congrArg (fun x : ℝ × ℝ × ℝ => x.2.2) h
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  simp only [square] at h₁ h₂
  exact Prod.ext (by nlinarith) (by linarith)

theorem square_mem_openTetrahedron {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    square q ∈ openTetrahedron := by
  obtain ⟨⟨h₁, h₁'⟩, h₂, h₂'⟩ := hq
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have hs₀ : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  intro i
  fin_cases i <;> simp [square, bary] <;> nlinarith

theorem leg_ne_square {j : Fin 4} {t : ℝ} {q : ℝ × ℝ} (ht : 0 < t) (hq : q ∈ unitSquare) :
    leg j t ≠ square q := by
  intro h
  have hz : height j t = (q.2 - 1 / 2) / 10 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  have := congrArg abs hz
  rw [abs_height ht.le] at this
  have : |(q.2 - 1 / 2) / 10| ≤ 1 / 20 :=
    abs_le.2 ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩
  linarith

theorem leg_zero (j : Fin 4) : leg j 0 = square (port j, level (isUpper j)) := by
  have hd : |height j 0| = 1 / 20 := by rw [abs_height le_rfl]; norm_num
  rw [leg, turn, angle_eq_middle (by rw [hd]; norm_num), radius_eq_tenth (by rw [hd]; norm_num),
    Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four, Real.cos_pi_div_four]
  fin_cases j <;>
    (refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp [square, port, side, height, isUpper, outward, level] <;> ring)

theorem legFraming_zero (j : Fin 4) :
    legFraming j 0 = (Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0) := by
  have hd : |height j 0| = 1 / 20 := by rw [abs_height le_rfl]; norm_num
  rw [legFraming, blend_eq_zero (by rw [hd]; norm_num), front,
    angle_eq_middle (by rw [hd]; norm_num), Real.sin_neg, Real.cos_neg, Real.sin_pi_div_four,
    Real.cos_pi_div_four]
  simp

/-- Near the coupon a leg leaves its base straight upwards or downwards, framed by the front. -/
theorem deriv_leg_zero (j : Fin 4) : deriv (leg j) 0 = (0, 0, outward (isUpper j) * (17 / 60)) := by
  have hev : leg j =ᶠ[nhds 0] fun t => ((leg j 0).1, (leg j 0).2.1, height j t) := by
    filter_upwards [isOpen_Ioo.mem_nhds
      (show (0 : ℝ) ∈ Ioo (-(1 / 20) : ℝ) (1 / 20) by norm_num)] with t ht
    have hb : |height j t| ≤ 1 / 10 := by
      rw [height, abs_mul, abs_outward, one_mul, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    have hd : |height j 0| = 1 / 20 := by rw [abs_height le_rfl]; norm_num
    simp only [leg, turn, angle_eq_middle hb, radius_eq_tenth (hb.trans (by norm_num)),
      angle_eq_middle (hd.le.trans (by norm_num)), radius_eq_tenth (hd.le.trans (by norm_num))]
  rw [hev.deriv_eq]
  have h : HasDerivAt (fun t => ((leg j 0).1, (leg j 0).2.1, height j t))
      ((0 : ℝ), (0 : ℝ), deriv (height j) 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (leg j 0).1).prodMk ((hasDerivAt_const (0 : ℝ) (leg j 0).2.1).prodMk
      ((contDiff_height j).differentiable (by simp) 0).hasDerivAt)
  rw [h.deriv, deriv_height]

/-- The leg is attached to the coupon, by its start, as the legs of diagrams are. -/
theorem isLegAt_leg (j : Fin 4) :
    IsLegAt (leg j) (legFraming j) square false (isUpper j) (port j) := by
  refine ⟨leg_zero j, ⟨0, 17 / 6, by norm_num, ?_⟩, ?_⟩
  · rw [show level false = (0 : ℝ) from rfl, deriv_leg_zero, fderiv_square, fderiv_square]
    cases isUpper j <;> simp [outward] <;> norm_num
  · rw [show level false = (0 : ℝ) from rfl, legFraming_zero, fderiv_square, fderiv_square]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    simp only [det3]
    norm_num

end Square

section Framing

/-- The framing is nowhere tangent to its leg. -/
theorem linearIndependent_legFraming (j : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![deriv (leg j) t, legFraming j t] := by
  rw [LinearIndependent.pair_iff]
  intro a b h
  obtain ⟨hb₀, hb₁⟩ := blend_mem_Icc (height j t)
  have hz := deriv_leg_snd_snd j t
  rcases lt_or_ge |height j t| (1 / 4) with hlt | hge
  · have h₃ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
    simp [hz, legFraming, blend_eq_zero hlt.le, front] at h₃
    have ha : a = 0 := h₃.resolve_right (by cases isUpper j <;> simp [outward])
    subst ha
    have h₁ := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
    have h₂ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
    simp [legFraming, blend_eq_zero hlt.le, front] at h₁ h₂
    refine ⟨rfl, ?_⟩
    rcases h₁ with hb | hc
    · exact hb
    · rcases h₂ with hb | hs
      · exact hb
      · exact absurd (Real.sin_sq_add_cos_sq (angle (height j t))) (by rw [hs, hc]; norm_num)
  · -- near the face the leg is straight and the framing has a component off its plane
    have hopen : ∀ᶠ u in nhds t, 1 / 5 < |height j u| :=
      (isOpen_lt continuous_const (continuous_abs.comp (contDiff_height j).continuous)).mem_nhds
        (show 1 / 5 < |height j t| by linarith)
    have hu₀ : ∀ᶠ u in nhds t, 0 < u :=
      eventually_gt_nhds (by rw [abs_height ht.1] at hge; linarith)
    generalize hB : blend (height j t) = B at hb₀ hb₁
    cases hup : isUpper j
    · have hev : (fun u => (leg j u).1) =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [hopen, hu₀] with u hu hu'
        have : height j u ≤ -1 / 5 := by
          simp only [height, hup, outward] at hu ⊢
          simp at hu ⊢
          rcases lt_abs.1 hu with hu | hu <;> linarith
        simp [leg, turn, angle_eq_zero this]
      have hd : (deriv (leg j) t).1 = 0 := by
        have := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
          ((contDiff_leg j).differentiable (by simp) t).hasDerivAt).deriv
        simp only [Function.comp_def, ContinuousLinearMap.coe_fst'] at this
        rw [← this, hev.deriv_eq, deriv_const]
      have hz' : height j t ≤ -1 / 5 := by
        simp only [height, hup, outward, Bool.false_eq_true, if_false]
        linarith [ht.1, abs_height (j := j) ht.1]
      have h₁ := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h
      have hpos : 0 < (legFraming j t).1 := by
        have hf : (legFraming j t).1 = (1 - blend (height j t)) +
            blend (height j t) / 2 * (vertex (firstVertex j) - vertex (lastVertex j)).1 := by
          simp [legFraming, front, angle_eq_zero hz']
        rw [hf, hB]
        fin_cases j <;> simp [isUpper] at hup <;>
          simp [vertex, firstVertex, lastVertex] <;> linarith
      simp [hd] at h₁
      have hb : b = 0 := h₁.resolve_right hpos.ne'
      subst hb
      have h₃ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      simp [hz, hup, outward] at h₃
      exact ⟨h₃, rfl⟩
    · have hev : (fun u => (leg j u).2.1) =ᶠ[nhds t] fun _ => 0 := by
        filter_upwards [hopen, hu₀] with u hu hu'
        have : 1 / 5 ≤ height j u := by
          simp only [height, hup, outward] at hu ⊢
          simp at hu ⊢
          rcases lt_abs.1 hu with hu | hu <;> linarith
        simp [leg, turn, angle_eq_quarter this]
      have hd : (deriv (leg j) t).2.1 = 0 := by
        have := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt t
          ((contDiff_leg j).differentiable (by simp) t).hasDerivAt).deriv
        simp only [Function.comp_def, ContinuousLinearMap.coe_comp,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd'] at this
        rw [← this, hev.deriv_eq, deriv_const]
      have hz' : 1 / 5 ≤ height j t := by
        simp only [height, hup, outward, if_true]
        linarith [ht.1, abs_height (j := j) ht.1]
      have h₁ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
      have hneg : (legFraming j t).2.1 < 0 := by
        have hf : (legFraming j t).2.1 = -(1 - blend (height j t)) +
            blend (height j t) / 2 * (vertex (firstVertex j) - vertex (lastVertex j)).2.1 := by
          simp [legFraming, front, angle_eq_quarter hz']
        rw [hf, hB]
        fin_cases j <;> simp [isUpper] at hup <;>
          simp [vertex, firstVertex, lastVertex] <;> linarith
      simp [hd] at h₁
      have hb : b = 0 := h₁.resolve_right hneg.ne
      subst hb
      have h₃ := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
      simp [hz, hup, outward] at h₃
      exact ⟨h₃, rfl⟩

/-- Near the face the framing is half the difference of the first and last vertex. -/
theorem legFraming_eq {j : Fin 4} {t : ℝ} (ht : 9 / 10 ≤ t) :
    legFraming j t = (2 : ℝ)⁻¹ • (vertex (firstVertex j) - vertex (lastVertex j)) := by
  rw [legFraming, blend_eq_one (by rw [abs_height (by linarith)]; linarith)]
  simp

/-- Near the face the leg runs straight from the centre. -/
theorem leg_eq_smul {j : Fin 4} {t : ℝ} (ht : 4 / 5 ≤ t) :
    leg j t = (3 * (1 / 20 + 17 / 60 * t)) • leg j 1 := by
  have h : ∀ u : ℝ, 4 / 5 ≤ u → leg j u = (1 / 20 + 17 / 60 * u) •
      (if isUpper j then (side j, 0, 1) else (0, side j, -1) : ℝ × ℝ × ℝ) := by
    intro u hu
    have hd := abs_height (j := j) (show 0 ≤ u by linarith)
    rw [leg, radius_eq_abs (by rw [hd]; linarith), hd]
    cases hup : isUpper j <;> simp only [turn, height, hup, outward]
    · rw [angle_eq_zero (by simp; linarith)]
      simp; ring
    · rw [angle_eq_quarter (by simp; linarith)]
      simp; ring
  rw [h t ht, h 1 (by norm_num), smul_smul]
  congr 1
  ring

end Framing

end DefectTQFT.DualModel

end
