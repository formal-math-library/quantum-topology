/-
The two triangles of the diagonal diagram of the solid torus as cells.
-/
import Canon.Lemmas.BorderedFloer.DiagonalTorus.Symmetry
import Canon.Lemmas.FloerTheory.BorderedNice.Cell

/-!
# The two triangles of the diagonal diagram as cells

Each of the two triangles of the diagonal diagram of the solid torus is an embedded disc with a
corner at each of the two generators, whose boundary passes the puncture on the arcs.

## Main definitions

* `BorderedFloer.DiagonalCells.upperCell`, `BorderedFloer.DiagonalCells.lowerCell`: the cells.
-/

open Set Metric HeegaardFloer HeegaardFloer.AngleTorus BorderedFloer.AnalyticDiagramTest
open BorderedFloer.TriangleCurve Canon.Models Canon.Models.CayleyDisc
open FloerTheory.BorderedNice (Cell circlePoint)
open BorderedFloer.DiagonalCounts
open scoped Real

noncomputable section

namespace BorderedFloer.DiagonalCells

/-- The closed disc, sent to the closed triangle on the torus. -/
def upperMap (z : ℂ) : diagonalTorus.Surface := proj (lift z)

/-- The point of the closed disc. -/
def discPoint {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : CayleyDisc.Surface := ⟨z, hz⟩

/-- The map is injective on the closed disc and continuous. -/
theorem upperMap_spec :
    ContinuousOn upperMap (closedBall 0 1) ∧ InjOn upperMap (closedBall 0 1) :=
  ⟨continuous_proj.comp_continuousOn lift_spec.1, fun _ hz _ hw h =>
    congrArg val (triangleMap_injective (a₁ := discPoint hz) (a₂ := discPoint hw) h)⟩

/-- The open disc covers the open triangle. -/
theorem image_upperMap : upperMap '' ball 0 1 = proj '' upperTriangle := by
  ext a
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact triangleMap_interior (q := discPoint (ball_subset_closedBall hz))
      (mem_ball_zero_iff.1 hz)
  · intro ha
    obtain ⟨q, hq, rfl⟩ := exists_triangleMap_eq ha
    exact ⟨val q, mem_ball_zero_iff.2 hq, rfl⟩

/-- The edges of the triangle: arcs on the upper half circle, the diagonal on the lower one. -/
theorem upperMap_edges {t : ℝ} :
    (t ∈ Icc 0 π → upperMap (circlePoint t) ∈ diagonalTorus.alphaSet) ∧
      (t ∈ Icc π (2 * π) → upperMap (circlePoint t) ∈ diagonalTorus.betaSet) := by
  have hn : ‖val (discPoint (FloerTheory.BorderedNice.circlePoint_mem t))‖ = 1 :=
    FloerTheory.BorderedNice.norm_circlePoint t
  have him : (val (discPoint (FloerTheory.BorderedNice.circlePoint_mem t))).im = Real.sin t :=
    Complex.exp_ofReal_mul_I_im t
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨i, hi⟩ := (triangleMap_boundary hn).1 (by
      rw [him]
      exact Real.sin_nonneg_of_mem_Icc ht)
    exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
  · refine mem_iUnion.2 ⟨0, (triangleMap_boundary hn).2 ?_⟩
    rw [him, ← Real.sin_sub_two_pi]
    exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])

/-- The corners and the point at the puncture. -/
theorem upperMap_corners : upperMap (circlePoint 0) = AngleTorus.mk (Circle.exp π) 1 ∧
    upperMap (circlePoint π) = AngleTorus.mk 1 (Circle.exp π) ∧
    upperMap (circlePoint (π / 2)) = diagonalTorus.puncture := by
  obtain ⟨-, -, -, -, -, -, -, h1, hI, hm⟩ := lift_spec
  refine ⟨?_, ?_, ?_⟩
  · rw [upperMap, show circlePoint 0 = 1 by simp [circlePoint], h1]
    exact Prod.ext rfl (Circle.exp_zero)
  · rw [upperMap, show circlePoint π = -1 from Complex.exp_pi_mul_I, hm]
    refine Prod.ext ?_ ?_
    · change Circle.exp (-(π * Complex.I) : ℂ).re = 1
      simp
    · change Circle.exp (-(π * Complex.I) : ℂ).im = Circle.exp π
      rw [← DiagonalCounts.exp_pi_inv, ← Circle.exp_neg]
      simp
  · rw [upperMap, show circlePoint (π / 2) = Complex.I by
      rw [circlePoint, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I], hI]
    exact Prod.ext Circle.exp_zero Circle.exp_zero

/-- The inverse of the chart at the puncture. -/
theorem endChart_symm (w : ℂ) : diagonalTorus.endChart.symm w = proj (rotation.symm w) := by
  change AngleTorus.mk ((1 : Circle) * _) ((1 : Circle) * _) = _
  rw [one_mul, one_mul]
  rfl

/-- The turn in the chart at the puncture. -/
theorem rotation_symm_mul (r t : ℝ) :
    rotation.symm ((r : ℂ) * circlePoint t) = (r : ℂ) * circlePoint (t + π / 4) := by
  change (Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * _ = _
  rw [← Complex.exp_neg, mul_left_comm, circlePoint, circlePoint, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Near the puncture the triangle is the sector of the first chord. -/
theorem upperMap_sector : upperMap '' ball 0 1 ∩ diagonalTorus.endChart.symm '' ball 0 (1 / 2) =
    (fun q : ℝ × ℝ => diagonalTorus.endChart.symm ((q.1 : ℂ) * circlePoint q.2)) ''
      Ioo 0 (1 / 2) ×ˢ Ioo (-(3 * π / 4)) (-(π / 4)) := by
  have hπ := Real.pi_gt_three
  ext a
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, w, hw, h⟩
    rw [endChart_symm] at h
    obtain ⟨h1, h2, h3⟩ := lift_interior (mem_ball_zero_iff.1 hz)
    have hn : ‖rotation.symm w‖ < 1 / 2 := by
      change ‖(Complex.exp ((-(π / 4) : ℝ) * Complex.I))⁻¹ * w‖ < _
      rw [norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one, one_mul]
      exact mem_ball_zero_iff.1 hw
    have hre := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hn)
    have him := abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hn)
    have e : rotation.symm w = lift z := Complex.ext
      ((exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (congrArg Prod.fst h))
      ((exp_eq_exp_iff (abs_lt.2 ⟨by linarith, by linarith⟩)).1 (congrArg Prod.snd h))
    set v := lift z
    have hv : v ≠ 0 := fun h0 => by simp [h0] at h1
    have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
    have ha' := Complex.arg_neg_iff.2 h2
    refine ⟨(‖v‖, v.arg - π / 4), ⟨⟨norm_pos_iff.2 hv, by rw [← e]; exact hn⟩,
      by change _ < _ - _; linarith, by change _ - _ < _; linarith⟩, ?_⟩
    change diagonalTorus.endChart.symm ((‖v‖ : ℂ) * circlePoint (v.arg - π / 4)) = proj v
    rw [endChart_symm, rotation_symm_mul, sub_add_cancel, circlePoint,
      Complex.norm_mul_exp_arg_mul_I]
  · rintro ⟨⟨r, t⟩, ⟨⟨hr, hr'⟩, ht, ht'⟩, rfl⟩
    change 0 < r at hr
    change r < 1 / 2 at hr'
    change _ < t at ht
    change t < _ at ht'
    change diagonalTorus.endChart.symm ((r : ℂ) * circlePoint t) ∈ _
    have hc : 0 < Real.cos (t + π / 4) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hs : Real.sin (t + π / 4) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
    have e1 : ((r : ℂ) * circlePoint (t + π / 4)).re = r * Real.cos (t + π / 4) := by
      rw [Complex.re_ofReal_mul, circlePoint, Complex.exp_ofReal_mul_I_re]
    have e2 : ((r : ℂ) * circlePoint (t + π / 4)).im = r * Real.sin (t + π / 4) := by
      rw [Complex.im_ofReal_mul, circlePoint, Complex.exp_ofReal_mul_I_im]
    refine ⟨?_, _, ?_, rfl⟩
    · obtain ⟨z, hz, h⟩ := exists_lift_eq (w := (r : ℂ) * circlePoint (t + π / 4))
        (by rw [e1]; positivity) (by rw [e2]; exact mul_neg_of_pos_of_neg hr hs)
        (by rw [e1, e2]; nlinarith [Real.cos_le_one (t + π / 4), Real.neg_one_le_sin (t + π / 4)])
      refine ⟨z, mem_ball_zero_iff.2 hz, ?_⟩
      rw [endChart_symm, rotation_symm_mul, upperMap, h]
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.le,
        FloerTheory.BorderedNice.norm_circlePoint, mul_one]
      exact hr'

/-- The two generators have no common point. -/
theorem diff_generators : start.1 \ finish.1 = start.1 ∧ finish.1 \ start.1 = finish.1 :=
  ⟨sdiff_singleton_eq_self fun h => exp_pi_ne_one (congrArg Prod.fst h).symm,
    sdiff_singleton_eq_self fun h => exp_pi_ne_one (congrArg Prod.fst h)⟩

/-- The domain of the upper triangle is a cell. -/
def upperCell : Cell diagonalTorus start finish [{((0 : Fin 4), (1 : Fin 4))}] multiplicity where
  sides := 1
  sides_eq := Or.inl rfl
  param := upperMap
  continuousOn := upperMap_spec.1
  injOn := upperMap_spec.2
  isOpen_image := by
    rw [image_upperMap]
    exact isOpenMap_proj _ isOpen_pieces.1
  domain_eq a _ := by
    classical
    rw [image_upperMap]
    exact (indicator_apply (proj '' upperTriangle) (1 : AngleTorus → ℤ) a).symm
  corner i := i * π
  corner_lt i _ := by
    push_cast
    linarith [Real.pi_pos]
  corner_last := by
    push_cast
    ring
  bot_eq := by
    rw [(show Iio 1 = {0} by ext i; simp), image_singleton, diff_generators.1]
    simp only [mul_zero, Nat.cast_zero, zero_mul]
    exact congrArg _ upperMap_corners.1
  top_eq := by
    rw [(show Iio 1 = {0} by ext i; simp), image_singleton, diff_generators.2]
    simp only [mul_zero, zero_add, Nat.cast_one, one_mul]
    exact congrArg _ upperMap_corners.2.1
  alpha_arc i hi t ht := by
    obtain rfl : i = 0 := by omega
    exact upperMap_edges.1 (by simpa using ht)
  beta_arc i hi t ht := by
    obtain rfl : i = 0 := by omega
    exact upperMap_edges.2 (by simpa using ht)
  convex a ha := pointMeasureAt_corner (ha.imp (fun h => h.1) fun h => h.1)
  common a ha := by
    have h : (a : AngleTorus) ∈ start.1 \ finish.1 := diff_generators.1.symm ▸ ha.1
    exact absurd ha.2 h.2
  baseRay _ ha := if_neg (disjoint_right.1 disjoint_pieces (baseRay_subset_band ha))
  east := Or.inr ⟨(0, 1), by decide, rfl, rfl, ⟨π / 2, by
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, upperMap_corners.2.2⟩,
    1 / 2, by norm_num, upperMap_sector⟩
  index_eq := embeddedIndex_triangle

/-! ### The lower triangle -/

/-- The half turn keeps the curves. -/
theorem turn_image_curves : turn '' diagonalTorus.alphaSet = diagonalTorus.alphaSet ∧
    turn '' diagonalTorus.betaSet = diagonalTorus.betaSet :=
  ⟨Set.ext fun q => ⟨fun ⟨p, hp, e⟩ => e ▸ (turn_mem_iff p).1.2 hp,
      fun h => ⟨turn q, (turn_mem_iff q).1.2 h, turn_turn q⟩⟩,
    Set.ext fun q => ⟨fun ⟨p, hp, e⟩ => e ▸ (turn_mem_iff p).2.1.2 hp,
      fun h => ⟨turn q, (turn_mem_iff q).2.1.2 h, turn_turn q⟩⟩⟩

/-- The half turn fixes the generators. -/
theorem turn_mem_generators {a : diagonalTorus.Surface} (ha : a ∈ start.1 ∪ finish.1) :
    turn a ∈ start.1 ∪ finish.1 :=
  ha.imp (fun h => turn_fixed.2.1 ▸ mem_image_of_mem turn h)
    fun h => turn_fixed.2.2 ▸ mem_image_of_mem turn h

/-- The point measure of the lower triangle at each corner is a quarter. -/
theorem pointMeasureAt_turn {a : diagonalTorus.Surface} (ha : a ∈ start.1 ∪ finish.1) :
    FloerAnalysis.pointMeasureAt (fun _ : Fin 1 => diagonalTorus.alphaSet)
      (fun _ : Fin 1 => diagonalTorus.betaSet) (multiplicity ∘ turn) a = 1 / 4 := by
  have h := FloerAnalysis.pointMeasureAt_image (h := turn) (f := multiplicity)
    (a := fun _ : Fin 1 => diagonalTorus.alphaSet) (b := fun _ : Fin 1 => diagonalTorus.betaSet)
    (by
      simp only [turn_image_curves, FloerAnalysis.offCurves, FloerAnalysis.curveUnion, iUnion_const]
      exact isDomain_triangle.1) a
  simp only [turn_image_curves] at h
  rw [← h]
  exact pointMeasureAt_corner (turn_mem_generators ha)

/-- The half turn is an involution on sets. -/
theorem mem_turn_image {s : Set diagonalTorus.Surface} {a : diagonalTorus.Surface} :
    a ∈ turn '' s ↔ turn a ∈ s :=
  ⟨fun ⟨p, hp, e⟩ => e ▸ (turn_turn p).symm ▸ hp, fun h => ⟨turn a, h, turn_turn a⟩⟩

/-- The half turn in the chart at the puncture. -/
theorem turn_endChart_symm (w : ℂ) :
    turn (diagonalTorus.endChart.symm w) = diagonalTorus.endChart.symm (-w) := by
  have h : rotation.symm (-w) = -rotation.symm w := mul_neg _ _
  rw [endChart_symm, endChart_symm, h]
  exact (turn_apply _).trans (Prod.ext (Circle.exp_neg _).symm (Circle.exp_neg _).symm)

/-- Half a turn of a point of the circle. -/
theorem neg_circlePoint (t : ℝ) : -circlePoint t = circlePoint (t - π) := by
  rw [circlePoint, circlePoint, Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I,
    div_neg, div_one]

/-- Near the puncture the lower triangle is the sector of the second chord. -/
theorem lowerMap_sector : (turn ∘ upperMap) '' ball 0 1 ∩
      diagonalTorus.endChart.symm '' ball 0 (1 / 2) =
    (fun q : ℝ × ℝ => diagonalTorus.endChart.symm ((q.1 : ℂ) * circlePoint q.2)) ''
      Ioo 0 (1 / 2) ×ˢ Ioo (-(7 * π / 4)) (-(5 * π / 4)) := by
  have hball : diagonalTorus.endChart.symm '' ball 0 (1 / 2) =
      turn '' (diagonalTorus.endChart.symm '' ball 0 (1 / 2)) := by
    rw [image_image]
    simp only [turn_endChart_symm]
    rw [← image_image diagonalTorus.endChart.symm Neg.neg, image_neg_eq_neg, neg_ball, neg_zero]
  rw [hball, image_comp, ← image_inter turn.injective, upperMap_sector, image_image]
  simp only [turn_endChart_symm, ← mul_neg, neg_circlePoint]
  ext a
  constructor
  · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    exact ⟨(r, t - π), ⟨hr, by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
  · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    exact ⟨(r, t + π), ⟨hr, by linarith [ht.1], by linarith [ht.2]⟩, by simp⟩

/-- The lower triangle misses the direction of the basepoint. -/
theorem multiplicity_turn_baseRay {a : diagonalTorus.Surface} (ha : a ∈ diagonalTorus.baseRay) :
    multiplicity (turn a) = 0 := by
  obtain ⟨t, ht, rfl⟩ := ha
  have hc : Real.cos (-π + π / 4) = -(√2 / 2) := by
    rw [add_comm, ← sub_eq_add_neg, Real.cos_sub_pi, Real.cos_pi_div_four]
  have hs : Real.sin (-π + π / 4) = -(√2 / 2) := by
    rw [add_comm, ← sub_eq_add_neg, Real.sin_sub_pi, Real.sin_pi_div_four]
  have h2 : √2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have h0 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hx : 0 < t * (√2 / 2) := mul_pos ht.1 (div_pos h0 two_pos)
  have hx1 : |t * -(√2 / 2)| < 1 := by
    rw [mul_neg, abs_neg, abs_of_pos hx]
    nlinarith [ht.1, ht.2]
  have hne : t * -(√2 / 2) ≠ 0 := by
    rw [mul_neg]
    exact neg_ne_zero.2 hx.ne'
  have e : -(t : ℂ) = (t : ℂ) * circlePoint (-π) := by
    rw [← zero_sub π, ← neg_circlePoint, circlePoint, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_neg_one]
  have hz : (t : ℂ) * circlePoint (-π + π / 4) = ⟨t * -(√2 / 2), t * -(√2 / 2)⟩ := by
    refine Complex.ext ?_ ?_
    · rw [Complex.re_ofReal_mul, circlePoint, Complex.exp_ofReal_mul_I_re, hc]
    · rw [Complex.im_ofReal_mul, circlePoint, Complex.exp_ofReal_mul_I_im, hs]
  change multiplicity (turn (diagonalTorus.endChart.symm (t : ℂ))) = 0
  rw [turn_endChart_symm, e, endChart_symm, rotation_symm_mul, hz]
  refine (multiplicity_near hx1 hx1 hne hne).trans (if_neg fun h => ?_)
  linarith [h.1]

/-- The domain of the lower triangle is a cell. -/
def lowerCell :
    Cell diagonalTorus start finish [{((2 : Fin 4), (3 : Fin 4))}] (multiplicity ∘ turn) where
  sides := 1
  sides_eq := Or.inl rfl
  param := turn ∘ upperMap
  continuousOn := turn.continuous.comp_continuousOn upperMap_spec.1
  injOn := turn.injective.comp_injOn upperMap_spec.2
  isOpen_image := by
    rw [image_comp]
    exact turn.isOpenMap _ upperCell.isOpen_image
  domain_eq a ha := by
    classical
    refine (upperCell.domain_eq (turn a) fun h =>
      ha (h.imp (turn_mem_iff a).1.1 (turn_mem_iff a).2.1.1)).trans ?_
    rw [indicator_apply, indicator_apply, image_comp, mem_turn_image]
    rfl
  corner i := i * π
  corner_lt := upperCell.corner_lt
  corner_last := upperCell.corner_last
  bot_eq := by
    refine (image_image turn _ _).symm.trans ((congrArg (turn '' ·) upperCell.bot_eq).trans ?_)
    rw [diff_generators.1, turn_fixed.2.1]
  top_eq := by
    refine (image_image turn _ _).symm.trans ((congrArg (turn '' ·) upperCell.top_eq).trans ?_)
    rw [diff_generators.2, turn_fixed.2.2]
  alpha_arc i hi t ht := (turn_mem_iff _).1.2 (upperCell.alpha_arc i hi t ht)
  beta_arc i hi t ht := (turn_mem_iff _).2.1.2 (upperCell.beta_arc i hi t ht)
  convex a ha := pointMeasureAt_turn (ha.imp (fun h => h.1) fun h => h.1)
  common a ha := by
    have h : (a : AngleTorus) ∈ start.1 \ finish.1 := diff_generators.1.symm ▸ ha.1
    exact absurd ha.2 h.2
  baseRay a ha := multiplicity_turn_baseRay ha
  east := Or.inr ⟨(2, 3), by decide, rfl, rfl, ⟨π / 2, by
    simp only [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
      (congrArg turn upperMap_corners.2.2).trans turn_fixed.1⟩, 1 / 2, by norm_num, lowerMap_sector⟩
  index_eq := embeddedIndex_lower

end BorderedFloer.DiagonalCells
