/-
Periodic domains of the diagrams of genus one of the lens spaces.
-/
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknotCurves
import Canon.Lemmas.FloerAnalysis.CLS.CrossingChart
import Canon.Lemmas.Manifold3.DiagramTransport

/-!
# Periodic domains of the diagrams of the lens spaces

The circles `y = 0` and `y = m x + π / 2`, `m ≠ 0`, cut the torus of two angles into `|m|` squares,
which the crossings put into a cyclic order.  At each crossing one square has two opposite quarters
and its two neighbours one each.  So the multiplicities of a periodic domain grow by a constant from
one square to the next, which is zero as the order is cyclic, and a periodic domain that vanishes at
the basepoint is zero.

## Main results

* `FloerAnalysis.LensDomains.eq_zero_of_isPeriodicDomain`: there is no other periodic domain.
-/

open scoped Real
open Set Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensDomains

open FramedUnknot

variable {m : ℤ} (hm : m ≠ 0)

/-- The coordinates of the plane in which the lines over the two circles are the lines of a square
grid. -/
private def grid : ℂ ≃ₜ ℂ where
  toFun w := ⟨(w.im - w.re) / m, w.im⟩
  invFun z := ⟨z.im - m * z.re, z.im⟩
  left_inv w := by
    have h : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    exact Complex.ext (by simp; field_simp; ring) rfl
  right_inv z := by
    have h : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    exact Complex.ext (by simp; field_simp) rfl
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun w : ℂ => ((w.im - w.re) / m, w.im)) (by fun_prop)
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (f := fun z : ℂ => (z.im - m * z.re, z.im)) (by fun_prop)

private theorem grid_apply (w : ℂ) : grid hm w = ⟨(w.im - w.re) / m, w.im⟩ := rfl

/-- The map of the plane onto the torus in these coordinates. -/
private def cell (w : ℂ) : AngleTorus := AngleTorus.proj (grid hm w + ⟨-(π / 2) / m, 0⟩)

private theorem cell_mem_curveA {w : ℂ} : cell hm w ∈ circleSet curveA ↔ Circle.exp w.im = 1 := by
  refine (mem_iUnion.trans Unique.exists_iff).trans (proj_mem_curveA.trans ?_)
  simp [grid_apply]

private theorem cell_mem_curveC {w : ℂ} :
    cell hm w ∈ circleSet (curveC m) ↔ Circle.exp w.re = 1 := by
  have h : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  refine (mem_iUnion.trans Unique.exists_iff).trans (proj_mem_curveC.trans ?_)
  have e : (grid hm w + ⟨-(π / 2) / m, 0⟩ : ℂ).im - m * (grid hm w + ⟨-(π / 2) / m, 0⟩ : ℂ).re -
      π / 2 = w.re := by
    simp only [grid_apply, Complex.add_re, Complex.add_im]
    field_simp
    ring
  rw [e]

/-- The number of a small angle. -/
private theorem exp_eq_one_iff {x : ℝ} (h : |x| < 1) : Circle.exp x = 1 ↔ x = 0 := by
  refine ⟨fun h1 => ?_, fun h0 => by rw [h0, Circle.exp_zero]⟩
  have h2 := Circle.arg_exp (x := x) (by linarith [(abs_lt.1 h).1, Real.pi_gt_three])
    (by linarith [(abs_lt.1 h).2, Real.pi_gt_three])
  rw [h1] at h2
  simpa using h2.symm

/-- The chart of the torus at a vertex of the grid. -/
private def vertexChart (w : ℂ) : OpenPartialHomeomorph AngleTorus ℂ :=
  (((grid hm).toOpenPartialHomeomorph.trans (AngleTorus.chart (cell hm w)).symm).restrOpen
    (ball 0 1) isOpen_ball).symm

private theorem vertexChart_symm_apply (w z : ℂ) :
    (vertexChart hm w).symm z = cell hm (w + z) := by
  show AngleTorus.mk (Circle.exp _ * Circle.exp _) (Circle.exp _ * Circle.exp _) =
    AngleTorus.mk (Circle.exp _) (Circle.exp _)
  rw [← Circle.exp_add, ← Circle.exp_add]
  congr 2
  · simp [grid_apply]
    ring
  · simp [grid_apply]

private theorem vertexChart_target (w : ℂ) : (vertexChart hm w).target = ball 0 1 := by
  refine inter_eq_right.2 fun z hz => ⟨trivial, ?_⟩
  have h := mem_ball_zero_iff.1 hz
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt h)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm z).trans_lt h)
  have h3 := Real.pi_gt_three
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  have h4 : |(z.im - z.re) / m| < π := by
    rw [abs_div]
    refine (div_le_self (abs_nonneg _) hm1).trans_lt (abs_lt.2 ⟨?_, ?_⟩) <;> linarith
  have h5 : z.im ∈ Ioo (-π) π := ⟨by linarith, by linarith⟩
  exact ⟨abs_lt.1 h4, h5⟩

private theorem cell_mem_cornerSet (w : ℂ) {z : ℂ} {j : ZMod 4} (hz : z ∈ sector j) :
    cell hm (w + z) ∈ cornerSet (CornerChart.onUniv (vertexChart hm w)) j :=
  ⟨z, hz, (CornerChart.onUniv_symm_apply (vertexChart hm w) z).trans
    (vertexChart_symm_apply hm w z)⟩

private theorem isCrossingChart_vertexChart {w : ℂ} (h1 : Circle.exp w.re = 1)
    (h2 : Circle.exp w.im = 1) : IsCrossingChart univ (circleSet curveA) (circleSet (curveC m))
      (cell hm w) (CornerChart.onUniv (vertexChart hm w)) := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · simp [CornerChart.onUniv, vertexChart_target]
  · rw [CornerChart.onUniv_symm_apply, vertexChart_symm_apply, add_zero]
  · have h := mem_ball_zero_iff.1 hz
    rw [CornerChart.onUniv_symm_apply, vertexChart_symm_apply, cell_mem_curveA, cell_mem_curveC,
      Complex.add_re, Complex.add_im, Circle.exp_add, Circle.exp_add, h1, h2, one_mul, one_mul,
      exp_eq_one_iff ((Complex.abs_im_le_norm z).trans_lt h),
      exp_eq_one_iff ((Complex.abs_re_le_norm z).trans_lt h)]
    exact ⟨Iff.rfl, Iff.rfl⟩

/-- Points of the plane over one point of the torus. -/
private theorem cell_add (x y : ℝ) (a b : ℤ) :
    cell hm ⟨x + 2 * π * (b - m * a), y + 2 * π * b⟩ = cell hm ⟨x, y⟩ := by
  have h0 : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  have h : ∀ (θ : ℝ) (k : ℤ), Circle.exp (θ + k * (2 * π)) = Circle.exp θ := fun θ k => by
    rw [Circle.exp_add, Circle.exp_eq_one.2 ⟨k, rfl⟩, mul_one]
  show AngleTorus.mk (Circle.exp ((y + 2 * π * b - (x + 2 * π * (b - m * a))) / m + -(π / 2) / m))
      (Circle.exp (y + 2 * π * b + 0)) =
    AngleTorus.mk (Circle.exp ((y - x) / m + -(π / 2) / m)) (Circle.exp (y + 0))
  rw [← h ((y - x) / m + -(π / 2) / m) a, ← h (y + 0) b]
  congr 2
  · field_simp
    ring
  · ring

private theorem exp_ne_one {x : ℝ} {k : ℤ} (h : x ∈ Ioo (2 * π * k) (2 * π * (k + 1))) :
    Circle.exp x ≠ 1 := fun h1 => by
  obtain ⟨n, rfl⟩ := Circle.exp_eq_one.1 h1
  have h2 : (k : ℝ) < n := by nlinarith [h.1, Real.pi_pos]
  have h3 : (n : ℝ) < k + 1 := by nlinarith [h.2, Real.pi_pos]
  have h4 : k < n := by exact_mod_cast h2
  have h5 : n < k + 1 := by exact_mod_cast h3
  omega

variable {φ : AngleTorus → ℤ}
  (h : IsPeriodicDomain univ (circleSet curveA) (circleSet (curveC m)) {point} φ)

include h in
/-- A periodic domain is constant on a square of the grid. -/
private theorem eq_of_mem_square {k n : ℤ} {x y x' y' : ℝ}
    (hx : x ∈ Ioo (2 * π * n) (2 * π * (n + 1))) (hy : y ∈ Ioo (2 * π * k) (2 * π * (k + 1)))
    (hx' : x' ∈ Ioo (2 * π * n) (2 * π * (n + 1))) (hy' : y' ∈ Ioo (2 * π * k) (2 * π * (k + 1))) :
    φ (cell hm ⟨x, y⟩) = φ (cell hm ⟨x', y'⟩) := by
  let c : ℝ × ℝ → AngleTorus := fun p => cell hm ⟨p.1, p.2⟩
  let Q := Ioo (2 * π * n) (2 * π * (n + 1)) ×ˢ Ioo (2 * π * k) (2 * π * (k + 1))
  have hQ : c '' Q ⊆ univ \ (circleSet curveA ∪ circleSet (curveC m)) := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨trivial, ?_⟩
    rintro (h1 | h1)
    · exact exp_ne_one hw.2 ((cell_mem_curveA hm).1 h1)
    · exact exp_ne_one hw.1 ((cell_mem_curveC hm).1 h1)
  have hc : IsPreconnected (c '' Q) := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
    (AngleTorus.continuous_proj.comp (((grid hm).continuous.comp
      Complex.equivRealProdCLM.symm.continuous).add continuous_const)).continuousOn
  have h1 : cell hm ⟨x', y'⟩ ∈ c '' Q := ⟨(x', y'), ⟨hx', hy'⟩, rfl⟩
  exact h.1 _ (hQ h1) _ (hc.subset_connectedComponentIn h1 hQ ⟨(x, y), ⟨hx, hy⟩, rfl⟩)

include h in
/-- The condition at a crossing. -/
private theorem two_mul_eq (r : ℤ) : 2 * φ (cell hm ⟨2 * π * r + π, π⟩) =
    φ (cell hm ⟨2 * π * (r + 1 : ℤ) + π, π⟩) + φ (cell hm ⟨2 * π * (r - 1 : ℤ) + π, π⟩) := by
  have hw : Circle.exp (2 * π * r) = 1 := Circle.exp_eq_one.2 ⟨r, by ring⟩
  have hc := isCrossingChart_vertexChart hm (w := ⟨2 * π * r, 0⟩) hw Circle.exp_zero
  have hn : ∀ a b : ℝ, |a| = 1 / 4 → |b| = 1 / 4 → ‖(⟨a, b⟩ : ℂ)‖ < 1 := fun a b ha hb => by
    have h1 : ‖(⟨a, b⟩ : ℂ)‖ ≤ |a| + |b| := Complex.norm_le_abs_re_add_abs_im _
    linarith
  let z : ZMod 4 → ℂ := ![⟨1 / 4, 1 / 4⟩, ⟨-1 / 4, 1 / 4⟩, ⟨-1 / 4, -1 / 4⟩, ⟨1 / 4, -1 / 4⟩]
  have hz : ∀ j, z j ∈ sector j := fun j => by
    fin_cases j <;> refine ⟨hn _ _ (by norm_num) (by norm_num), ?_, ?_⟩ <;>
      norm_num [z, pow_succ, ZMod.val]
  have hq : ∀ j, cell hm (⟨2 * π * r, 0⟩ + z j) ∈
      cornerSet (CornerChart.onUniv (vertexChart hm ⟨2 * π * r, 0⟩)) j :=
    fun j => cell_mem_cornerSet hm _ (hz j)
  have h4 : ∀ f : ZMod 4 → ℤ, ∑ i, f i = f 0 + f 1 + f 2 + f 3 := fun f => Fin.sum_univ_four f
  have key := h.2.2 _ ⟨(cell_mem_curveA hm).2 Circle.exp_zero, (cell_mem_curveC hm).2 hw⟩ _ hc _ hq
  rw [h4, show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
    show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] at key
  have hπ := Real.pi_gt_three
  have hs : ∀ k : ℤ, cell hm ⟨2 * π * (k - 1 : ℤ) + π, -π⟩ = cell hm ⟨2 * π * k + π, π⟩ :=
    fun k => by
      rw [← cell_add hm _ π 0 (-1)]
      exact congrArg (cell hm) (Complex.ext (by push_cast; ring) (by push_cast; ring))
  have e0 : φ (cell hm (⟨2 * π * r, 0⟩ + z 0)) = φ (cell hm ⟨2 * π * r + π, π⟩) :=
    eq_of_mem_square hm h (n := r) (k := 0) (x := 2 * π * r + 1 / 4) (y := 0 + 1 / 4)
      ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num; linarith⟩
      ⟨by linarith, by linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
  have e1 : φ (cell hm (⟨2 * π * r, 0⟩ + z 1)) = φ (cell hm ⟨2 * π * (r - 1 : ℤ) + π, π⟩) :=
    eq_of_mem_square hm h (n := r - 1) (k := 0) (x := 2 * π * r + -1 / 4) (y := 0 + 1 / 4)
      ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by norm_num, by norm_num; linarith⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩
      ⟨by norm_num; linarith, by norm_num; linarith⟩
  have e2 : φ (cell hm (⟨2 * π * r, 0⟩ + z 2)) = φ (cell hm ⟨2 * π * (r - 1 : ℤ) + π, -π⟩) :=
    eq_of_mem_square hm h (n := r - 1) (k := -1) (x := 2 * π * r + -1 / 4) (y := 0 + -1 / 4)
      ⟨by push_cast; linarith, by push_cast; linarith⟩ ⟨by norm_num; linarith, by norm_num⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩
      ⟨by norm_num; linarith, by norm_num; linarith⟩
  have e3 : φ (cell hm (⟨2 * π * r, 0⟩ + z 3)) =
      φ (cell hm ⟨2 * π * (r + 1 - 1 : ℤ) + π, -π⟩) :=
    eq_of_mem_square hm h (n := r) (k := -1) (x := 2 * π * r + 1 / 4) (y := 0 + -1 / 4)
      ⟨by linarith, by linarith⟩ ⟨by norm_num; linarith, by norm_num⟩
      ⟨by push_cast; linarith, by push_cast; linarith⟩
      ⟨by norm_num; linarith, by norm_num; linarith⟩
  rw [e0, e1, e2, e3, hs, hs] at key
  linarith

include h in
/-- A periodic domain is constant along a row of squares. -/
private theorem row_eq (r : ℤ) :
    φ (cell hm ⟨2 * π * r + π, π⟩) = φ (cell hm ⟨2 * π * (0 : ℤ) + π, π⟩) := by
  set f : ℤ → ℤ := fun r => φ (cell hm ⟨2 * π * r + π, π⟩) with hf
  have h2 : ∀ r, 2 * f r = f (r + 1) + f (r - 1) := two_mul_eq hm h
  have hper : f m = f 0 := by
    simp only [hf]
    rw [← cell_add hm (2 * π * (0 : ℤ) + π) π (-1) 0]
    exact congrArg (fun w => φ (cell hm w)) (Complex.ext (by push_cast; ring) (by push_cast; ring))
  have hlin : ∀ r, f r = f 0 + r * (f 1 - f 0) ∧ f (r + 1) = f 0 + (r + 1) * (f 1 - f 0) := by
    intro r
    induction r with
    | zero => exact ⟨by simp, by simp⟩
    | succ k ih =>
      have := h2 (k + 1)
      rw [add_sub_cancel_right] at this
      exact ⟨ih.2, by linarith [ih.1, ih.2]⟩
    | pred k ih =>
      have := h2 (-k)
      exact ⟨by linarith [ih.1, ih.2], by rw [sub_add_cancel]; linarith [ih.1]⟩
  have h0 : m * (f 1 - f 0) = 0 := by linarith [(hlin m).1]
  have h1 : f 1 - f 0 = 0 := (mul_eq_zero.1 h0).resolve_left hm
  show f r = f 0
  rw [(hlin r).1, h1, mul_zero, add_zero]

include h in
/-- The value of a periodic domain off the circles. -/
private theorem apply_eq {y : AngleTorus} (hy : y ∉ circleSet curveA ∪ circleSet (curveC m)) :
    φ y = φ (cell hm ⟨2 * π * (0 : ℤ) + π, π⟩) := by
  obtain ⟨a, ha⟩ := Circle.exp_surjective y.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective y.2
  obtain ⟨w, hw⟩ := (grid hm).surjective (⟨a, b⟩ - ⟨-(π / 2) / m, 0⟩)
  obtain rfl : cell hm w = y := by
    rw [cell, hw, sub_add_cancel]
    exact Prod.ext ha hb
  have hsq : ∀ x : ℝ, Circle.exp x ≠ 1 → ∃ n : ℤ, x ∈ Ioo (2 * π * n) (2 * π * (n + 1)) := by
    intro x hx
    have h2 := Real.two_pi_pos
    refine ⟨⌊x / (2 * π)⌋, ?_, ?_⟩
    · refine lt_of_le_of_ne ?_ fun h1 => hx (Circle.exp_eq_one.2 ⟨_, h1.symm.trans (mul_comm _ _)⟩)
      rw [mul_comm]
      exact (le_div_iff₀ h2).1 (Int.floor_le _)
    · rw [mul_comm]
      exact (div_lt_iff₀ h2).1 (Int.lt_floor_add_one _)
  obtain ⟨n, hn⟩ := hsq w.re fun h1 => hy (Or.inr ((cell_mem_curveC hm).2 h1))
  obtain ⟨k, hk⟩ := hsq w.im fun h1 => hy (Or.inl ((cell_mem_curveA hm).2 h1))
  have hπ := Real.pi_pos
  refine (eq_of_mem_square hm h hn hk (x' := 2 * π * n + π) (y' := 2 * π * k + π)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩).trans ?_
  rw [← row_eq hm h (n - k), ← cell_add hm (2 * π * (n - k : ℤ) + π) π 0 k]
  exact congrArg (fun w => φ (cell hm w)) (Complex.ext (by push_cast; ring) (by push_cast; ring))

include hm h in
/-- **A periodic domain of the diagram that vanishes at the basepoint is zero.** -/
theorem eq_zero_of_isPeriodicDomain {y : AngleTorus}
    (hy : y ∉ circleSet curveA ∪ circleSet (curveC m)) : φ y = 0 := by
  have hp : point ∉ circleSet curveA ∪ circleSet (curveC m) := by
    simp only [circleSet, mem_union, mem_iUnion, Unique.exists_iff, not_or]
    exact ⟨fun h1 => exp_pi_ne_one (proj_mem_curveA.1 h1), point_notMem_curveC m⟩
  rw [apply_eq hm h hy, ← apply_eq hm h hp, h.2.1 _ rfl]

end FloerAnalysis.LensDomains

end
