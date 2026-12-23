/-
An ideal triangle and a family of ideal quadrilaterals, with their reflection groups.
-/
import Canon.Lemmas.ComplementaryLemmas.Pinching.HalfPlane
import Canon.Lemmas.ComplementaryLemmas.Pinching.Marking

/-!
# The polygons

The ideal triangle has the vertices `-1`, `1`, `∞`, and the ideal quadrilateral the vertices `-1`,
`1`, `1 + 2 / k`, `∞`. For small `k` there is a short arc between the side from `∞` to `-1` and the
side from `1` to `1 + 2 / k`.

## Main definitions and results

* `Pinching.triangle`, `Pinching.quadrilateral`: the polygons with the reflections in their
  sides.
* `Pinching.chamberHomeoQuad`: the heights over the sides as coordinates of the quadrilateral.
* `Pinching.dist_formula`: the distance in terms of the heights.
-/

open Set MeasureTheory UpperHalfPlane Matrix
open scoped MatrixGroups

noncomputable section

namespace ComplementaryLemmas.Pinching

/-- The side from `∞` to `-1`. -/
def leftSide : Geodesic := ⟨0, 1, 2, by norm_num⟩

/-- The side from `-1` to `1`. -/
def bottomSide : Geodesic := ⟨1, 0, -1, by norm_num⟩

/-- The side from `1` to `1 + 2 / k`, and to `∞` for `k = 0`. -/
def rightSide (k : ℝ) : Geodesic := ⟨k, -(1 + k), k + 2, by ring⟩

/-- The side from `1 + 2 / k` to `∞`. -/
def topSide (k : ℝ) : Geodesic := ⟨0, -1, 2 + 4 / k, by norm_num⟩

/-- The height over the left side. -/
theorem height_leftSide (z : ℍ) : leftSide.height z = (z.re + 1) / z.im := by
  have := z.im_pos.ne'
  simp only [Geodesic.height, leftSide]
  field_simp
  ring

/-- The height over the bottom side. -/
theorem height_bottomSide (z : ℍ) :
    bottomSide.height z = (z.re ^ 2 + z.im ^ 2 - 1) / (2 * z.im) := by
  simp only [Geodesic.height, bottomSide]
  ring

/-- The height over the right side. -/
theorem height_rightSide (k : ℝ) (z : ℍ) : (rightSide k).height z =
    (k * (z.re ^ 2 + z.im ^ 2) - 2 * (1 + k) * z.re + k + 2) / (2 * z.im) := by
  simp only [Geodesic.height, rightSide]
  ring

/-- The height over the top side. -/
theorem height_topSide (k : ℝ) (z : ℍ) : (topSide k).height z = (1 + 2 / k - z.re) / z.im := by
  have := z.im_pos.ne'
  simp only [Geodesic.height, topSide]
  field_simp
  ring

/-- The sides of the triangle. -/
def triangleSide : Fin 3 → Geodesic := ![leftSide, bottomSide, rightSide 0]

/-- The sides of the quadrilateral. -/
def quadrilateralSide (k : ℝ) : Fin 4 → Geodesic :=
  ![leftSide, bottomSide, rightSide k, topSide k]

/-- A point in the interior of all the polygons. -/
def basePoint : ℍ := ⟨2 * Complex.I, by simp⟩

/-- **The ideal triangle**, with the reflections in its sides. -/
def triangle : DisjointMirrors PGL(2, ℝ) ℍ (Fin 3) :=
  Geodesic.mirrors triangleSide (by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      norm_num [triangleSide, Geodesic.slope, leftSide, bottomSide, rightSide]) basePoint (by
    intro i
    fin_cases i <;> norm_num [triangleSide, Geodesic.height, leftSide, bottomSide, rightSide,
      basePoint, UpperHalfPlane.re, UpperHalfPlane.im])

/-- The slopes of the quadrilateral. -/
theorem one_le_slope_quadrilateralSide {k : ℝ} (hk : 0 < k) (i j : Fin 4) (hij : i ≠ j) :
    1 ≤ (quadrilateralSide k i).slope (quadrilateralSide k j) := by
  have h1 : k * (2 + 4 / k) = 2 * k + 4 := by field_simp
  have h2 : 0 < 4 / k := by positivity
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
    (simp [quadrilateralSide, Geodesic.slope, leftSide, bottomSide, rightSide, topSide]; done) |
    (simp [quadrilateralSide, Geodesic.slope, leftSide, bottomSide, rightSide, topSide]; linarith)

/-- **The ideal quadrilateral**, with the reflections in its sides. -/
def quadrilateral (k : ℝ) (hk : 0 < k) : DisjointMirrors PGL(2, ℝ) ℍ (Fin 4) :=
  Geodesic.mirrors (quadrilateralSide k) (one_le_slope_quadrilateralSide hk) basePoint (by
    have h1 : basePoint.re = 0 := by simp [basePoint, UpperHalfPlane.re]
    have h2 : basePoint.im = 2 := by simp [basePoint, UpperHalfPlane.im]
    intro i
    fin_cases i
    · show 0 < leftSide.height basePoint
      rw [height_leftSide, h1, h2]
      norm_num
    · show 0 < bottomSide.height basePoint
      rw [height_bottomSide, h1, h2]
      norm_num
    · show 0 < (rightSide k).height basePoint
      rw [height_rightSide, h1, h2]
      exact div_pos (by linarith) (by norm_num)
    · show 0 < (topSide k).height basePoint
      rw [height_topSide, h1, h2, sub_zero]
      positivity)

/-- The points of the triangle. -/
theorem mem_chamber_triangle {z : ℍ} : z ∈ triangle.chamber ↔
    0 ≤ leftSide.height z ∧ 0 ≤ bottomSide.height z ∧ 0 ≤ (rightSide 0).height z := by
  refine ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => ?_⟩
  fin_cases i
  exacts [h0, h1, h2]

/-- The points of the quadrilateral. -/
theorem mem_chamber_quadrilateral {k : ℝ} {hk : 0 < k} {z : ℍ} : z ∈ (quadrilateral k hk).chamber ↔
    0 ≤ leftSide.height z ∧ 0 ≤ bottomSide.height z ∧ 0 ≤ (rightSide k).height z ∧
      0 ≤ (topSide k).height z := by
  refine ⟨fun h => ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ i => ?_⟩
  fin_cases i
  exacts [h0, h1, h2, h3]

/-- The linear relation between the heights over the sides of the quadrilateral. -/
theorem height_add_height {k : ℝ} (hk : 0 < k) (z : ℍ) :
    leftSide.height z + (rightSide k).height z =
      k * (bottomSide.height z + (topSide k).height z) := by
  have := z.im_pos.ne'
  rw [height_leftSide, height_bottomSide, height_rightSide, height_topSide]
  field_simp
  ring

/-- The quadratic relation between the heights over the sides of the quadrilateral. -/
theorem height_mul_height {k : ℝ} (hk : 0 < k) (z : ℍ) :
    leftSide.height z * (rightSide k).height z +
      k * (bottomSide.height z * (topSide k).height z) = 1 + k := by
  have := z.im_pos.ne'
  rw [height_leftSide, height_bottomSide, height_rightSide, height_topSide]
  field_simp
  ring

/-- **The distance in terms of the heights**, on the side of the bottom. -/
theorem dist_formula (k : ℝ) (z w : ℍ) :
    (1 + k) * (4 * Real.sinh (dist z w / 2) ^ 2) =
      k * (bottomSide.height z - bottomSide.height w) ^ 2 -
        pairSum (leftSide.height z - leftSide.height w) (bottomSide.height z - bottomSide.height w)
          ((rightSide k).height z - (rightSide k).height w) := by
  have h1 := z.im_pos
  have h2 := w.im_pos
  have e : 4 * Real.sinh (dist z w / 2) ^ 2 =
      ((z.re - w.re) ^ 2 + (z.im - w.im) ^ 2) / (z.im * w.im) := by
    have h3 := Geodesic.cosh_dist_eq z w
    have h4 := Real.cosh_two_mul (dist z w / 2)
    rw [Real.cosh_sq, mul_div_cancel₀ _ two_ne_zero, h3] at h4
    have h5 : 4 * Real.sinh (dist z w / 2) ^ 2 =
      2 * ((z.re ^ 2 + z.im ^ 2 - 2 * z.re * w.re + (w.re ^ 2 + w.im ^ 2)) /
        (2 * z.im * w.im) - 1) := by linarith
    rw [h5]
    field_simp
    ring
  rw [e, height_leftSide, height_leftSide, height_bottomSide, height_bottomSide, height_rightSide,
    height_rightSide, pairSum]
  field_simp
  ring

/-- The distance in terms of the heights, on the side of the top. -/
theorem dist_formula_top {k : ℝ} (hk : 0 < k) (z w : ℍ) :
    (1 + k) * (4 * Real.sinh (dist z w / 2) ^ 2) =
      k * ((topSide k).height z - (topSide k).height w) ^ 2 -
        pairSum (leftSide.height z - leftSide.height w)
          ((topSide k).height z - (topSide k).height w)
          ((rightSide k).height z - (rightSide k).height w) := by
  have h1 := height_add_height hk z
  have h2 := height_add_height hk w
  rw [dist_formula k, pairSum, pairSum]
  linear_combination (((topSide k).height z - (topSide k).height w) -
    (bottomSide.height z - bottomSide.height w)) * (h1 - h2)

/-- The point of the half-plane with given coordinates. -/
def planePoint (x y : ℝ) (h : 0 < y) : ℍ := ⟨⟨x, y⟩, h⟩

@[simp] theorem planePoint_re (x y : ℝ) (h : 0 < y) : (planePoint x y h).re = x := rfl

@[simp] theorem planePoint_im (x y : ℝ) (h : 0 < y) : (planePoint x y h).im = y := rfl

/-- Two points of the half-plane are equal if their coordinates are. -/
theorem ext_re_im {z w : ℍ} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w :=
  UpperHalfPlane.ext (Complex.ext h1 h2)

/-- The point depends continuously on its coordinates. -/
theorem continuous_planePoint {α : Type*} [TopologicalSpace α] {x y : α → ℝ} (hx : Continuous x)
    (hy : Continuous y) (h : ∀ a, 0 < y a) : Continuous fun a => planePoint (x a) (y a) (h a) :=
  Continuous.upperHalfPlaneMk (Complex.equivRealProdCLM.symm.continuous.comp (hx.prodMk hy)) h

/-- The height over the top side, by the coordinates of the quadrilateral. -/
def topHeight (k : ℝ) (p : ℝ × ℝ × ℝ) : ℝ := (p.1 + p.2.1) / (2 * k) + p.2.2

/-- The heights over the left side and the top are not both zero. -/
theorem Quad.add_topHeight_pos {k : ℝ} (hk : 0 < k) (p : Quad k) :
    0 ≤ topHeight k p.1 ∧ 0 < p.1.1 + topHeight k p.1 := by
  obtain ⟨p, ha, hc, hw, he⟩ := p
  obtain ⟨hw1, hw2⟩ := abs_le.1 (show |p.2.2| ≤ (p.1 + p.2.1) / (2 * k) by
    rw [le_div_iff₀ (by positivity)]
    linarith)
  have h0 : 0 ≤ topHeight k p := by
    rw [topHeight]
    linarith
  refine ⟨h0, lt_of_le_of_ne (add_nonneg ha h0) fun h => ?_⟩
  dsimp only at h
  have h1 : p.1 = 0 := by linarith
  have h2 : p.2.2 = -(p.2.1 / (2 * k)) := by
    have : topHeight k p = 0 := by linarith
    rw [topHeight, h1, zero_add] at this
    linarith
  rw [h1, h2] at he
  field_simp at he
  nlinarith [mul_pos hk (by linarith : 0 < 1 + k)]

/-- The point of the half-plane with given coordinates in the quadrilateral. -/
def quadPoint (k : ℝ) (hk : 0 < k) (p : Quad k) : ℍ :=
  planePoint (p.1.1 * ((2 + 2 / k) / (p.1.1 + topHeight k p.1)) - 1)
    ((2 + 2 / k) / (p.1.1 + topHeight k p.1)) (div_pos (by positivity) (p.add_topHeight_pos hk).2)

/-- The heights of a point with given coordinates. -/
theorem height_quadPoint {k : ℝ} (hk : 0 < k) (p : Quad k) :
    leftSide.height (quadPoint k hk p) = p.1.1 ∧
      bottomSide.height (quadPoint k hk p) = (p.1.1 + p.1.2.1) / (2 * k) - p.1.2.2 ∧
      (rightSide k).height (quadPoint k hk p) = p.1.2.1 ∧
      (topSide k).height (quadPoint k hk p) = topHeight k p.1 := by
  have e1 := height_add_height hk (quadPoint k hk p)
  have e2 := height_mul_height hk (quadPoint k hk p)
  obtain ⟨h0, h1⟩ := p.add_topHeight_pos hk
  have h2 : 0 < 2 + 2 / k := by positivity
  have a1 : leftSide.height (quadPoint k hk p) = p.1.1 := by
    rw [height_leftSide]
    simp only [quadPoint, planePoint_re, planePoint_im]
    field_simp
    ring
  have a4 : (topSide k).height (quadPoint k hk p) = topHeight k p.1 := by
    rw [height_topSide]
    simp only [quadPoint, planePoint_re, planePoint_im]
    field_simp
    ring
  obtain ⟨p, ha, hc, hw, he⟩ := p
  dsimp only at *
  rw [a1, a4] at e1 e2
  have e3 : (p.1 + p.2.1) = k * ((p.1 + p.2.1) / (2 * k) - p.2.2 + topHeight k p) := by
    rw [topHeight]
    field_simp
    ring
  have e4 : p.1 * p.2.1 + k * (((p.1 + p.2.1) / (2 * k) - p.2.2) * topHeight k p) = 1 + k := by
    rw [topHeight]
    field_simp
    linear_combination he
  have e5 : bottomSide.height (quadPoint k hk ⟨p, ha, hc, hw, he⟩) =
      (p.1 + p.2.1) / (2 * k) - p.2.2 := by
    refine sub_eq_zero.1 ((mul_eq_zero.1 (show (k * (p.1 + topHeight k p)) *
      (bottomSide.height (quadPoint k hk ⟨p, ha, hc, hw, he⟩) -
        ((p.1 + p.2.1) / (2 * k) - p.2.2)) = 0 from ?_)).resolve_left (by positivity))
    linear_combination e2 - e4 - p.1 * (e1 - e3)
  refine ⟨a1, e5, ?_, a4⟩
  rw [e5] at e1
  linarith

/-- **The coordinates of the quadrilateral** are the heights over its sides. -/
def chamberHomeoQuad (k : ℝ) (hk : 0 < k) : (quadrilateral k hk).chamber ≃ₜ Quad k where
  toFun z := ⟨(leftSide.height z, (rightSide k).height z,
    ((topSide k).height z - bottomSide.height z) / 2), by
    obtain ⟨z, hz⟩ := z
    obtain ⟨h0, h1, h2, h3⟩ := mem_chamber_quadrilateral.1 hz
    have e1 := height_add_height hk z
    have e2 := height_mul_height hk z
    refine ⟨h0, h2, ?_, ?_⟩
    · show 2 * k * |((topSide k).height z - bottomSide.height z) / 2| ≤ _
      rw [abs_div, abs_two, e1]
      have : |(topSide k).height z - bottomSide.height z| ≤
          bottomSide.height z + (topSide k).height z := abs_le.2 ⟨by linarith, by linarith⟩
      have := mul_le_mul_of_nonneg_left this hk.le
      linarith
    · show 4 * k * (leftSide.height z * (rightSide k).height z) +
        (leftSide.height z + (rightSide k).height z) ^ 2 = 4 * k * (1 + k) +
          4 * k ^ 2 * (((topSide k).height z - bottomSide.height z) / 2) ^ 2
      rw [e1]
      linear_combination 4 * k * e2⟩
  invFun p := ⟨quadPoint k hk p, by
    obtain ⟨h1, h2, h3, h4⟩ := height_quadPoint hk p
    rw [mem_chamber_quadrilateral, h1, h2, h3, h4]
    refine ⟨p.2.1, ?_, p.2.2.1, (p.add_topHeight_pos hk).1⟩
    rw [sub_nonneg, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left (le_abs_self p.1.2.2) (mul_pos two_pos hk).le
    linarith [p.2.2.2.1]⟩
  left_inv z := by
    obtain ⟨z, hz⟩ := z
    have e1 := height_add_height hk z
    have hy := z.im_pos.ne'
    have e2 : topHeight k (leftSide.height z, (rightSide k).height z,
        ((topSide k).height z - bottomSide.height z) / 2) = (topSide k).height z := by
      simp only [topHeight, e1]
      field_simp
      ring
    have e3 : leftSide.height z + (topSide k).height z = (2 + 2 / k) / z.im := by
      rw [height_leftSide, height_topSide]
      field_simp
      ring
    have e4 : (2 + 2 / k) / ((2 + 2 / k) / z.im) = z.im := by
      have : 2 + 2 / k ≠ 0 := by positivity
      field_simp
    refine Subtype.ext (ext_re_im ?_ ?_)
    · simp only [quadPoint, planePoint_re, e2, e3, e4]
      rw [height_leftSide, div_mul_cancel₀ _ hy, add_sub_cancel_right]
    · simp only [quadPoint, planePoint_im, e2, e3, e4]
  right_inv p := by
    obtain ⟨h1, h2, h3, h4⟩ := height_quadPoint hk p
    refine Subtype.ext (Prod.ext h1 (Prod.ext h3 ?_))
    show ((topSide k).height (quadPoint k hk p) - bottomSide.height (quadPoint k hk p)) / 2 = _
    rw [h2, h4, topHeight]
    ring
  continuous_toFun := by
    have h0 := leftSide.continuous_height
    have h1 := bottomSide.continuous_height
    have h2 := (rightSide k).continuous_height
    have h3 := (topSide k).continuous_height
    exact Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := by
    have h1 : ∀ p : Quad k, p.1.1 + topHeight k p.1 ≠ 0 := fun p => (p.add_topHeight_pos hk).2.ne'
    have h2 : Continuous fun p : Quad k => topHeight k p.1 := by
      unfold topHeight
      fun_prop
    have h3 : Continuous fun p : Quad k => (2 + 2 / k) / (p.1.1 + topHeight k p.1) := by
      fun_prop (disch := exact h1)
    exact Continuous.subtype_mk (continuous_planePoint (by fun_prop) h3 _) _

end ComplementaryLemmas.Pinching
