/-
An ellipse beside the hole of an annulus and a circle above the hole.
-/
import Canon.Lemmas.AnnularIsotopy.Examples.Circles

/-!
# An ellipse beside the hole and a circle above it

The curve `pair` in the annulus `A_{0,0}` has two components. A long ellipse passes the hole on its
left, and a small circle lies above the hole, on the right of the ellipse and between its highest
point and the hole.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set AnnularTL PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

/-- The equation of the ellipse on the left of the hole. -/
noncomputable abbrev leftEllipse : ℂ → ℝ :=
  ellipse ⟨-1 / 4, 1 / 2⟩ (1 / 8) (7 / 8)

/-- The equation of the circle above the hole. -/
noncomputable abbrev upperCircle : ℂ → ℝ :=
  ellipse ⟨1 / 2, 9 / 8⟩ (1 / 16) (1 / 16)

/-- The ellipse on the left of the hole lies in the rectangle `[-3/8, -1/8] × [-3/8, 11/8]`. -/
theorem box_leftEllipse {z : ℂ} (h : leftEllipse z = 0) :
    z.re ∈ Icc (-3 / 8 : ℝ) (-1 / 8) ∧ z.im ∈ Icc (-3 / 8 : ℝ) (11 / 8) := by
  have h1 := abs_le_of_ellipse_eq_zero (by norm_num) (by norm_num) h
  rw [abs_le, abs_le] at h1
  simp only at h1
  exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, by linarith [h1.2.1], by linarith [h1.2.2]⟩

/-- The circle above the hole lies in the square `[7/16, 9/16] × [17/16, 19/16]`. -/
theorem box_upperCircle {z : ℂ} (h : upperCircle z = 0) :
    z.re ∈ Icc (7 / 16 : ℝ) (9 / 16) ∧ z.im ∈ Icc (17 / 16 : ℝ) (19 / 16) := by
  have h1 := abs_le_of_ellipse_eq_zero (by norm_num) (by norm_num) h
  rw [abs_le, abs_le] at h1
  simp only at h1
  exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, by linarith [h1.2.1], by linarith [h1.2.2]⟩

/-- The two curves lie inside the annulus. -/
theorem mem_interior_of_pair {z : ℂ} (h : leftEllipse z * upperCircle z = 0) :
    z ∈ annulus 0 0 \ frontier (annulus 0 0) := by
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := box_leftEllipse h
    exact mem_interior_annulus_zero ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      fun h => by linarith [h.1.1]
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := box_upperCircle h
    exact mem_interior_annulus_zero ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      fun h => by linarith [h.2.2]

/-- On one of the two curves the equation of the other is not zero. -/
theorem fderiv_pair {z : ℂ} (h : leftEllipse z * upperCircle z = 0) :
    ∃ k : ℝ, k ≠ 0 ∧ ((leftEllipse z = 0 ∧ fderiv ℝ (fun z => leftEllipse z * upperCircle z) z =
        k • fderiv ℝ leftEllipse z) ∨
      upperCircle z = 0 ∧ fderiv ℝ (fun z => leftEllipse z * upperCircle z) z =
        k • fderiv ℝ upperCircle z) := by
  have hd : fderiv ℝ (fun z => leftEllipse z * upperCircle z) z =
      leftEllipse z • fderiv ℝ upperCircle z + upperCircle z • fderiv ℝ leftEllipse z :=
    fderiv_fun_mul (contDiff_ellipse.differentiable (by simp) z)
      (contDiff_ellipse.differentiable (by simp) z)
  rcases mul_eq_zero.1 h with h1 | h1
  · refine ⟨upperCircle z, fun h2 => ?_, Or.inl ⟨h1, by rw [hd, h1, zero_smul, zero_add]⟩⟩
    linarith [(box_leftEllipse h1).1.2, (box_upperCircle h2).1.1]
  · refine ⟨leftEllipse z, fun h2 => ?_, Or.inr ⟨h1, by rw [hd, h1, zero_smul, add_zero]⟩⟩
    linarith [(box_leftEllipse h2).1.2, (box_upperCircle h1).1.1]

/-- The tangle made of the ellipse and the circle. -/
noncomputable def pair : GeometricTangle (.empty true) (.empty true) :=
  ofZeros (fun z => leftEllipse z * upperCircle z) (contDiff_ellipse.mul contDiff_ellipse)
    (fun z hz => iff_of_false (fun h => (mem_interior_of_pair h).2 hz) (notMem_annulusMarks_zero z))
    (fun z _ h => by
      refine ⟨?_, fun hz => absurd hz (notMem_annulusMarks_zero z)⟩
      obtain ⟨k, hk, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := fderiv_pair h
      · rw [h2]
        exact smul_ne_zero hk (fderiv_ellipse_ne_zero (by norm_num) (by norm_num) h1)
      · rw [h2]
        exact smul_ne_zero hk (fderiv_ellipse_ne_zero (by norm_num) (by norm_num) h1))
    (decide_eq_true (by norm_num [leftEllipse, upperCircle, ellipse]))
    (decide_eq_true (by norm_num [leftEllipse, upperCircle, ellipse]))

/-- The points of the two curves. -/
theorem mem_pair {z : ℂ} : z ∈ pair.curve ↔ leftEllipse z = 0 ∨ upperCircle z = 0 := by
  rw [← mul_eq_zero]
  exact ⟨fun h => h.2, fun h => ⟨(mem_interior_of_pair h).1, h⟩⟩

/-- The tangle is given by the equations of the ellipse and of the circle. -/
theorem curve_pair : pair.curve =
    {z | 64 * (z.re + 1 / 4) ^ 2 + 64 / 49 * (z.im - 1 / 2) ^ 2 = 1} ∪
      Metric.sphere ⟨1 / 2, 9 / 8⟩ (1 / 16) := by
  ext z
  rw [mem_pair, mem_union, mem_sphere_iff_ellipse (by norm_num)]
  refine or_congr_left ?_
  simp only [leftEllipse, ellipse, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-- A tangle is determined by its curve. -/
theorem eq_of_curve_eq {a b : ShadedObj} {T T' : GeometricTangle a b} (h : T.curve = T'.curve) :
    T = T' := by
  cases T
  cases T'
  cases h
  rfl

/-- The ellipse passes every height between its highest and its lowest point twice. -/
theorem encard_left_pair {x y : ℝ} (hy : |y - 1 / 2| < 7 / 8) (hx : -1 / 8 < x)
    (hC : ∀ z : ℂ, upperCircle z = 0 → z.im = y → x ≤ z.re) :
    {z ∈ pair.curve | z.im = y ∧ z.re < x}.encard = 2 := by
  have hy' : ((y - 1 / 2) / (7 / 8)) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 8),
      div_lt_one (by norm_num)]
    exact hy
  obtain ⟨t, ht, hset, -⟩ := setOf_im_eq_and_ellipse_eq_zero (c := ⟨-1 / 4, 1 / 2⟩) (r := 1 / 8)
    (s := 7 / 8) (by norm_num) hy'
  have h : {z ∈ pair.curve | z.im = y ∧ z.re < x} = {z : ℂ | z.im = y ∧ leftEllipse z = 0} := by
    ext z
    constructor
    · rintro ⟨h1, h2, h3⟩
      rcases mem_pair.1 h1 with h1 | h1
      · exact ⟨h2, h1⟩
      · exact absurd h3 (hC z h1 h2).not_gt
    · rintro ⟨h1, h2⟩
      exact ⟨mem_pair.2 (Or.inl h2), h1, (box_leftEllipse h2).1.2.trans_lt hx⟩
  rw [h, hset]
  refine encard_pair fun h => ?_
  have := congrArg Complex.re h
  simp only at this
  linarith

/-- Near a point of one of the two curves the tangle is that curve. -/
theorem eventually_mem_pair {q : ℂ} :
    (leftEllipse q = 0 → ∀ᶠ z in 𝓝 q, z ∈ pair.curve ↔ leftEllipse z = 0) ∧
      (upperCircle q = 0 → ∀ᶠ z in 𝓝 q, z ∈ pair.curve ↔ upperCircle z = 0) := by
  constructor
  · intro h
    have h1 : upperCircle q ≠ 0 := fun h' => by
      linarith [(box_leftEllipse h).1.2, (box_upperCircle h').1.1]
    filter_upwards [contDiff_ellipse.continuous.continuousAt.eventually_ne h1] with z hz
    rw [mem_pair, or_iff_left hz]
  · intro h
    have h1 : leftEllipse q ≠ 0 := fun h' => by
      linarith [(box_leftEllipse h').1.2, (box_upperCircle h).1.1]
    filter_upwards [contDiff_ellipse.continuous.continuousAt.eventually_ne h1] with z hz
    rw [mem_pair, or_iff_right hz]

/-- The highest and the lowest points of the two curves: each is a maximum or a minimum, and none or
two points of the curves lie on its left. -/
theorem extremum_pair {q : ℂ} {g : ℕ × Bool}
    (h : q = ⟨-1 / 4, 11 / 8⟩ ∧ g = (0, true) ∨ q = ⟨1 / 2, 19 / 16⟩ ∧ g = (2, true) ∨
      q = ⟨1 / 2, 17 / 16⟩ ∧ g = (2, false) ∨ q = ⟨-1 / 4, -3 / 8⟩ ∧ g = (0, false)) :
    q ∈ pair.curve ∧ {z ∈ pair.curve | z.im = q.im ∧ z.re < q.re}.encard = g.1 ∧
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ᶠ z in 𝓝 q, z ∈ pair.curve ↔ z.im = f z.re) ∧
        deriv f q.re = 0 ∧
        if g.2 then deriv (deriv f) q.re < 0 else 0 < deriv (deriv f) q.re := by
  have hcirc : ∀ y, (y - 9 / 8) ^ 2 = (1 / 16 : ℝ) ^ 2 → |y - 1 / 2| < 7 / 8 →
      {z ∈ pair.curve | z.im = y ∧ z.re < 1 / 2}.encard = 2 := fun y hy hy' =>
    encard_left_pair hy' (by norm_num) fun z h1 h2 =>
      (re_eq_of_ellipse (by norm_num) (by norm_num) h1 (by rw [h2]; exact hy)).ge
  have hell : ∀ y, (y - 1 / 2) ^ 2 = (7 / 8 : ℝ) ^ 2 → (y < 17 / 16 ∨ 19 / 16 < y) →
      {z ∈ pair.curve | z.im = y ∧ z.re < -1 / 4}.encard = 0 := fun y hy hy' => by
    refine encard_eq_zero.2 (eq_empty_of_forall_notMem fun z hz => ?_)
    rcases mem_pair.1 hz.1 with h | h
    · exact hz.2.2.ne (re_eq_of_ellipse (by norm_num) (by norm_num) h (by rw [hz.2.1]; exact hy))
    · rcases hy' with hy' | hy' <;>
        linarith [(box_upperCircle h).2.1, (box_upperCircle h).2.2, hz.2.1]
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := exists_extremum_of_ellipse (q := ⟨-1 / 4, 11 / 8⟩) (c := ⟨-1 / 4, 1 / 2⟩)
      (r := 1 / 8) (s := 7 / 8) (b := true) (by norm_num) (by norm_num) (by norm_num)
      (eventually_mem_pair.1 (by norm_num [leftEllipse, ellipse]))
    exact ⟨h1, hell _ (by norm_num) (by norm_num), h2⟩
  · obtain ⟨h1, h2⟩ := exists_extremum_of_ellipse (q := ⟨1 / 2, 19 / 16⟩) (c := ⟨1 / 2, 9 / 8⟩)
      (r := 1 / 16) (s := 1 / 16) (b := true) (by norm_num) (by norm_num) (by norm_num)
      (eventually_mem_pair.2 (by norm_num [upperCircle, ellipse]))
    exact ⟨h1, hcirc _ (by norm_num) (by norm_num [abs_lt]), h2⟩
  · obtain ⟨h1, h2⟩ := exists_extremum_of_ellipse (q := ⟨1 / 2, 17 / 16⟩) (c := ⟨1 / 2, 9 / 8⟩)
      (r := 1 / 16) (s := -(1 / 16)) (b := false) (by norm_num) (by norm_num) (by norm_num) (by
        rw [ellipse_neg]
        exact eventually_mem_pair.2 (by norm_num [upperCircle, ellipse]))
    exact ⟨h1, hcirc _ (by norm_num) (by norm_num [abs_lt]), h2⟩
  · obtain ⟨h1, h2⟩ := exists_extremum_of_ellipse (q := ⟨-1 / 4, -3 / 8⟩) (c := ⟨-1 / 4, 1 / 2⟩)
      (r := 1 / 8) (s := -(7 / 8)) (b := false) (by norm_num) (by norm_num) (by norm_num) (by
        rw [ellipse_neg]
        exact eventually_mem_pair.1 (by norm_num [leftEllipse, ellipse]))
    exact ⟨h1, hell _ (by norm_num) (by norm_num), h2⟩

/-- At the heights of the hole two points of the curves lie on the left of the hole and none on its
right. -/
theorem encard_hole_pair {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    {z ∈ pair.curve | z.im = y ∧ z.re < 0}.encard = 2 ∧
      ∀ x : ℝ, 1 ≤ x → {z ∈ pair.curve | z.im = y ∧ x < z.re}.encard = 0 := by
  constructor
  · refine encard_left_pair ?_ (by norm_num) fun z h1 h2 => ?_
    · rw [abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    · linarith [(box_upperCircle h1).2.1, hy.2]
  · refine fun x hx => encard_eq_zero.2 (eq_empty_of_forall_notMem fun z hz => ?_)
    have h2 : x < z.re := hz.2.2
    rcases mem_pair.1 hz.1 with h | h
    · linarith [(box_leftEllipse h).1.2]
    · linarith [(box_upperCircle h).1.2]

/-- The height is regular on the two curves except at their highest and lowest points. -/
theorem isSubmersiveOnAt_pair {p : ℂ} (hp : p ∈ pair.curve) (h1 : p ≠ ⟨-1 / 4, 11 / 8⟩)
    (h2 : p ≠ ⟨1 / 2, 19 / 16⟩) (h3 : p ≠ ⟨1 / 2, 17 / 16⟩) (h4 : p ≠ ⟨-1 / 4, -3 / 8⟩) :
    HigherBord.IsSubmersiveOnAt 1 pair.curve Complex.imLm ⊤ p := by
  rcases mem_pair.1 hp with h | h
  · refine isSubmersiveOnAt_im_of_scalar hp contDiff_ellipse (fun h' => ?_)
      (eventually_mem_pair.1 h)
    rcases eq_of_ellipse (by norm_num) (by norm_num) h h' with rfl | rfl
    · exact h1 (by norm_num)
    · exact h4 (by norm_num)
  · refine isSubmersiveOnAt_im_of_scalar hp contDiff_ellipse (fun h' => ?_)
      (eventually_mem_pair.2 h)
    rcases eq_of_ellipse (by norm_num) (by norm_num) h h' with rfl | rfl
    · exact h2 (by norm_num)
    · exact h3 (by norm_num)

/-- The word of the ellipse beside the hole and the circle above it: a cap with no string on its
left, a cap and a cup with two strings on their left, the hole with two strings on its left and
none on its right, and a cup. -/
def pairWord : AnnularTLTangle (.empty true) (.empty true) where
  left := 2
  right := 0
  above := [(0, true), (2, true), (2, false)]
  below := [(0, false)]
  above_valid := by decide
  below_valid := by decide
  shade_left := by decide

/-- A word is determined by its four entries. -/
theorem eq_iff_entries {a b : ShadedObj} {w w' : AnnularTLTangle a b} : w = w' ↔
    w.left = w'.left ∧ w.right = w'.right ∧ w.above = w'.above ∧ w.below = w'.below := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h1, h2, h3, h4⟩ => ?_⟩
  cases w
  cases w'
  simp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  rfl

end ComparisonTheorems.AnnularIsotopy.Examples
