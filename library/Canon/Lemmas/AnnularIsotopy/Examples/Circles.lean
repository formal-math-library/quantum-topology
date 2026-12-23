/-
Circles in the annulus without marked points.
-/
import Canon.Lemmas.AnnularIsotopy.Examples.Ellipse
import Canon.Lemmas.AnnularIsotopy.TangleOfEquation

/-!
# Circles in the annulus without marked points

A circle between the two squares that bound the annulus `A_{0,0}` is a tangle. It turns at its
highest and at its lowest point only.
-/

namespace ComparisonTheorems.AnnularIsotopy.Examples

open Set Metric AnnularTL HigherBord PlanarAlgebra PlanarAlgebraB
open scoped ContDiff Topology

/-- The points between the two squares lie inside the annulus `A_{0,0}`. -/
theorem mem_interior_annulus_zero {z : ℂ} (h : z.re ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (h' : z.im ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (h0 : ¬(z.re ∈ Icc (0 : ℝ) 1 ∧ z.im ∈ Icc (0 : ℝ) 1)) :
    z ∈ annulus 0 0 \ frontier (annulus 0 0) := by
  refine ⟨?_, fun hf => ?_⟩
  · rw [mem_annulus' (a := 3 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num) (by norm_num)]
    exact ⟨⟨Ioo_subset_Icc_self h, Ioo_subset_Icc_self h'⟩, fun h1 =>
      h0 ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩⟩
  · rw [mem_frontier_annulus' (a := 3 / 2) (b := 3 / 2) (d := 1) (by norm_num) (by norm_num)
      (by norm_num)] at hf
    rcases hf with ⟨-, -, h1 | h1 | h1 | h1⟩ | ⟨h1, h2, -⟩
    · exact h.1.ne' h1
    · exact h.2.ne h1
    · exact h'.1.ne' h1
    · exact h'.2.ne h1
    · exact h0 ⟨h1, h2⟩

/-- The annulus `A_{0,0}` has no marked points. -/
theorem notMem_annulusMarks_zero (p : ℂ) : p ∉ annulusMarks 0 0 := by
  rw [annulusMarks, range_standardBoxMark_zero, range_annulusOuterMark_zero, union_empty]
  exact notMem_empty p

variable {c p q : ℂ} {r : ℝ}

/-- A circle inside the annulus `A_{0,0}` is a tangle; the region outside the circle is shaded. -/
theorem exists_curve_eq_circle {s t : Bool} (hr : 0 < r)
    (h : ∀ z ∈ sphere c r, z ∈ annulus 0 0 \ frontier (annulus 0 0))
    (hs : decide (0 < ellipse c r r 0) = s) (ht : decide (0 < ellipse c r r ⟨-1 / 2, -1 / 2⟩) = t) :
    ∃ T : GeometricTangle (.empty s) (.empty t), T.curve = sphere c r := by
  have h' : ∀ z, ellipse c r r z = 0 → z ∈ annulus 0 0 \ frontier (annulus 0 0) :=
    fun z hz => h z ((mem_sphere_iff_ellipse hr).2 hz)
  refine ⟨ofZeros (ellipse c r r) contDiff_ellipse
    (fun z hz => iff_of_false (fun h1 => (h' z h1).2 hz) (notMem_annulusMarks_zero z))
    (fun z _ h1 => ⟨fderiv_ellipse_ne_zero hr.ne' hr.ne' h1,
      fun hz => absurd hz (notMem_annulusMarks_zero z)⟩) hs ht, Set.ext fun z => ?_⟩
  rw [mem_sphere_iff_ellipse hr]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨(h' z h1).1, h1⟩⟩

/-- The highest point of a circle is a maximum, its lowest point is a minimum, and no points of the
circle lie on their left. -/
theorem extremum_circle (hr : 0 < r) {g : ℕ × Bool}
    (h : q = ⟨c.re, c.im + r⟩ ∧ g = (0, true) ∨ q = ⟨c.re, c.im + -r⟩ ∧ g = (0, false)) :
    q ∈ sphere c r ∧ {z ∈ sphere c r | z.im = q.im ∧ z.re < q.re}.encard = g.1 ∧
      ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ᶠ z in 𝓝 q, z ∈ sphere c r ↔ z.im = f z.re) ∧
        deriv f q.re = 0 ∧
        if g.2 then deriv (deriv f) q.re < 0 else 0 < deriv (deriv f) q.re := by
  have hc : ∀ y, (y - c.im) ^ 2 = r ^ 2 → {z ∈ sphere c r | z.im = y ∧ z.re < c.re}.encard = 0 :=
    fun y hy => encard_eq_zero.2 (eq_empty_of_forall_notMem fun z hz => hz.2.2.ne
      (re_eq_of_ellipse hr.ne' hr.ne' ((mem_sphere_iff_ellipse hr).1 hz.1) (by rw [hz.2.1, hy])))
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨h1, h2⟩ := exists_extremum_of_ellipse (c := c) (b := true) hr.ne' rfl hr
      (Filter.Eventually.of_forall fun _ => mem_sphere_iff_ellipse hr)
    exact ⟨h1, hc _ (by ring), h2⟩
  · obtain ⟨h1, h2⟩ := exists_extremum_of_ellipse (T := sphere c r) (c := c) (b := false) hr.ne' rfl
      (neg_lt_zero.2 hr)
      (Filter.Eventually.of_forall fun _ => by rw [ellipse_neg, mem_sphere_iff_ellipse hr])
    exact ⟨h1, hc _ (by ring), h2⟩

/-- The height is regular on a circle except at the highest and the lowest point. -/
theorem isSubmersiveOnAt_circle (hr : 0 < r) (hp : p ∈ sphere c r) (h1 : p ≠ ⟨c.re, c.im + r⟩)
    (h2 : p ≠ ⟨c.re, c.im - r⟩) : IsSubmersiveOnAt 1 (sphere c r) Complex.imLm ⊤ p := by
  refine isSubmersiveOnAt_im_of_scalar hp contDiff_ellipse (fun h => ?_)
    (Filter.Eventually.of_forall fun _ => mem_sphere_iff_ellipse hr)
  exact (eq_of_ellipse hr.ne' hr.ne' ((mem_sphere_iff_ellipse hr).1 hp) h).elim h1 h2

/-- A horizontal line through a point inside a circle meets the circle once on each side of this
point. -/
theorem encard_circle_eq_one (hr : 0 < r) (hp : p ∈ ball c r) :
    {z ∈ sphere c r | z.im = p.im ∧ z.re < p.re}.encard = 1 ∧
      {z ∈ sphere c r | z.im = p.im ∧ p.re < z.re}.encard = 1 := by
  have h1 : (p.re - c.re) ^ 2 + (p.im - c.im) ^ 2 < r ^ 2 := by
    rw [mem_ball_iff_norm, ← sq_lt_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm,
      Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hp
    linarith
  obtain ⟨t, ht, hset, ht2⟩ := setOf_im_eq_and_ellipse_eq_zero (c := c) (r := r) (s := r) hr
    (y := p.im) (by
      rw [div_pow, div_lt_one (by positivity)]
      linarith [sq_nonneg (p.re - c.re)])
  have ht3 : (p.re - c.re) ^ 2 < t ^ 2 := by
    rw [ht2, mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (by positivity)]
    linarith
  obtain ⟨h2, h3⟩ := abs_lt.1 (sq_lt_sq.1 ht3 |>.trans_eq (abs_of_pos ht))
  have hmem : ∀ z : ℂ, z ∈ sphere c r ∧ z.im = p.im ↔
      z = ⟨c.re - t, p.im⟩ ∨ z = ⟨c.re + t, p.im⟩ := fun z => by
    rw [mem_sphere_iff_ellipse hr, and_comm]
    exact Set.ext_iff.1 hset z
  constructor <;> rw [encard_eq_one]
  · refine ⟨⟨c.re - t, p.im⟩, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
    · exact ((hmem z).1 ⟨h.1, h.2.1⟩).resolve_right fun h4 => by
        have := h.2.2
        rw [h4] at this
        linarith
    · rintro rfl
      exact ⟨((hmem _).2 (Or.inl rfl)).1, rfl, by linarith⟩
  · refine ⟨⟨c.re + t, p.im⟩, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
    · exact ((hmem z).1 ⟨h.1, h.2.1⟩).resolve_left fun h4 => by
        have := h.2.2
        rw [h4] at this
        linarith
    · rintro rfl
      exact ⟨((hmem _).2 (Or.inr rfl)).1, rfl, by linarith⟩

/-- A circle lies in the square around it. -/
theorem abs_le_of_mem_circle (hr : 0 < r) (hp : p ∈ sphere c r) :
    p.re ∈ Icc (c.re - r) (c.re + r) ∧ p.im ∈ Icc (c.im - r) (c.im + r) := by
  have h1 := abs_le_of_ellipse_eq_zero hr hr ((mem_sphere_iff_ellipse hr).1 hp)
  rw [abs_le, abs_le] at h1
  exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, by linarith [h1.2.1], by linarith [h1.2.2]⟩

end ComparisonTheorems.AnnularIsotopy.Examples
