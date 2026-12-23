/-
Tests for the shape parameter of an ideal hyperbolic tetrahedron.
-/
import Canon.Hyperbolic.ShapeParameter
import Canon.Hyperbolic.IdealSimplex.Sanity
import Canon.Geometry.Hyperbolic.KnotComplement
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.RingTheory.KTheory.PreBloch

/-!
# Tests for the shape parameter of an ideal hyperbolic tetrahedron

* Values: the shape parameter is `z` for `∞, 0, 1, z`; with the first vertex at `∞` it is the
  invariant `(t - v) / (u - v)` of the link triangle; for four points of the plane it is the
  cross-ratio; the edges from `∞` to `0`, `z`, `1` of `∞, 0, 1, z` carry the labels `z`,
  `(z - 1) / z`, `1 / (1 - z)`; the regular ideal tetrahedron has the three labels
  `(1 + √3 i) / 2`.
* Properties: invariance under Möbius transformations; opposite edges carry equal labels; the
  labels of the three edges at a vertex, in clockwise order, satisfy `z₁ z₂ z₃ = -1` and
  `1 - z₁ + z₁ z₂ = 0`, and have positive imaginary part together; reversing the orientation
  inverts the label; the argument of the label is the dihedral angle, `arg z` and
  `arg (1 - 1 / z)` for `∞, 0, 1, z`.
* Tetrahedra: four distinct points at infinity are the vertices of an ideal tetrahedron exactly
  when their shape parameter is not real; an isometry moves the tetrahedron to the one with
  vertices `∞, 0, 1, z`, for `z` its shape parameter, and for `z` either of the other two labels;
  tetrahedra with equal shape parameters are congruent; every ideal tetrahedron has an ordering of
  its vertices with shape parameter in the upper half-plane.
* Coinciding vertices: the values `0` and `1`; four points of a line have a real value.
* The same notion with four separate arguments: `UpperHalfSpace.shapeParameter a b c d`, the
  cross-ratio defined by cases on which point is `∞`, is the shape parameter of `a, b, c, d`
  when `a ≠ b` and `c ≠ d`.
-/

namespace Hyperbolic

open ComplexConjugate

open scoped OnePoint Pointwise

/-! ### Values -/

/-- The tetrahedron with vertices `∞`, `0`, `1`, `z` has the shape parameter `z`. -/
theorem shapeParameter_vertices (z : ℂ) :
    shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] = z :=
  shapeParameter_infty_zero_one z

/-- Value: the tetrahedron with vertices `∞`, `0`, `1`, `2 i` has the shape parameter `2 i`. -/
theorem shapeParameter_two_I :
    shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      ((2 * Complex.I : ℂ) : OnePoint ℂ)] = 2 * Complex.I :=
  shapeParameter_infty_zero_one _

/-- With the first vertex at `∞`, the shape parameter is the invariant of the link triangle at
the corner on the edge: for the vertices `∞, v, u, t` it is the ratio `(t - v) / (u - v)` of the
two sides at `v` of the triangle `t`, `u`, `v`. -/
theorem shapeParameter_link (v u t : ℂ) :
    shapeParameter ![∞, (v : OnePoint ℂ), (u : OnePoint ℂ), (t : OnePoint ℂ)] =
      (t - v) / (u - v) :=
  shapeParameter_infty v u t

/-- For four points of the boundary plane the shape parameter is the cross-ratio
`(a - c) (b - d) / ((a - d) (b - c))`. -/
theorem shapeParameter_coe (a b c d : ℂ) :
    shapeParameter ![(a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ), (d : OnePoint ℂ)] =
      (a - c) * (b - d) / ((a - d) * (b - c)) := by
  simp [shapeParameter]

/-- The three labels of `∞, 0, 1, z`: the edges from `∞` to `0`, to `z` and to `1` carry `z`,
`(z - 1) / z` and `1 / (1 - z)`. -/
theorem shapeParameter_three_labels (z : ℂ) :
    shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] = z ∧
    shapeParameter ![∞, (z : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)] =
      (z - 1) / z ∧
    shapeParameter ![∞, ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)] =
      1 / (1 - z) := by
  refine ⟨shapeParameter_infty_zero_one z, ?_, ?_⟩
  · rw [shapeParameter_infty, zero_sub, ← neg_sub z 1, neg_div_neg_eq]
  · rw [shapeParameter_infty, zero_sub, ← neg_sub 1 z, neg_div_neg_eq]

/-- Example: the regular ideal tetrahedron, with vertices `∞`, `0`, `1` and
`z = (1 + √3 i) / 2`: its three labels are all equal to `z`. -/
theorem shapeParameter_regular :
    shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ)] = ⟨1 / 2, √3 / 2⟩ ∧
    shapeParameter ![∞, ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ)] = ⟨1 / 2, √3 / 2⟩ ∧
    shapeParameter ![∞, ((1 : ℂ) : OnePoint ℂ), ((⟨1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ),
      ((0 : ℂ) : OnePoint ℂ)] = ⟨1 / 2, √3 / 2⟩ := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hz : (⟨1 / 2, √3 / 2⟩ : ℂ) ≠ 0 := fun e => by
    have := congrArg Complex.re e
    norm_num at this
  have hz1 : (1 : ℂ) - ⟨1 / 2, √3 / 2⟩ ≠ 0 := fun e => by
    have := congrArg Complex.re e
    norm_num at this
  have key : (⟨1 / 2, √3 / 2⟩ : ℂ) * ⟨1 / 2, √3 / 2⟩ = ⟨1 / 2, √3 / 2⟩ - 1 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.sub_im, Complex.one_im]
      ring
  obtain ⟨e1, e2, e3⟩ := shapeParameter_three_labels ⟨1 / 2, √3 / 2⟩
  refine ⟨e1, ?_, ?_⟩
  · rw [e2, div_eq_iff hz, key]
  · rw [e3, div_eq_iff hz1]
    linear_combination key

/-- Example: the regular ideal tetrahedron, with vertices `∞` and the cube roots of unity `1`,
`(-1 + √3 i) / 2`, `(-1 - √3 i) / 2`, has the shape parameter `(1 + √3 i) / 2`. -/
theorem shapeParameter_cubeRoots :
    shapeParameter ![∞, ((1 : ℂ) : OnePoint ℂ), ((⟨-1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ),
      ((⟨-1 / 2, -(√3 / 2)⟩ : ℂ) : OnePoint ℂ)] = ⟨1 / 2, √3 / 2⟩ := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : (⟨-1 / 2, √3 / 2⟩ : ℂ) - 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    norm_num at this
  rw [shapeParameter_infty, div_eq_iff hne]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im, Complex.one_im]
    nlinarith
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_im, Complex.sub_im, Complex.one_im]
    ring

/-! ### Properties -/

/-- The shape parameter is invariant under Möbius transformations, the orientation preserving
isometries of hyperbolic 3-space acting on the points at infinity. -/
theorem shapeParameter_moebius (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v : Fin 4 → OnePoint ℂ) :
    shapeParameter (fun i => Matrix.SpecialLinearGroup.toGL g • v i) = shapeParameter v :=
  shapeParameter_smul g v

/-- Opposite edges carry equal labels: the shape parameters read at the edge from `v 2` to `v 3`
and at the edge from `v 0` to `v 1` are equal. -/
theorem shapeParameter_opposite_edge (v : Fin 4 → OnePoint ℂ) :
    shapeParameter ![v 2, v 3, v 0, v 1] = shapeParameter v :=
  shapeParameter_opposite v

/-- The label of an edge does not depend on its direction: the shape parameters read at the edge
from `v 1` to `v 0` and at the edge from `v 0` to `v 1` are equal. -/
theorem shapeParameter_reverse_edge (v : Fin 4 → OnePoint ℂ) :
    shapeParameter ![v 1, v 0, v 3, v 2] = shapeParameter v := by
  simp only [shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The labels `z₁`, `z₂` of the edges from `v 0` to `v 1` and from `v 0` to `v 3`, consecutive
in clockwise order around the vertex `v 0`, satisfy `1 - z₁ + z₁ z₂ = 0`: any one of the labels
determines the others. -/
theorem one_sub_shapeParameter_add_mul (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    1 - shapeParameter v + shapeParameter v * shapeParameter ![v 0, v 3, v 1, v 2] = 0 :=
  one_sub_shapeParameter_add v hv

/-- The labels of the three edges at the vertex `v 0`, in clockwise order, have the product
`-1`. -/
theorem shapeParameter_mul_mul_eq_neg_one (v : Fin 4 → OnePoint ℂ)
    (hv : Function.Injective v) :
    shapeParameter v * shapeParameter ![v 0, v 3, v 1, v 2] *
      shapeParameter ![v 0, v 2, v 3, v 1] = -1 :=
  shapeParameter_mul_mul v hv

/-- The three labels of a positively oriented tetrahedron have positive imaginary part: if the
label of the edge from `v 0` to `v 1` does, so do the labels of the edges from `v 0` to `v 3` and
from `v 0` to `v 2`. -/
theorem im_shapeParameter_rotate_pos (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v)
    (h : 0 < (shapeParameter v).im) :
    0 < (shapeParameter ![v 0, v 3, v 1, v 2]).im ∧
      0 < (shapeParameter ![v 0, v 2, v 3, v 1]).im := by
  have h1 := one_sub_shapeParameter_add v hv
  have h2 := shapeParameter_mul_mul v hv
  have hz : shapeParameter v ≠ 0 := fun e => by simp [e] at h
  have hz1 : 1 - shapeParameter v ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.one_im, Complex.zero_im] at this
    linarith
  have e2 : shapeParameter ![v 0, v 3, v 1, v 2] = 1 - (shapeParameter v)⁻¹ := by
    field_simp
    linear_combination h1
  have e3 : shapeParameter ![v 0, v 2, v 3, v 1] = (1 - shapeParameter v)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination (-1 : ℂ) * h2 + shapeParameter ![v 0, v 2, v 3, v 1] * h1
  constructor
  · rw [e2, Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos h (Complex.normSq_pos.2 hz)
  · rw [e3, Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg]
    exact div_pos h (Complex.normSq_pos.2 hz1)

/-- With two vertices interchanged, which reverses the orientation, the shape parameter is
replaced by its inverse. -/
theorem shapeParameter_swap (v : Fin 4 → OnePoint ℂ) :
    shapeParameter ![v 0, v 1, v 3, v 2] = (shapeParameter v)⁻¹ := by
  simp only [shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [inv_div]

/-- A negatively oriented tetrahedron has a shape parameter of negative imaginary part: if the
shape parameter of `v 0, v 1, v 2, v 3` has positive imaginary part, that of
`v 0, v 1, v 3, v 2` has negative imaginary part. -/
theorem im_shapeParameter_swap_neg (v : Fin 4 → OnePoint ℂ) (h : 0 < (shapeParameter v).im) :
    (shapeParameter ![v 0, v 1, v 3, v 2]).im < 0 := by
  rw [shapeParameter_swap, Complex.inv_im]
  have h0 : shapeParameter v ≠ 0 := fun e => by simp [e] at h
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 h) (Complex.normSq_pos.2 h0)

/-- An oriented ideal tetrahedron can be positioned with its vertices at `∞`, `0`, `1` and `z`,
where `z` is its shape parameter: a Möbius transformation takes four distinct points at infinity
`v 0, v 1, v 2, v 3` to `∞, 0, 1, z`. -/
theorem exists_moebius_normal_position (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      (fun i => Matrix.SpecialLinearGroup.toGL g • v i) =
        ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
          ((shapeParameter v : ℂ) : OnePoint ℂ)] :=
  exists_moebius_eq_infty_zero_one v (hv.ne (by decide)) (hv.ne (by decide))
    (hv.ne (by decide)) (hv.ne (by decide))

/-- Four distinct vertices have a shape parameter different from `0` and `1`. -/
theorem shapeParameter_ne_zero_one (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    shapeParameter v ≠ 0 ∧ shapeParameter v ≠ 1 := by
  have hne : ∀ i j : Fin 4, i ≠ j → idealBracket (v i) (v j) ≠ 0 := fun i j hij h =>
    hij (hv (idealBracket_eq_zero_iff.1 h))
  have h := one_sub_shapeParameter_add v hv
  refine ⟨?_, fun h1 => ?_⟩
  · rw [shapeParameter]
    exact div_ne_zero (mul_ne_zero (hne 0 2 (by decide)) (hne 1 3 (by decide)))
      (mul_ne_zero (hne 0 3 (by decide)) (hne 1 2 (by decide)))
  · rw [h1, sub_self, zero_add, one_mul] at h
    rw [shapeParameter] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    exact div_ne_zero (mul_ne_zero (hne 0 1 (by decide)) (hne 3 2 (by decide)))
      (mul_ne_zero (hne 0 2 (by decide)) (hne 3 1 (by decide))) h

/-- The dihedral angle: for the vertices `∞, v, u, t`, when the shape parameter has positive
imaginary part its argument is the angle at `v` of the link triangle `v`, `u`, `t`, which is the
dihedral angle of the tetrahedron at the edge from `∞` to `v`. -/
theorem arg_shapeParameter_link {v u t : ℂ}
    (h : 0 < (shapeParameter ![∞, (v : OnePoint ℂ), (u : OnePoint ℂ), (t : OnePoint ℂ)]).im) :
    (shapeParameter ![∞, (v : OnePoint ℂ), (u : OnePoint ℂ), (t : OnePoint ℂ)]).arg =
      EuclideanGeometry.angle u v t := by
  rw [shapeParameter_infty] at h ⊢
  have huv : u - v ≠ 0 := fun e => by simp [e] at h
  have htv : t - v ≠ 0 := fun e => by simp [e] at h
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle_comm,
    Complex.angle_eq_abs_arg htv huv]
  exact (abs_of_nonneg (Complex.arg_nonneg_iff.2 h.le)).symm

/-- Value: for `Im z > 0` the dihedral angle `α` of the tetrahedron `∞, 0, 1, z` at the edge from
`∞` to `0`, the angle at `0` of the triangle `0`, `1`, `z`, is the argument of the label `z` of
that edge. -/
theorem angle_zero_eq_arg_shapeParameter {z : ℂ} (hz : 0 < z.im) :
    EuclideanGeometry.angle (1 : ℂ) 0 z = (shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)]).arg ∧
    (shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      (z : OnePoint ℂ)]).arg = z.arg := by
  have e := shapeParameter_infty_zero_one z
  refine ⟨(arg_shapeParameter_link ?_).symm, by rw [e]⟩
  rw [e]
  exact hz

/-- Value: for `Im z > 0` the dihedral angle `β` of the tetrahedron `∞, 0, 1, z` at the edge from
`∞` to `z`, the angle at `z` of the triangle `0`, `1`, `z`, is `arg (1 - 1 / z)`, the argument of
the label `1 - 1 / z` of that edge. -/
theorem angle_self_eq_arg_shapeParameter {z : ℂ} (hz : 0 < z.im) :
    shapeParameter ![∞, (z : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ)] =
      1 - 1 / z ∧
    EuclideanGeometry.angle (0 : ℂ) z 1 = (1 - 1 / z).arg := by
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have e : shapeParameter ![∞, (z : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ)] = 1 - 1 / z := by
    rw [(shapeParameter_three_labels z).2.1]
    field_simp
  have him : 0 < (shapeParameter ![∞, (z : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ),
      ((1 : ℂ) : OnePoint ℂ)]).im := by
    rw [e, one_div, Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  exact ⟨e, by rw [← arg_shapeParameter_link him, e]⟩

/-! ### Tetrahedra -/

/-- Four distinct points at infinity are the vertices of an ideal tetrahedron, that is, do not
lie on a line or circle of the boundary, exactly when their shape parameter is not real. -/
theorem linearIndependent_idealPointMatrix_iff_im_shapeParameter (v : Fin 4 → OnePoint ℂ)
    (hv : Function.Injective v) :
    (LinearIndependent ℝ fun i => idealPointMatrix (v i)) ↔ (shapeParameter v).im ≠ 0 := by
  obtain ⟨g, hg⟩ := exists_moebius_normal_position v hv
  have key : (LinearIndependent ℝ fun i => idealPointMatrix
      (![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((shapeParameter v : ℂ) : OnePoint ℂ)] i)) ↔ (shapeParameter v).im ≠ 0 := by
    rw [linearIndependent_idealPointMatrix_infty_iff]
    simp
  rw [← key, ← hg]
  refine ⟨linearIndependent_idealPointMatrix_smul g, fun h => ?_⟩
  have h' := linearIndependent_idealPointMatrix_smul g⁻¹ h
  simpa only [map_inv, inv_smul_smul] using h'

/-- The ideal simplex on four distinct points at infinity is an ideal tetrahedron exactly when
their shape parameter is not real: a real shape parameter is that of a flat quadrilateral. -/
theorem isIdealTetrahedron_idealSimplex_iff_im_shapeParameter (v : Fin 4 → OnePoint ℂ)
    (hv : Function.Injective v) :
    IsIdealTetrahedron (idealSimplex v) ↔ (shapeParameter v).im ≠ 0 :=
  (isIdealTetrahedron_idealSimplex_iff v).trans
    (linearIndependent_idealPointMatrix_iff_im_shapeParameter v hv)

/-- Normal position: the ideal simplex on four distinct points at infinity is mapped, by the
Poincaré extension of a matrix of `SL(2, ℂ)`, onto the ideal simplex `Δ(z)` on `∞`, `0`, `1`,
`z`, where `z` is the shape parameter. -/
theorem exists_smul_idealSimplex_eq (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      g • idealSimplex v = idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((shapeParameter v : ℂ) : OnePoint ℂ)] := by
  obtain ⟨g, hg⟩ := exists_moebius_normal_position v hv
  exact ⟨g, by rw [smul_idealSimplex, hg]⟩

/-- The shape parameter determines the tetrahedron up to congruence: two ideal simplices, each on
four distinct points at infinity, with equal shape parameters are mapped to one another by the
Poincaré extension of a matrix of `SL(2, ℂ)`. -/
theorem exists_smul_idealSimplex_eq_of_shapeParameter_eq (v w : Fin 4 → OnePoint ℂ)
    (hv : Function.Injective v) (hw : Function.Injective w)
    (h : shapeParameter v = shapeParameter w) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ, g • idealSimplex v = idealSimplex w := by
  obtain ⟨g, hg⟩ := exists_smul_idealSimplex_eq v hv
  obtain ⟨k, hk⟩ := exists_smul_idealSimplex_eq w hw
  exact ⟨k⁻¹ * g, by rw [mul_smul, hg, h, ← hk, inv_smul_smul]⟩

/-- Any one of the three labels serves as the shape parameter: the ideal simplex on four distinct
points at infinity is also congruent to `Δ(z)` for `z` the label of the edge from `v 0` to
`v 3`, and for `z` the label of the edge from `v 0` to `v 2`. -/
theorem exists_smul_idealSimplex_eq_rotate (v : Fin 4 → OnePoint ℂ) (hv : Function.Injective v) :
    (∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      g • idealSimplex v = idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((shapeParameter ![v 0, v 3, v 1, v 2] : ℂ) : OnePoint ℂ)]) ∧
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      g • idealSimplex v = idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((shapeParameter ![v 0, v 2, v 3, v 1] : ℂ) : OnePoint ℂ)] := by
  have e1 : ![v 0, v 3, v 1, v 2] = v ∘ (Equiv.swap 1 3 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  have e2 : ![v 0, v 2, v 3, v 1] = v ∘ (Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  constructor
  · obtain ⟨g, hg⟩ := exists_smul_idealSimplex_eq ![v 0, v 3, v 1, v 2]
      (by rw [e1]; exact hv.comp (Equiv.injective _))
    refine ⟨g, ?_⟩
    rw [← hg, e1, idealSimplex_comp_equiv]
  · obtain ⟨g, hg⟩ := exists_smul_idealSimplex_eq ![v 0, v 2, v 3, v 1]
      (by rw [e2]; exact hv.comp (Equiv.injective _))
    refine ⟨g, ?_⟩
    rw [← hg, e2, idealSimplex_comp_equiv]

/-- Example: the regular ideal tetrahedron is the ideal simplex on four points with the shape
parameter `(1 + √3 i) / 2`. -/
theorem exists_idealSimplex_eq_regularIdealTetrahedron :
    ∃ v : Fin 4 → OnePoint ℂ, idealSimplex v = v3.regularIdealTetrahedron ∧
      shapeParameter v = ⟨1 / 2, √3 / 2⟩ :=
  ⟨_, idealSimplex_cubeRoots, shapeParameter_cubeRoots⟩

/-- The upper half-plane parametrizes the ideal tetrahedra: the vertices of every ideal
tetrahedron can be ordered so that the shape parameter `z` has positive imaginary part, and the
Poincaré extension of a matrix of `SL(2, ℂ)`, an orientation preserving isometry of hyperbolic
3-space, then maps the tetrahedron onto `Δ(z)`, the ideal simplex on `∞`, `0`, `1`, `z`. -/
theorem exists_smul_eq_idealSimplex_shapeParameter {T : Set UpperHalfSpace}
    (hT : IsIdealTetrahedron T) :
    ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 4 → OnePoint ℂ),
      T = idealSimplex v ∧ 0 < (shapeParameter v).im ∧
        g • T = idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
          ((shapeParameter v : ℂ) : OnePoint ℂ)] := by
  obtain ⟨v, hv, rfl⟩ := hT
  have hvi : Function.Injective v := fun i j h => hv.injective (by simp only [h])
  have him := (linearIndependent_idealPointMatrix_iff_im_shapeParameter v hvi).1 hv
  rcases lt_or_gt_of_ne him with hneg | hpos
  · have e : ![v 0, v 1, v 3, v 2] = v ∘ (Equiv.swap 2 3 : Equiv.Perm (Fin 4)) := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_def]
    have hS : idealSimplex ![v 0, v 1, v 3, v 2] = idealSimplex v := by
      rw [e, idealSimplex_comp_equiv]
    have hpos : 0 < (shapeParameter ![v 0, v 1, v 3, v 2]).im := by
      rw [shapeParameter_swap, Complex.inv_im]
      have h0 : shapeParameter v ≠ 0 := fun e => by simp [e] at hneg
      exact div_pos (neg_pos.2 hneg) (Complex.normSq_pos.2 h0)
    obtain ⟨g, hg⟩ := exists_smul_idealSimplex_eq ![v 0, v 1, v 3, v 2]
      (by rw [e]; exact hvi.comp (Equiv.injective _))
    exact ⟨g, _, hS.symm, hpos, by rw [← hS, hg]⟩
  · obtain ⟨g, hg⟩ := exists_smul_idealSimplex_eq v hvi
    exact ⟨g, v, rfl, hpos, hg⟩

/-! ### Coinciding vertices and flat quadrilaterals -/

/-- Coinciding vertices: when the first and third vertices coincide the formula returns `0`. -/
theorem shapeParameter_eq_zero_of_eq (a b d : OnePoint ℂ) :
    shapeParameter ![a, b, a, d] = 0 := by
  have h : idealBracket a a = 0 := idealBracket_eq_zero_iff.2 rfl
  simp [shapeParameter, h]

/-- The stated default: when the first and the last vertex coincide the denominator of the
cross-ratio vanishes, and the value is `0`. -/
theorem shapeParameter_eq_zero_of_eq_last (a b c : OnePoint ℂ) :
    shapeParameter ![a, b, c, a] = 0 := by
  have h : idealBracket a a = 0 := idealBracket_eq_zero_iff.2 rfl
  simp [shapeParameter, h]

/-- The stated default: when the second and the third vertex coincide the denominator of the
cross-ratio vanishes, and the value is `0`. -/
theorem shapeParameter_eq_zero_of_eq_mid (a b d : OnePoint ℂ) :
    shapeParameter ![a, b, b, d] = 0 := by
  have h : idealBracket b b = 0 := idealBracket_eq_zero_iff.2 rfl
  simp [shapeParameter, h]

/-- Coinciding vertices: when the first two vertices coincide, and differ from the other two,
the formula returns `1`. -/
theorem shapeParameter_eq_one_of_eq {a c d : OnePoint ℂ} (hac : a ≠ c) (had : a ≠ d) :
    shapeParameter ![a, a, c, d] = 1 := by
  have h1 : idealBracket a c ≠ 0 := fun h => hac (idealBracket_eq_zero_iff.1 h)
  have h2 : idealBracket a d ≠ 0 := fun h => had (idealBracket_eq_zero_iff.1 h)
  simp only [shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [mul_comm]
  exact div_self (mul_ne_zero h2 h1)

/-- Four points of the real line, which span no tetrahedron, have a real shape parameter. -/
theorem im_shapeParameter_ofReal (a b c d : ℝ) :
    (shapeParameter ![((a : ℂ) : OnePoint ℂ), ((b : ℂ) : OnePoint ℂ), ((c : ℂ) : OnePoint ℂ),
      ((d : ℂ) : OnePoint ℂ)]).im = 0 := by
  rw [shapeParameter_coe]
  have e : ((a : ℂ) - c) * (b - d) / ((a - d) * (b - c)) =
      (((a - c) * (b - d) / ((a - d) * (b - c)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.ofReal_im]

/-- The points `∞`, `0`, `1`, `2` of a line have the real shape parameter `2`, and their ideal
simplex is not an ideal tetrahedron. -/
theorem shapeParameter_line :
    shapeParameter ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
      ((2 : ℂ) : OnePoint ℂ)] = 2 ∧
    ¬ IsIdealTetrahedron (idealSimplex
      ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ)]) :=
  ⟨shapeParameter_infty_zero_one 2, not_isIdealTetrahedron_idealSimplex_line⟩

/-! ### The same notion with four separate arguments -/

/-- The same notion with four separate arguments: when `a ≠ b` and `c ≠ d`, the shape parameter
of `a, b, c, d` is the value `UpperHalfSpace.shapeParameter a b c d` of the cross-ratio defined
by cases on which of the four points is `∞`. -/
theorem shapeParameter_eq_upperHalfSpace_shapeParameter {a b c d : OnePoint ℂ} (hab : a ≠ b)
    (hcd : c ≠ d) :
    shapeParameter ![a, b, c, d] = _root_.UpperHalfSpace.shapeParameter a b c d := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;> induction d using OnePoint.rec <;>
    simp [shapeParameter, idealBracket, homogeneousCoord, _root_.UpperHalfSpace.shapeParameter]
      at hab hcd ⊢
  all_goals first | rw [← neg_div_neg_eq, neg_sub, neg_sub] | (congr 1 <;> ring)

/-! ### The cross-ratio of the Bloch group -/

/-- The shape parameter of `v 0, v 1, v 2, v 3` is the cross-ratio `PreBloch.crossRatio` of the four
points with the first two exchanged. -/
theorem shapeParameter_eq_crossRatio (v : Fin 4 → OnePoint ℂ) :
    shapeParameter v = PreBloch.crossRatio (v 1) (v 0) (v 2) (v 3) := by
  have h : ∀ x y : OnePoint ℂ, idealBracket x y = -PreBloch.det y x := by
    intro x y
    induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
      simp [idealBracket, homogeneousCoord, PreBloch.det, PreBloch.coord]
  simp only [shapeParameter, PreBloch.crossRatio, h, neg_mul_neg]
  rw [mul_comm (PreBloch.det (v 2) (v 0))]

/-- The cross-ratio `PreBloch.crossRatio` of the four vertices in order is the inverse of the shape
parameter: it is the label of the edge `v 0 v 1` for the opposite orientation. -/
theorem crossRatio_eq_inv_shapeParameter (v : Fin 4 → OnePoint ℂ) :
    PreBloch.crossRatio (v 0) (v 1) (v 2) (v 3) = (shapeParameter v)⁻¹ := by
  rw [shapeParameter_eq_crossRatio, PreBloch.crossRatio, PreBloch.crossRatio, inv_div]

end Hyperbolic
