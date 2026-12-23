/-
Tests for the shape parameter and the edge labels of an ideal hyperbolic tetrahedron.
-/
import Canon.Geometry.Hyperbolic.TetrahedronShape
import Canon.Hyperbolic.IdealSimplex.Sanity
import Canon.Hyperbolic.ShapeParameter
import Canon.Lemmas.Hyperbolic.ShapeParameter
import Canon.RingTheory.KTheory.PreBloch
import Mathlib.Analysis.Complex.Angle
import Mathlib.Geometry.Euclidean.Triangle

/-!
# Tests: the shape parameter and the edge labels of an ideal tetrahedron

The examples are the tetrahedron `Δ(z)` with vertices `∞`, `0`, `1`, `z`, the regular ideal
tetrahedron `z = (1 + √3 i) / 2` and the two tetrahedra of the complement of the figure-eight
knot, the examples of the source; four points of a line, which span no tetrahedron, fail.  The
tests show that

* `UpperHalfSpace.shapeParameter` takes the value `z` at `Δ(z)`, is the invariant of the link
  triangle at the vertex `∞`, and agrees with `Hyperbolic.shapeParameter`, the same notion for a
  family of four vertices;
* it is invariant under Möbius transformations, equal at opposite edges, inverted when the
  orientation is reversed, and the three labels at a vertex satisfy `z₁ z₂ z₃ = -1` and
  `1 - z₁ + z₁ z₂ = 0`;
* four distinct points can be moved to `∞`, `0`, `1`, `z` with `z` their shape parameter, they
  span an ideal tetrahedron exactly when `z` is not real, and the argument of `z` is a dihedral
  angle;
* `UpperHalfSpace.edgeParameters z` lists the three labels of `Δ(z)` at the corners `0`, `1`, `z`
  of its link triangle, with the source's values, identities and angles, and with the stated
  values at `z = 0` and `z = 1`.
-/

namespace UpperHalfSpace.ShapeSanity

open scoped OnePoint Pointwise Real

/-! ### The shape parameter: values -/

/-- The tetrahedron `Δ(z)` with vertices `∞`, `0`, `1`, `z` has the shape parameter `z`, read at
its edge from `∞` to `0` in either direction and at the opposite edge from `1` to `z` in either
direction: the four readings use the four places of the point `∞`. -/
theorem shapeParameter_infty_zero_one (z : ℂ) :
    shapeParameter ∞ (0 : ℂ) (1 : ℂ) z = z ∧ shapeParameter (0 : ℂ) ∞ z (1 : ℂ) = z ∧
      shapeParameter (1 : ℂ) z ∞ (0 : ℂ) = z ∧ shapeParameter z (1 : ℂ) (0 : ℂ) ∞ = z := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shapeParameter]

/-- With the first vertex at `∞` the shape parameter is the invariant of the link triangle at the
corner on the edge: for the vertices `∞`, `v`, `u`, `t` it is the ratio `(t - v) / (u - v)` of
the two sides at `v` of the triangle `t`, `u`, `v`. -/
theorem shapeParameter_infty_eq_triangle_invariant (v u t : ℂ) :
    shapeParameter ∞ v u t = (t - v) / (u - v) :=
  rfl

/-- The three labels of `Δ(z)`: the edges from `∞` to `0`, to `z` and to `1` carry `z`,
`(z - 1) / z` and `1 / (1 - z)`. -/
theorem shapeParameter_three_labels (z : ℂ) :
    shapeParameter ∞ (0 : ℂ) (1 : ℂ) z = z ∧ shapeParameter ∞ z (0 : ℂ) (1 : ℂ) = (z - 1) / z ∧
      shapeParameter ∞ (1 : ℂ) z (0 : ℂ) = 1 / (1 - z) := by
  refine ⟨by simp [shapeParameter], ?_, ?_⟩
  · change (1 - z) / (0 - z) = (z - 1) / z
    rw [zero_sub, ← neg_sub z 1, neg_div_neg_eq]
  · change (0 - 1) / (z - 1) = 1 / (1 - z)
    rw [zero_sub, ← neg_sub 1 z, neg_div_neg_eq]

/-- Value for four points of the plane: the points `0`, `1`, `2`, `i` have the shape parameter
`2 + 2 i`, the image of `i` under the Möbius transformation `x ↦ 2 (x - 1) / x`, which takes `0`,
`1`, `2` to `∞`, `0`, `1`. -/
theorem shapeParameter_zero_one_two_I :
    shapeParameter (0 : ℂ) (1 : ℂ) (2 : ℂ) Complex.I = 2 + 2 * Complex.I := by
  change (Complex.I - 1) * (2 - 0) / ((Complex.I - 0) * (2 - 1)) = 2 + 2 * Complex.I
  have h : (Complex.I - 0) * ((2 : ℂ) - 1) ≠ 0 := by norm_num [Complex.I_ne_zero]
  rw [div_eq_iff h]
  linear_combination (-2 : ℂ) * Complex.I_mul_I

/-- Example: the regular ideal tetrahedron, with vertices `∞`, `0`, `1` and
`z = (1 + √3 i) / 2`: its three labels are all equal to `z`. -/
theorem shapeParameter_regular_tetrahedron :
    shapeParameter ∞ (0 : ℂ) (1 : ℂ) (⟨1 / 2, √3 / 2⟩ : ℂ) = ⟨1 / 2, √3 / 2⟩ ∧
      shapeParameter ∞ (⟨1 / 2, √3 / 2⟩ : ℂ) (0 : ℂ) (1 : ℂ) = ⟨1 / 2, √3 / 2⟩ ∧
      shapeParameter ∞ (1 : ℂ) (⟨1 / 2, √3 / 2⟩ : ℂ) (0 : ℂ) = ⟨1 / 2, √3 / 2⟩ := by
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

/-! ### The shape parameter: the cross-ratio of `Hyperbolic.shapeParameter` -/

/-- The same notion with the four vertices as one family: when `a ≠ b` and `c ≠ d`, the value
`shapeParameter a b c d` is the shape parameter `Hyperbolic.shapeParameter ![a, b, c, d]`, the
cross-ratio of the brackets of homogeneous coordinates. -/
theorem shapeParameter_eq_hyperbolic_shapeParameter {a b c d : OnePoint ℂ} (hab : a ≠ b) (hcd : c ≠ d) :
    shapeParameter a b c d = Hyperbolic.shapeParameter ![a, b, c, d] := by
  induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
    induction c using OnePoint.rec <;> induction d using OnePoint.rec <;>
    simp [Hyperbolic.shapeParameter, Hyperbolic.idealBracket, Hyperbolic.homogeneousCoord,
      shapeParameter] at hab hcd ⊢
  all_goals first | rw [← neg_div_neg_eq, neg_sub, neg_sub] | (congr 1 <;> ring)

/-- The cross-ratio of the pre-Bloch group is the same number read at the edge taken backwards:
for four distinct points `shapeParameter a b c d` is `PreBloch.crossRatio b a c d`, which is
`(PreBloch.crossRatio a b c d)⁻¹`. In particular both give `Δ(z)` the value `z` when the vertices
of `Δ(z)` are listed as `∞`, `0`, `1`, `z` here and as `0`, `∞`, `1`, `z` there. -/
theorem shapeParameter_eq_preBloch_crossRatio {a b c d : OnePoint ℂ}
    (h : Function.Injective ![a, b, c, d]) :
    shapeParameter a b c d = PreBloch.crossRatio b a c d ∧
      shapeParameter a b c d = (PreBloch.crossRatio a b c d)⁻¹ := by
  have hab : a ≠ b := h.ne (show (0 : Fin 4) ≠ 1 by decide)
  have hac : a ≠ c := h.ne (show (0 : Fin 4) ≠ 2 by decide)
  have had : a ≠ d := h.ne (show (0 : Fin 4) ≠ 3 by decide)
  have hbc : b ≠ c := h.ne (show (1 : Fin 4) ≠ 2 by decide)
  have hbd : b ≠ d := h.ne (show (1 : Fin 4) ≠ 3 by decide)
  have hcd : c ≠ d := h.ne (show (2 : Fin 4) ≠ 3 by decide)
  have e : shapeParameter a b c d = PreBloch.crossRatio b a c d := by
    induction a using OnePoint.rec <;> induction b using OnePoint.rec <;>
      induction c using OnePoint.rec <;> induction d using OnePoint.rec <;>
      first
      | contradiction
      | simp [shapeParameter, PreBloch.crossRatio, PreBloch.det, PreBloch.coord]
    all_goals rw [← neg_div_neg_eq, neg_sub, neg_sub]
  refine ⟨e, e.trans ?_⟩
  rw [PreBloch.crossRatio, PreBloch.crossRatio, inv_div]

/-! ### The shape parameter: properties -/

/-- Möbius invariance: the orientation preserving isometries of hyperbolic 3-space, acting on
the points at infinity as the Möbius transformations of the matrices of `SL(2, ℂ)`, do not change
the shape parameter. -/
theorem shapeParameter_moebius_invariant (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) {a b c d : OnePoint ℂ}
    (hab : a ≠ b) (hcd : c ≠ d) :
    shapeParameter (Matrix.SpecialLinearGroup.toGL g • a) (Matrix.SpecialLinearGroup.toGL g • b)
      (Matrix.SpecialLinearGroup.toGL g • c) (Matrix.SpecialLinearGroup.toGL g • d) =
      shapeParameter a b c d := by
  have inj : Function.Injective fun x : OnePoint ℂ => Matrix.SpecialLinearGroup.toGL g • x :=
    MulAction.injective _
  rw [shapeParameter_eq_hyperbolic_shapeParameter (inj.ne hab) (inj.ne hcd), shapeParameter_eq_hyperbolic_shapeParameter hab hcd,
    ← Hyperbolic.shapeParameter_smul g ![a, b, c, d]]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Opposite edges carry equal labels: the shape parameter read at the edge from `c` to `d` is
the shape parameter read at the edge from `a` to `b`. -/
theorem shapeParameter_opposite_edge {a b c d : OnePoint ℂ} (hab : a ≠ b) (hcd : c ≠ d) :
    shapeParameter c d a b = shapeParameter a b c d := by
  rw [shapeParameter_eq_hyperbolic_shapeParameter hcd hab, shapeParameter_eq_hyperbolic_shapeParameter hab hcd]
  exact Hyperbolic.shapeParameter_opposite ![a, b, c, d]

/-- The label of an edge does not depend on its direction: the shape parameters read at the edge
from `b` to `a` and at the edge from `a` to `b` are equal. -/
theorem shapeParameter_reverse_edge {a b c d : OnePoint ℂ} (hab : a ≠ b) (hcd : c ≠ d) :
    shapeParameter b a d c = shapeParameter a b c d := by
  rw [shapeParameter_eq_hyperbolic_shapeParameter hab.symm hcd.symm, shapeParameter_eq_hyperbolic_shapeParameter hab hcd]
  simp only [Hyperbolic.shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

/-- With the last two vertices interchanged, which reverses the orientation, the shape parameter
is replaced by its inverse. -/
theorem shapeParameter_swap_eq_inv {a b c d : OnePoint ℂ} (hab : a ≠ b) (hcd : c ≠ d) :
    shapeParameter a b d c = (shapeParameter a b c d)⁻¹ := by
  rw [shapeParameter_eq_hyperbolic_shapeParameter hab hcd.symm, shapeParameter_eq_hyperbolic_shapeParameter hab hcd]
  simp only [Hyperbolic.shapeParameter, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [inv_div]

/-- A negatively oriented tetrahedron has a shape parameter of negative imaginary part: if the
shape parameter of `a`, `b`, `c`, `d` has positive imaginary part, that of `a`, `b`, `d`, `c` has
negative imaginary part. -/
theorem im_shapeParameter_neg_of_orientation_reversed {a b c d : OnePoint ℂ} (hab : a ≠ b) (hcd : c ≠ d)
    (h : 0 < (shapeParameter a b c d).im) : (shapeParameter a b d c).im < 0 := by
  rw [shapeParameter_swap_eq_inv hab hcd, Complex.inv_im]
  have h0 : shapeParameter a b c d ≠ 0 := fun e => by simp [e] at h
  exact div_neg_of_neg_of_pos (neg_lt_zero.2 h) (Complex.normSq_pos.2 h0)

/-- The labels `z₁`, `z₂` of the edges from `a` to `b` and from `a` to `d`, consecutive in
clockwise order around the vertex `a`, satisfy `1 - z₁ + z₁ z₂ = 0`, for four distinct points. -/
theorem one_sub_shapeParameter_add_mul {a b c d : OnePoint ℂ}
    (h : Function.Injective ![a, b, c, d]) :
    1 - shapeParameter a b c d + shapeParameter a b c d * shapeParameter a d b c = 0 := by
  have hab : a ≠ b := h.ne (show (0 : Fin 4) ≠ 1 by decide)
  have hcd : c ≠ d := h.ne (show (2 : Fin 4) ≠ 3 by decide)
  have had : a ≠ d := h.ne (show (0 : Fin 4) ≠ 3 by decide)
  have hbc : b ≠ c := h.ne (show (1 : Fin 4) ≠ 2 by decide)
  rw [shapeParameter_eq_hyperbolic_shapeParameter hab hcd, shapeParameter_eq_hyperbolic_shapeParameter had hbc]
  exact Hyperbolic.one_sub_shapeParameter_add ![a, b, c, d] h

/-- The labels of the three edges at the vertex `a`, in clockwise order, have the product `-1`,
for four distinct points. -/
theorem shapeParameter_mul_mul_eq_neg_one {a b c d : OnePoint ℂ}
    (h : Function.Injective ![a, b, c, d]) :
    shapeParameter a b c d * shapeParameter a d b c * shapeParameter a c d b = -1 := by
  have hab : a ≠ b := h.ne (show (0 : Fin 4) ≠ 1 by decide)
  have hcd : c ≠ d := h.ne (show (2 : Fin 4) ≠ 3 by decide)
  have had : a ≠ d := h.ne (show (0 : Fin 4) ≠ 3 by decide)
  have hbc : b ≠ c := h.ne (show (1 : Fin 4) ≠ 2 by decide)
  have hac : a ≠ c := h.ne (show (0 : Fin 4) ≠ 2 by decide)
  have hdb : d ≠ b := h.ne (show (3 : Fin 4) ≠ 1 by decide)
  rw [shapeParameter_eq_hyperbolic_shapeParameter hab hcd, shapeParameter_eq_hyperbolic_shapeParameter had hbc,
    shapeParameter_eq_hyperbolic_shapeParameter hac hdb]
  exact Hyperbolic.shapeParameter_mul_mul ![a, b, c, d] h

/-- The three labels of a positively oriented tetrahedron have positive imaginary part: if the
label of the edge from `a` to `b` does, so do the labels of the edges from `a` to `d` and from
`a` to `c`. -/
theorem im_shapeParameter_pos_at_every_edge {a b c d : OnePoint ℂ}
    (h : Function.Injective ![a, b, c, d]) (hz : 0 < (shapeParameter a b c d).im) :
    0 < (shapeParameter a d b c).im ∧ 0 < (shapeParameter a c d b).im := by
  have h1 := one_sub_shapeParameter_add_mul h
  have h2 := shapeParameter_mul_mul_eq_neg_one h
  have hz0 : shapeParameter a b c d ≠ 0 := fun e => by simp [e] at hz
  have hz1 : 1 - shapeParameter a b c d ≠ 0 := fun e => by
    have := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.one_im, Complex.zero_im] at this
    linarith
  have e2 : shapeParameter a d b c = 1 - (shapeParameter a b c d)⁻¹ := by
    field_simp
    linear_combination h1
  have e3 : shapeParameter a c d b = (1 - shapeParameter a b c d)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    linear_combination (-1 : ℂ) * h2 + shapeParameter a c d b * h1
  constructor
  · rw [e2, Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  · rw [e3, Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz1)

/-- Normal position: a Möbius transformation takes four distinct points at infinity `a`, `b`,
`c`, `d` to `∞`, `0`, `1` and `z`, where `z` is their shape parameter. -/
theorem exists_moebius_normal_position {a b c d : OnePoint ℂ}
    (h : Function.Injective ![a, b, c, d]) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      Matrix.SpecialLinearGroup.toGL g • a = ∞ ∧
      Matrix.SpecialLinearGroup.toGL g • b = ((0 : ℂ) : OnePoint ℂ) ∧
      Matrix.SpecialLinearGroup.toGL g • c = ((1 : ℂ) : OnePoint ℂ) ∧
      Matrix.SpecialLinearGroup.toGL g • d = ((shapeParameter a b c d : ℂ) : OnePoint ℂ) := by
  have hab : a ≠ b := h.ne (show (0 : Fin 4) ≠ 1 by decide)
  have hcd : c ≠ d := h.ne (show (2 : Fin 4) ≠ 3 by decide)
  obtain ⟨g, hg⟩ := Hyperbolic.exists_moebius_eq_infty_zero_one ![a, b, c, d] hab
    (h.ne (show (0 : Fin 4) ≠ 2 by decide)) (h.ne (show (1 : Fin 4) ≠ 2 by decide))
    (h.ne (show (0 : Fin 4) ≠ 3 by decide))
  rw [shapeParameter_eq_hyperbolic_shapeParameter hab hcd]
  exact ⟨g, congrFun hg 0, congrFun hg 1, congrFun hg 2, congrFun hg 3⟩

/-- The dihedral angle: for the vertices `∞`, `v`, `u`, `t`, when the shape parameter has positive
imaginary part its argument is the angle at `v` of the link triangle `v`, `u`, `t`, which is the
dihedral angle of the tetrahedron at the edge from `∞` to `v`. -/
theorem arg_shapeParameter_eq_dihedral_angle {v u t : ℂ} (h : 0 < (shapeParameter ∞ v u t).im) :
    (shapeParameter ∞ v u t).arg = EuclideanGeometry.angle u v t := by
  change 0 < ((t - v) / (u - v)).im at h
  change ((t - v) / (u - v)).arg = _
  have huv : u - v ≠ 0 := fun e => by simp [e] at h
  have htv : t - v ≠ 0 := fun e => by simp [e] at h
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle_comm,
    Complex.angle_eq_abs_arg htv huv]
  exact (abs_of_nonneg (Complex.arg_nonneg_iff.2 h.le)).symm

/-- Values: for `Im z > 0` the dihedral angles of `Δ(z)` at the edges from `∞` to `0` and from
`∞` to `z`, the angles at `0` and at `z` of the triangle `0`, `1`, `z`, are `arg z` and
`arg (1 - 1 / z)`. -/
theorem dihedral_angles_eq_arg_shapeParameter {z : ℂ} (hz : 0 < z.im) :
    EuclideanGeometry.angle (1 : ℂ) 0 z = (shapeParameter ∞ (0 : ℂ) (1 : ℂ) z).arg ∧
      (shapeParameter ∞ (0 : ℂ) (1 : ℂ) z).arg = z.arg ∧
      EuclideanGeometry.angle (0 : ℂ) z 1 = (shapeParameter ∞ z (0 : ℂ) (1 : ℂ)).arg ∧
      (shapeParameter ∞ z (0 : ℂ) (1 : ℂ)).arg = (1 - 1 / z).arg := by
  obtain ⟨e1, e2, -⟩ := shapeParameter_three_labels z
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have e2' : shapeParameter ∞ z (0 : ℂ) (1 : ℂ) = 1 - 1 / z := by
    rw [e2]
    field_simp
  have him : 0 < (shapeParameter ∞ z (0 : ℂ) (1 : ℂ)).im := by
    rw [e2', one_div, Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos hz (Complex.normSq_pos.2 hz0)
  exact ⟨(arg_shapeParameter_eq_dihedral_angle (by rw [e1]; exact hz)).symm, by rw [e1],
    (arg_shapeParameter_eq_dihedral_angle him).symm, by rw [e2']⟩

/-! ### The shape parameter and ideal tetrahedra -/

/-- Four distinct points at infinity span an ideal tetrahedron, that is, do not lie on a circle
or line of the boundary, exactly when their shape parameter is not real. -/
theorem isIdealTetrahedron_idealSimplex_iff_im_shapeParameter {a b c d : OnePoint ℂ}
    (h : Function.Injective ![a, b, c, d]) :
    Hyperbolic.IsIdealTetrahedron (Hyperbolic.idealSimplex ![a, b, c, d]) ↔
      (shapeParameter a b c d).im ≠ 0 := by
  have hab : a ≠ b := h.ne (show (0 : Fin 4) ≠ 1 by decide)
  have hcd : c ≠ d := h.ne (show (2 : Fin 4) ≠ 3 by decide)
  rw [shapeParameter_eq_hyperbolic_shapeParameter hab hcd, Hyperbolic.isIdealTetrahedron_idealSimplex_iff]
  obtain ⟨g, hg⟩ := Hyperbolic.exists_moebius_eq_infty_zero_one ![a, b, c, d] hab
    (h.ne (show (0 : Fin 4) ≠ 2 by decide)) (h.ne (show (1 : Fin 4) ≠ 2 by decide))
    (h.ne (show (0 : Fin 4) ≠ 3 by decide))
  have key : (LinearIndependent ℝ fun i => Hyperbolic.idealPointMatrix
      (![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        ((Hyperbolic.shapeParameter ![a, b, c, d] : ℂ) : OnePoint ℂ)] i)) ↔
      (Hyperbolic.shapeParameter ![a, b, c, d]).im ≠ 0 := by
    rw [Hyperbolic.linearIndependent_idealPointMatrix_infty_iff]
    simp
  rw [← key, ← hg]
  refine ⟨Hyperbolic.linearIndependent_idealPointMatrix_smul g, fun h' => ?_⟩
  have h'' := Hyperbolic.linearIndependent_idealPointMatrix_smul g⁻¹ h'
  simpa only [map_inv, inv_smul_smul] using h''

/-- Normal position of the tetrahedron: the ideal simplex on four distinct points at infinity is
mapped, by the isometry of hyperbolic 3-space of a matrix of `SL(2, ℂ)`, onto the ideal simplex
`Δ(z)` on `∞`, `0`, `1`, `z`, where `z` is the shape parameter. -/
theorem exists_isometry_onto_standard_position {a b c d : OnePoint ℂ}
    (h : Function.Injective ![a, b, c, d]) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      g • Hyperbolic.idealSimplex ![a, b, c, d] =
        Hyperbolic.idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
          ((shapeParameter a b c d : ℂ) : OnePoint ℂ)] := by
  have hab : a ≠ b := h.ne (show (0 : Fin 4) ≠ 1 by decide)
  have hcd : c ≠ d := h.ne (show (2 : Fin 4) ≠ 3 by decide)
  obtain ⟨g, hg⟩ := Hyperbolic.exists_moebius_eq_infty_zero_one ![a, b, c, d] hab
    (h.ne (show (0 : Fin 4) ≠ 2 by decide)) (h.ne (show (1 : Fin 4) ≠ 2 by decide))
    (h.ne (show (0 : Fin 4) ≠ 3 by decide))
  exact ⟨g, by rw [Hyperbolic.smul_idealSimplex, hg, shapeParameter_eq_hyperbolic_shapeParameter hab hcd]⟩

/-- Example: the regular ideal tetrahedron of hyperbolic 3-space, the ideal simplex on `∞` and
the cube roots of unity `1`, `(-1 + √3 i) / 2`, `(-1 - √3 i) / 2`, has the shape parameter
`(1 + √3 i) / 2`. -/
theorem shapeParameter_regularIdealTetrahedron :
    Hyperbolic.idealSimplex ![∞, ((1 : ℂ) : OnePoint ℂ),
        ((⟨-1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ), ((⟨-1 / 2, -(√3 / 2)⟩ : ℂ) : OnePoint ℂ)] =
        Hyperbolic.v3.regularIdealTetrahedron ∧
      shapeParameter ∞ (1 : ℂ) (⟨-1 / 2, √3 / 2⟩ : ℂ) (⟨-1 / 2, -(√3 / 2)⟩ : ℂ) =
        ⟨1 / 2, √3 / 2⟩ := by
  refine ⟨Hyperbolic.idealSimplex_cubeRoots, ?_⟩
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : (⟨-1 / 2, √3 / 2⟩ : ℂ) - 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    norm_num at this
  change ((⟨-1 / 2, -(√3 / 2)⟩ : ℂ) - 1) / ((⟨-1 / 2, √3 / 2⟩ : ℂ) - 1) = _
  rw [div_eq_iff hne]
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.sub_im, Complex.one_im]
    nlinarith
  · simp only [Complex.sub_re, Complex.one_re, Complex.mul_im, Complex.sub_im, Complex.one_im]
    ring

/-- Four points of the real line, which span no tetrahedron, have a real shape parameter. -/
theorem im_shapeParameter_ofReal (a b c d : ℝ) :
    (shapeParameter (a : ℂ) (b : ℂ) (c : ℂ) (d : ℂ)).im = 0 := by
  change (((d : ℂ) - b) * (c - a) / ((d - a) * (c - b))).im = 0
  have e : ((d : ℂ) - b) * (c - a) / ((d - a) * (c - b)) =
      (((d - b) * (c - a) / ((d - a) * (c - b)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [e, Complex.ofReal_im]

/-- The points `∞`, `0`, `1`, `2` of a line have the real shape parameter `2`, and their ideal
simplex is not an ideal tetrahedron. -/
theorem shapeParameter_collinear :
    shapeParameter ∞ (0 : ℂ) (1 : ℂ) (2 : ℂ) = 2 ∧
      ¬ Hyperbolic.IsIdealTetrahedron (Hyperbolic.idealSimplex
        ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ)]) :=
  ⟨(shapeParameter_infty_zero_one 2).1, Hyperbolic.not_isIdealTetrahedron_idealSimplex_line⟩

/-! ### The shape parameter: coinciding vertices -/

/-- The stated default: when two of the four points are `∞` the value is `0`. -/
theorem shapeParameter_default_infty_infty (x y : OnePoint ℂ) :
    shapeParameter ∞ ∞ x y = 0 ∧ shapeParameter ∞ x ∞ y = 0 ∧ shapeParameter ∞ x y ∞ = 0 ∧
      shapeParameter x ∞ ∞ y = 0 ∧ shapeParameter x ∞ y ∞ = 0 ∧ shapeParameter x y ∞ ∞ = 0 := by
  induction x using OnePoint.rec <;> induction y using OnePoint.rec <;>
    simp [shapeParameter]

/-- Coinciding vertices: when the first and the third point coincide the value is `0`, and when
the first two points of the plane coincide, and differ from the other two, the value is `1`. -/
theorem shapeParameter_default_coincident (a b c d : ℂ) (hac : a ≠ c) (had : a ≠ d) :
    shapeParameter a b a d = 0 ∧ shapeParameter a a c d = 1 := by
  constructor
  · change (d - b) * (a - a) / ((d - a) * (a - b)) = 0
    rw [sub_self, mul_zero, zero_div]
  · change (d - a) * (c - a) / ((d - a) * (c - a)) = 1
    exact div_self (mul_ne_zero (sub_ne_zero.2 had.symm) (sub_ne_zero.2 hac.symm))

/-! ### The three edge labels -/

/-- The three labels are the shape parameters read at the edges of `Δ(z)` from `∞` to `0`, to
`1` and to `z`: the invariants of the link triangle at its corners `0`, `1` and `z`. -/
theorem edgeParameters_eq_shapeParameter {z : ℂ} (hz : z ≠ 0) :
    edgeParameters z 0 = shapeParameter ∞ (0 : ℂ) (1 : ℂ) z ∧
      edgeParameters z 1 = shapeParameter ∞ (1 : ℂ) z (0 : ℂ) ∧
      edgeParameters z 2 = shapeParameter ∞ z (0 : ℂ) (1 : ℂ) := by
  obtain ⟨e1, e2, e3⟩ := shapeParameter_three_labels z
  refine ⟨by rw [e1]; rfl, by rw [e3]; rfl, ?_⟩
  rw [e2]
  change 1 - 1 / z = (z - 1) / z
  field_simp

/-- Opposite edges carry equal labels: the three labels are also the shape parameters read at
the edges of `Δ(z)` from `1` to `z`, from `z` to `0` and from `0` to `1`, opposite to the edges
from `∞` to `0`, to `1` and to `z`. -/
theorem edgeParameters_eq_shapeParameter_opposite {z : ℂ} (hz : z ≠ 0) :
    edgeParameters z 0 = shapeParameter (1 : ℂ) z ∞ (0 : ℂ) ∧
      edgeParameters z 1 = shapeParameter z (0 : ℂ) ∞ (1 : ℂ) ∧
      edgeParameters z 2 = shapeParameter (0 : ℂ) (1 : ℂ) ∞ z := by
  refine ⟨?_, ?_, ?_⟩
  · change z = (0 - z) / (0 - 1)
    simp
  · change 1 / (1 - z) = (1 - 0) / (1 - z)
    rw [sub_zero]
  · change 1 - 1 / z = (z - 1) / (z - 0)
    rw [sub_zero]
    field_simp

/-- The three labels of a triangle: for a triangle with vertices `t`, `u`, `v`, whose invariant
at `v` is `z = (t - v) / (u - v)`, the triple at `z` consists of the invariants at `v`, at `u`
and at `t`, each the ratio of the two sides at that corner, taken in the same sense. -/
theorem edgeParameters_triangle {t u v : ℂ} (htu : t ≠ u) (huv : u ≠ v) (htv : t ≠ v) :
    edgeParameters ((t - v) / (u - v)) =
      ![(t - v) / (u - v), (v - u) / (t - u), (u - t) / (v - t)] := by
  have h1 : u - v ≠ 0 := sub_ne_zero.2 huv
  have h2 : t - u ≠ 0 := sub_ne_zero.2 htu
  have h3 : v - t ≠ 0 := sub_ne_zero.2 htv.symm
  have h4 : t - v ≠ 0 := sub_ne_zero.2 htv
  have h5 : u - v - (t - v) ≠ 0 := by
    rw [sub_sub_sub_cancel_right]
    exact sub_ne_zero.2 htu.symm
  funext i
  fin_cases i
  · rfl
  · change 1 / (1 - (t - v) / (u - v)) = (v - u) / (t - u)
    rw [one_sub_div h1, one_div_div, div_eq_div_iff h5 h2]
    ring
  · change 1 - 1 / ((t - v) / (u - v)) = (u - t) / (v - t)
    rw [one_div_div, one_sub_div h4, div_eq_div_iff h4 h3]
    ring

/-- Value: the labels of `Δ(2 i)` are `2 i`, `(1 + 2 i) / 5` and `1 + i / 2`. -/
theorem edgeParameters_two_I :
    edgeParameters (2 * Complex.I) =
      ![2 * Complex.I, (1 + 2 * Complex.I) / 5, 1 + Complex.I / 2] := by
  have h : (1 : ℂ) - 2 * Complex.I ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp at this
  funext i
  fin_cases i
  · rfl
  · change 1 / (1 - 2 * Complex.I) = (1 + 2 * Complex.I) / 5
    rw [div_eq_div_iff h (by norm_num)]
    linear_combination (4 : ℂ) * Complex.I_mul_I
  · change 1 - 1 / (2 * Complex.I) = 1 + Complex.I / 2
    have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
    have e : 1 / (2 * Complex.I) = -Complex.I / 2 := by
      rw [div_eq_div_iff h2 two_ne_zero]
      linear_combination (2 : ℂ) * Complex.I_mul_I
    rw [e]
    ring

/-- Example: the regular ideal tetrahedron `Δ(z)`, `z = (1 + √3 i) / 2`, has its three labels
equal to `z`. -/
theorem edgeParameters_regular_tetrahedron :
    edgeParameters (⟨1 / 2, √3 / 2⟩ : ℂ) =
      ![⟨1 / 2, √3 / 2⟩, ⟨1 / 2, √3 / 2⟩, ⟨1 / 2, √3 / 2⟩] := by
  obtain ⟨-, e2, e3⟩ := shapeParameter_regular_tetrahedron
  have hz : (⟨1 / 2, √3 / 2⟩ : ℂ) ≠ 0 := fun e => by
    have := congrArg Complex.re e
    norm_num at this
  obtain ⟨-, f1, f2⟩ := edgeParameters_eq_shapeParameter hz
  funext i
  fin_cases i
  · rfl
  · exact f1.trans e3
  · exact f2.trans e2

/-- The product of the three labels is `-1`. -/
theorem edgeParameters_mul_mul_eq_neg_one {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    edgeParameters z 0 * edgeParameters z 2 * edgeParameters z 1 = -1 := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
  change z * (1 - 1 / z) * (1 / (1 - z)) = -1
  field_simp
  ring

/-- Any one of the labels determines the others: the label `z₂` which follows a label `z₁` in
the clockwise order of the corners `0`, `z`, `1` of the link triangle, that is in the order of
the indices `0`, `2`, `1`, satisfies `1 - z₁ + z₁ z₂ = 0`. -/
theorem one_sub_edgeParameters_add_mul {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    1 - edgeParameters z 0 + edgeParameters z 0 * edgeParameters z 2 = 0 ∧
      1 - edgeParameters z 2 + edgeParameters z 2 * edgeParameters z 1 = 0 ∧
      1 - edgeParameters z 1 + edgeParameters z 1 * edgeParameters z 0 = 0 := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
  refine ⟨?_, ?_, ?_⟩
  · change 1 - z + z * (1 - 1 / z) = 0
    field_simp
    ring
  · change 1 - (1 - 1 / z) + (1 - 1 / z) * (1 / (1 - z)) = 0
    field_simp
    ring
  · change 1 - 1 / (1 - z) + 1 / (1 - z) * z = 0
    field_simp
    ring

/-- Starting from another corner: the label at the corner `z`, taken for shape parameter, has
the same three labels, in the order that starts from it. -/
theorem edgeParameters_edgeParameters {z : ℂ} (h0 : z ≠ 0) (h1 : z ≠ 1) :
    edgeParameters (edgeParameters z 2) =
      ![edgeParameters z 2, edgeParameters z 0, edgeParameters z 1] := by
  have h : 1 - z ≠ 0 := sub_ne_zero.2 h1.symm
  have h' : z - 1 ≠ 0 := sub_ne_zero.2 h1
  funext i
  fin_cases i
  · rfl
  · change 1 / (1 - (1 - 1 / z)) = z
    rw [sub_sub_cancel, one_div_one_div]
  · change 1 - 1 / (1 - 1 / z) = 1 / (1 - z)
    field_simp
    ring

/-- The source's domain: the three labels have positive imaginary part exactly when `z` has, that
is, for the positively oriented tetrahedra. -/
theorem im_edgeParameters_pos_iff (z : ℂ) (j : Fin 3) :
    0 < (edgeParameters z j).im ↔ 0 < z.im := by
  fin_cases j
  · rfl
  · change 0 < (1 / (1 - z)).im ↔ 0 < z.im
    rw [one_div, Complex.inv_im, Complex.sub_im, Complex.one_im, zero_sub, neg_neg]
    constructor
    · intro h
      by_contra hz
      exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hz)
        (Complex.normSq_nonneg _)))
    · intro h
      have h1 : 1 - z ≠ 0 := fun e => by
        have := congrArg Complex.im e
        simp only [Complex.sub_im, Complex.one_im, Complex.zero_im] at this
        linarith
      exact div_pos h (Complex.normSq_pos.2 h1)
  · change 0 < (1 - 1 / z).im ↔ 0 < z.im
    rw [one_div, Complex.sub_im, Complex.one_im, Complex.inv_im, zero_sub, neg_div, neg_neg]
    constructor
    · intro h
      by_contra hz
      exact absurd h (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hz)
        (Complex.normSq_nonneg _)))
    · intro h
      have h0 : z ≠ 0 := fun e => by simp [e] at h
      exact div_pos h (Complex.normSq_pos.2 h0)

/-- The dihedral angles: for `Im z > 0` the arguments of the three labels are the angles of the
triangle `0`, `1`, `z` at its corners `0`, `1` and `z`, the dihedral angles of `Δ(z)` at the
edges from `∞`; the angle at the corner `z` is `arg (1 - 1 / z)`. -/
theorem arg_edgeParameters_eq_angle {z : ℂ} (hz : 0 < z.im) :
    (edgeParameters z 0).arg = EuclideanGeometry.angle (1 : ℂ) 0 z ∧
      (edgeParameters z 1).arg = EuclideanGeometry.angle z (1 : ℂ) 0 ∧
      (edgeParameters z 2).arg = EuclideanGeometry.angle (0 : ℂ) z 1 ∧
      (edgeParameters z 2).arg = (1 - 1 / z).arg := by
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  obtain ⟨f0, f1, f2⟩ := edgeParameters_eq_shapeParameter hz0
  have p0 := (im_edgeParameters_pos_iff z 0).2 hz
  have p1 := (im_edgeParameters_pos_iff z 1).2 hz
  have p2 := (im_edgeParameters_pos_iff z 2).2 hz
  rw [f0] at p0
  rw [f1] at p1
  rw [f2] at p2
  exact ⟨by rw [f0, arg_shapeParameter_eq_dihedral_angle p0], by rw [f1, arg_shapeParameter_eq_dihedral_angle p1],
    by rw [f2, arg_shapeParameter_eq_dihedral_angle p2], rfl⟩

/-- For `Im z > 0` the arguments of the three labels, the three dihedral angles of `Δ(z)` at the
edges from `∞`, add up to `π`. -/
theorem arg_edgeParameters_sum {z : ℂ} (hz : 0 < z.im) :
    (edgeParameters z 0).arg + (edgeParameters z 1).arg + (edgeParameters z 2).arg = π := by
  obtain ⟨a0, a1, a2, -⟩ := arg_edgeParameters_eq_angle hz
  rw [a0, a1, a2, add_right_comm]
  exact EuclideanGeometry.angle_add_angle_add_angle_eq_pi z (zero_ne_one' ℂ)

/-- The stated defaults: for `z = 0` and `z = 1`, where there is no triangle, the triples are
`(0, 1, 1)` and `(1, 0, 0)`. -/
theorem edgeParameters_default_zero_one :
    edgeParameters 0 = ![0, 1, 1] ∧ edgeParameters 1 = ![1, 0, 0] := by
  constructor <;> funext i <;> fin_cases i <;> simp [edgeParameters]

/-- Example: the dihedral angles of the regular ideal tetrahedron are all `π / 3`. -/
theorem arg_edgeParameters_regular_tetrahedron (j : Fin 3) :
    (edgeParameters (⟨1 / 2, √3 / 2⟩ : ℂ) j).arg = π / 3 := by
  have e : (⟨1 / 2, √3 / 2⟩ : ℂ) =
      Complex.cos ((π / 3 : ℝ) : ℂ) + Complex.sin ((π / 3 : ℝ) : ℂ) * Complex.I := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
    apply Complex.ext <;> simp
  have h : (⟨1 / 2, √3 / 2⟩ : ℂ).arg = π / 3 := by
    rw [e]
    exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [edgeParameters_regular_tetrahedron]
  fin_cases j <;> exact h

/-- Example: the complement of the figure-eight knot is glued from the two tetrahedra `Δ(z)`,
`Δ(w)`, and its complete structure has `z = w = (1 + √3 i) / 2`.  Around the first edge of the
glued complex the three labels occur with the exponents `2`, `0`, `1` in each tetrahedron, around
the second with the exponents `0`, `2`, `1`; at `z = w = (1 + √3 i) / 2` the product of the labels
around each edge is `1` and the dihedral angles around it add up to `2 π`. -/
theorem edgeParameters_figureEight_complete (c : Fin 2) :
    ∏ _k : Fin 2, ∏ j : Fin 3, edgeParameters (⟨1 / 2, √3 / 2⟩ : ℂ) j ^
        ((![![2, 0, 1], ![0, 2, 1]] : Fin 2 → Fin 3 → ℕ) c j) = 1 ∧
      ∑ _k : Fin 2, ∑ j : Fin 3, ((![![2, 0, 1], ![0, 2, 1]] : Fin 2 → Fin 3 → ℕ) c j : ℝ) *
        (edgeParameters (⟨1 / 2, √3 / 2⟩ : ℂ) j).arg = 2 * π := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have sq : (⟨1 / 2, √3 / 2⟩ : ℂ) * ⟨1 / 2, √3 / 2⟩ = ⟨1 / 2, √3 / 2⟩ - 1 := by
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.sub_re, Complex.one_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.sub_im, Complex.one_im]
      ring
  have key : (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 3 = -1 := by
    linear_combination ((⟨1 / 2, √3 / 2⟩ : ℂ) + 1) * sq
  have hω : ∀ j : Fin 3, edgeParameters (⟨1 / 2, √3 / 2⟩ : ℂ) j = ⟨1 / 2, √3 / 2⟩ := by
    intro j
    rw [edgeParameters_regular_tetrahedron]
    fin_cases j <;> rfl
  have hprod : ∏ j : Fin 3, edgeParameters (⟨1 / 2, √3 / 2⟩ : ℂ) j ^
      ((![![2, 0, 1], ![0, 2, 1]] : Fin 2 → Fin 3 → ℕ) c j) = -1 := by
    simp only [hω, Fin.prod_univ_three]
    fin_cases c
    · change (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 2 * (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 0 * (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 1 = -1
      rw [pow_zero, mul_one, pow_one, ← pow_succ]
      exact key
    · change (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 0 * (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 2 * (⟨1 / 2, √3 / 2⟩ : ℂ) ^ 1 = -1
      rw [pow_zero, one_mul, pow_one, ← pow_succ]
      exact key
  have hsum : ∑ j : Fin 3, ((![![2, 0, 1], ![0, 2, 1]] : Fin 2 → Fin 3 → ℕ) c j : ℝ) *
      (edgeParameters (⟨1 / 2, √3 / 2⟩ : ℂ) j).arg = π := by
    simp only [arg_edgeParameters_regular_tetrahedron, Fin.sum_univ_three]
    fin_cases c
    · change ((2 : ℕ) : ℝ) * (π / 3) + ((0 : ℕ) : ℝ) * (π / 3) + ((1 : ℕ) : ℝ) * (π / 3) = π
      push_cast
      ring
    · change ((0 : ℕ) : ℝ) * (π / 3) + ((2 : ℕ) : ℝ) * (π / 3) + ((1 : ℕ) : ℝ) * (π / 3) = π
      push_cast
      ring
  constructor
  · rw [Fin.prod_univ_two, hprod]
    norm_num
  · rw [Fin.sum_univ_two, hsum]
    ring

end UpperHalfSpace.ShapeSanity
