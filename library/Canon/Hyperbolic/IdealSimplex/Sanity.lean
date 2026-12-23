/-
Tests for ideal hyperbolic tetrahedra.
-/
import Canon.Hyperbolic.IdealSimplex
import Canon.Hyperbolic.IdealTetrahedron
import Canon.Geometry.Hyperbolic.IdealTetrahedron
import Canon.Lemmas.Hyperbolic.IdealSimplex
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Mathlib.Analysis.Complex.Angle
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Tests for ideal hyperbolic tetrahedra

* Normal position: the ideal simplex with one vertex at `∞` is the region over the closed
  triangle of the other three vertices, between three vertical planes, and on or above the
  hemisphere through them, centred on the boundary plane.
* Example: the regular ideal tetrahedron `Hyperbolic.v3.regularIdealTetrahedron`, with vertices
  `∞` and the cube roots of unity, is the ideal simplex on these vertices and is an ideal
  tetrahedron.
* `Δ(α, β, γ)` is an ideal tetrahedron, it projects onto the triangle `0`, `1`,
  `(sin β / sin γ) e^{iα}`, and this triangle has the angles `α`, `β`, `γ`; it is the region over
  this triangle and on or above the hemisphere of radius `1 / (2 sin γ)` through its vertices.
* Isometries: the image of an ideal tetrahedron under a Möbius transformation is an ideal
  tetrahedron; every ideal tetrahedron can be moved to one with a vertex at `∞`; similar
  triangles give congruent tetrahedra, and `Δ(α, β, γ)` is congruent to `Δ(β, γ, α)`.
* The order of the vertices does not matter.
* Not examples: neither the empty set nor the whole space is an ideal tetrahedron; four points
  on a line do not have linearly independent null matrices, and the flat ideal quadrilateral
  which they span is not an ideal tetrahedron: an ideal simplex is an ideal tetrahedron exactly
  when its vertices are in general position; points below the hemisphere or off the triangle are
  not in the tetrahedron.
* The Hermitian matrices: those of points have determinant one, those of points at infinity
  determinant zero, and Möbius transformations act on them by congruence.
* The same notions for the upper half-space `_root_.UpperHalfSpace` of triples of reals:
  `Hyperbolic.ofTriple` carries `UpperHalfSpace.idealSimplex`,
  `UpperHalfSpace.idealTetrahedronOfAngles` and the sets of `UpperHalfSpace.IdealTetrahedron` to
  the notions of this file.
-/

namespace Hyperbolic

open ComplexConjugate

open scoped OnePoint Pointwise

/-! ### Normal position -/

/-- Normal position: if the points `a`, `b`, `c` of the boundary plane lie on the circle of centre
`m` and radius `R`, then the ideal simplex with vertices `∞`, `a`, `b`, `c` is the set of the
points `(z, t)` with `z` in the closed triangle `a`, `b`, `c`, that is between the three vertical
planes over its sides, on or above the hemisphere of centre `m` and radius `R`. -/
theorem mem_idealSimplex_infty_iff_hemisphere {a b c m : ℂ} {R : ℝ}
    (ha : Complex.normSq (a - m) = R ^ 2) (hb : Complex.normSq (b - m) = R ^ 2)
    (hc : Complex.normSq (c - m) = R ^ 2) (p : UpperHalfSpace) :
    p ∈ idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] ↔
      p.z ∈ convexHull ℝ {a, b, c} ∧ R ^ 2 ≤ Complex.normSq (p.z - m) + p.t ^ 2 :=
  mem_idealSimplex_infty_iff_of_circumcenter ha hb hc p

/-- The point `((1 + i) / 2, 1)`, over the midpoint of the hypotenuse of the triangle `0`, `1`,
`i` and above the hemisphere of radius `1 / √2` through its vertices, lies in the ideal simplex
with vertices `∞`, `0`, `1`, `i`. -/
theorem mk_mem_idealSimplex_I :
    UpperHalfSpace.mk ((1 + Complex.I) / 2) 1 one_pos ∈
      idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        (Complex.I : OnePoint ℂ)] := by
  rw [mem_idealSimplex_infty_iff]
  refine ⟨![0, 1 / 2, 1 / 2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [UpperHalfSpace.mk_z]
    ring
  · simp [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t]
    norm_num [Complex.normSq_apply]

/-- The point `((1 + i) / 2, 1 / 2)` lies below the hemisphere through `0`, `1`, `i`, of radius
`1 / √2`: it is not in the ideal simplex with vertices `∞`, `0`, `1`, `i`. -/
theorem mk_notMem_idealSimplex_I :
    UpperHalfSpace.mk ((1 + Complex.I) / 2) (1 / 2) (by norm_num) ∉
      idealSimplex ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ),
        (Complex.I : OnePoint ℂ)] := by
  rw [mem_idealSimplex_infty_iff_of_circumcenter (m := (1 + Complex.I) / 2) (R := √(1 / 2))]
  · rintro ⟨-, h⟩
    rw [Real.sq_sqrt (by norm_num)] at h
    simp [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t] at h
    norm_num at h
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num [Complex.normSq_apply]
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num [Complex.normSq_apply]
  · rw [Real.sq_sqrt (by norm_num)]
    norm_num [Complex.normSq_apply]

/-- The Hermitian matrix of a point of the upper half-space has determinant one: the point lies
on the hyperboloid `det = 1`. -/
theorem det_herm (p : UpperHalfSpace) : (HalfSpaceAux.herm p.z p.t).det = 1 := by
  have ht : (p.t : ℂ) ≠ 0 := by exact_mod_cast p.t_pos.ne'
  rw [HalfSpaceAux.herm, Matrix.det_fin_two_of]
  push_cast
  rw [← Complex.mul_conj]
  field_simp
  ring

/-- The Poincaré extension of a matrix `g` of `SL(2, ℂ)` acts on Hermitian matrices of points by
the congruence `H ↦ g H g*`, a linear map which preserves the hyperboloid and the light cone. -/
theorem herm_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : UpperHalfSpace) :
    HalfSpaceAux.herm (g • p).z (g • p).t =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * HalfSpaceAux.herm p.z p.t *
        (g : Matrix (Fin 2) (Fin 2) ℂ).conjTranspose :=
  herm_smul_point g p

/-- The null matrix of a point at infinity is Hermitian of determinant zero: it lies on the
light cone. -/
theorem det_idealPointMatrix (x : OnePoint ℂ) : (idealPointMatrix x).det = 0 := by
  induction x using OnePoint.rec with
  | infty => simp [Matrix.det_fin_two_of]
  | coe z =>
    rw [idealPointMatrix_coe, Matrix.det_fin_two_of, ← Complex.mul_conj]
    ring

/-- With one vertex at `∞`, the condition on the vertices of an ideal tetrahedron says that the
other three vertices `a`, `b`, `c` are not on a line: the triangle is not degenerate. -/
theorem linearIndependent_idealPointMatrix_infty_iff_not_collinear {a b c : ℂ} :
    (LinearIndependent ℝ fun i => idealPointMatrix
      (![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] i)) ↔
      ((b - a) * conj (c - a)).im ≠ 0 :=
  linearIndependent_idealPointMatrix_infty_iff

/-- The condition on the vertices of an ideal tetrahedron is invariant under Möbius
transformations. -/
theorem linearIndependent_idealPointMatrix_moebius (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {v : Fin 4 → OnePoint ℂ} (h : LinearIndependent ℝ fun i => idealPointMatrix (v i)) :
    LinearIndependent ℝ fun i =>
      idealPointMatrix (Matrix.SpecialLinearGroup.toGL g • v i) :=
  linearIndependent_idealPointMatrix_smul g h

/-- The order in which the vertices of an ideal simplex are listed does not matter. -/
theorem idealSimplex_comp_perm (v : Fin 4 → OnePoint ℂ) (σ : Equiv.Perm (Fin 4)) :
    idealSimplex (v ∘ σ) = idealSimplex v :=
  idealSimplex_comp_equiv v σ

/-! ### The regular ideal tetrahedron -/

/-- The ideal simplex with vertices `∞` and the three cube roots of unity `1`,
`(-1 + √3 i) / 2`, `(-1 - √3 i) / 2` is the regular ideal tetrahedron
`Hyperbolic.v3.regularIdealTetrahedron`, the region over the triangle of the cube roots of unity
and on or above the unit hemisphere. -/
theorem idealSimplex_cubeRoots :
    idealSimplex ![∞, ((1 : ℂ) : OnePoint ℂ), ((⟨-1 / 2, √3 / 2⟩ : ℂ) : OnePoint ℂ),
      ((⟨-1 / 2, -(√3 / 2)⟩ : ℂ) : OnePoint ℂ)] = v3.regularIdealTetrahedron := by
  have h3 := TetrahedronAux.sqrt_three_sq
  have hω : (⟨-1 / 2, √3 / 2⟩ : ℂ) ^ 3 = 1 := by
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
      nlinarith
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
      linear_combination (-(√3) / 8) * h3
  have hω' : (⟨-1 / 2, -(√3 / 2)⟩ : ℂ) ^ 3 = 1 := by
    apply Complex.ext
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_re]
      nlinarith
    · simp only [pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.one_im]
      linear_combination (√3 / 8) * h3
  ext p
  rw [mem_idealSimplex_infty_iff_of_circumcenter (m := 0) (R := 1) (by simp)
    (by simp only [sub_zero, Complex.normSq_mk]; nlinarith)
    (by simp only [sub_zero, Complex.normSq_mk]; nlinarith)]
  change _ ↔ p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧ 1 ≤ Complex.normSq p.z + p.t ^ 2
  rw [sub_zero, one_pow]
  refine and_congr_left fun _ => ⟨fun h => convexHull_mono ?_ h, fun h => ?_⟩
  · rintro z (rfl | rfl | rfl)
    · simp
    · exact hω
    · exact hω'
  · rw [TetrahedronAux.convexHull_cubeRoots] at h
    obtain ⟨h1, h2, h3'⟩ := h
    rw [mem_convexHull_triple_iff]
    refine ⟨![(1 + 2 * p.z.re) / 3, (1 - p.z.re + √3 * p.z.im) / 3,
      (1 - p.z.re - √3 * p.z.im) / 3], ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith
      · simp only [Fin.reduceFinMk, Matrix.cons_val]
        linarith
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · apply Complex.ext
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.add_re,
          Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im]
        ring
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.add_im,
          Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im]
        have : √3 * (√3 * p.z.im) = 3 * p.z.im := by rw [← mul_assoc, ← sq, h3]
        linarith

/-- Example: the regular ideal tetrahedron, with vertices `∞` and the cube roots of unity, is an
ideal tetrahedron. -/
theorem isIdealTetrahedron_regularIdealTetrahedron :
    IsIdealTetrahedron v3.regularIdealTetrahedron := by
  refine ⟨_, linearIndependent_idealPointMatrix_infty ?_, idealSimplex_cubeRoots.symm⟩
  have h3 : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  intro h
  nlinarith

/-! ### The tetrahedron `Δ(α, β, γ)` -/

/-- The third vertex of the triangle of `Δ(α, β, γ)` lies in the upper half-plane. -/
theorem angleVertex_im_pos {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) : 0 < (angleVertex α β γ).im := by
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  rw [angleVertex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.I_re, Complex.I_im]
  have : 0 < Real.sin β / Real.sin γ * Real.sin α := by positivity
  linarith

/-- For positive `α`, `β`, `γ` of sum `π`, the set `Δ(α, β, γ)` is an ideal tetrahedron. -/
theorem isIdealTetrahedron_idealTetrahedronOfAngles {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (h : α + β + γ = Real.pi) :
    IsIdealTetrahedron (idealTetrahedronOfAngles α β γ) := by
  refine ⟨_, linearIndependent_idealPointMatrix_infty ?_, rfl⟩
  have := angleVertex_im_pos hα hβ hγ h
  simp only [sub_zero, one_mul, Complex.conj_im]
  linarith

/-- Seen from above, `Δ(α, β, γ)` projects vertically onto the closed triangle with vertices `0`,
`1` and `(sin β / sin γ) e^{iα}` of the boundary plane. -/
theorem image_z_idealTetrahedronOfAngles (α β γ : ℝ) :
    UpperHalfSpace.z '' idealTetrahedronOfAngles α β γ =
      convexHull ℝ {0, 1, angleVertex α β γ} := by
  ext x
  rw [mem_convexHull_triple_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨w, hw, hw1, hz, -⟩ := (mem_idealSimplex_infty_iff _ _ _ p).1 hp
    exact ⟨w, hw, hw1, hz⟩
  · rintro ⟨w, hw, hw1, hz⟩
    have hs : 0 ≤ w 0 * Complex.normSq 0 + w 1 * Complex.normSq 1 +
        w 2 * Complex.normSq (angleVertex α β γ) := by
      have := Complex.normSq_nonneg (angleVertex α β γ)
      have := hw 0
      have := hw 1
      have := hw 2
      simp only [map_zero, map_one]
      positivity
    set S := w 0 * Complex.normSq 0 + w 1 * Complex.normSq 1 +
        w 2 * Complex.normSq (angleVertex α β γ) with hS
    refine ⟨UpperHalfSpace.mk x (S + 1) (by linarith), ?_, rfl⟩
    refine (mem_idealSimplex_infty_iff _ _ _ _).2 ⟨w, hw, hw1, hz, ?_⟩
    rw [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t, ← hS]
    nlinarith [Complex.normSq_nonneg x]

/-- The triangle `0`, `1`, `(sin β / sin γ) e^{iα}` has the angle `α` at the vertex `0`. -/
theorem angle_angleVertex_zero {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) :
    EuclideanGeometry.angle (1 : ℂ) 0 (angleVertex α β γ) = α := by
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have hz : angleVertex α β γ ≠ 0 := fun e => by
    have := angleVertex_im_pos hα hβ hγ h
    rw [e] at this
    simp at this
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, sub_zero, sub_zero,
    InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hz one_ne_zero, div_one,
    angleVertex, Complex.exp_mul_I,
    Complex.arg_mul_cos_add_sin_mul_I (div_pos hsβ hsγ) ⟨by linarith, by linarith⟩,
    abs_of_pos hα]

/-- The triangle `0`, `1`, `(sin β / sin γ) e^{iα}` has the angle `β` at the vertex `1`. -/
theorem angle_angleVertex_one {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) :
    EuclideanGeometry.angle (0 : ℂ) 1 (angleVertex α β γ) = β := by
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have e := one_sub_angleVertex h hsγ.ne'
  have e' : (1 - angleVertex α β γ) = ((Real.sin α / Real.sin γ : ℝ) : ℂ) *
      (Complex.cos ((-β : ℝ) : ℂ) + Complex.sin ((-β : ℝ) : ℂ) * Complex.I) := by
    rw [e, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I]
  have hne : angleVertex α β γ - 1 ≠ 0 := fun e0 => by
    have h1 : (1 - angleVertex α β γ) = 0 := by rw [← neg_sub, e0, neg_zero]
    rw [e] at h1
    exact mul_ne_zero (by exact_mod_cast (div_pos hsα hsγ).ne') (Complex.exp_ne_zero _) h1
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, zero_sub,
    InnerProductGeometry.angle_comm, Complex.angle_eq_abs_arg hne (neg_ne_zero.2 one_ne_zero),
    div_neg, div_one, neg_sub, e',
    Complex.arg_mul_cos_add_sin_mul_I (div_pos hsα hsγ) ⟨by linarith, by linarith⟩,
    abs_neg, abs_of_pos hβ]

/-- The triangle `0`, `1`, `(sin β / sin γ) e^{iα}` has the angle `γ` at its third vertex. -/
theorem angle_angleVertex_self {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (h : α + β + γ = Real.pi) :
    EuclideanGeometry.angle (0 : ℂ) (angleVertex α β γ) 1 = γ := by
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith)
  have hsβ : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ (by linarith)
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ (by linarith)
  have e := one_sub_angleVertex h hsγ.ne'
  have hz : angleVertex α β γ ≠ 0 := fun e => by
    have := angleVertex_im_pos hα hβ hγ h
    rw [e] at this
    simp at this
  have hne : 1 - angleVertex α β γ ≠ 0 := by
    rw [e]
    exact mul_ne_zero (by exact_mod_cast (div_pos hsα hsγ).ne') (Complex.exp_ne_zero _)
  have hexp : Complex.exp (γ * Complex.I) * Complex.exp (α * Complex.I) =
      -Complex.exp (-(β * Complex.I)) := by
    have hγ' : (γ : ℂ) = Real.pi - α - β := by
      have : γ = Real.pi - α - β := by linarith
      exact_mod_cast this
    rw [← Complex.exp_add, show (γ : ℂ) * Complex.I + α * Complex.I =
      Real.pi * Complex.I + -(β * Complex.I) by rw [hγ']; ring, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  have key : (1 - angleVertex α β γ) / (0 - angleVertex α β γ) =
      ((Real.sin α / Real.sin β : ℝ) : ℂ) *
        (Complex.cos (γ : ℂ) + Complex.sin (γ : ℂ) * Complex.I) := by
    have hr : ((Real.sin α / Real.sin β : ℝ) : ℂ) * ((Real.sin β / Real.sin γ : ℝ) : ℂ) =
        ((Real.sin α / Real.sin γ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      field_simp
    rw [← Complex.exp_mul_I, div_eq_iff (by simpa using hz), e, zero_sub, angleVertex]
    linear_combination (Complex.exp (γ * Complex.I) * Complex.exp (α * Complex.I)) * hr +
      ((Real.sin α / Real.sin γ : ℝ) : ℂ) * hexp
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, InnerProductGeometry.angle_comm,
    Complex.angle_eq_abs_arg hne (by simpa using hz), key,
    Complex.arg_mul_cos_add_sin_mul_I (div_pos hsα hsβ) ⟨by linarith, by linarith⟩,
    abs_of_pos hγ]

/-- The description of `Δ(α, β, γ)` by its angles: seen from above, it is a closed triangle of
the boundary plane with vertices `0`, `1` and a third point `w`, and this triangle has the
angle `α` at `0`, the angle `β` at `1` and the angle `γ` at `w`. -/
theorem exists_image_z_idealTetrahedronOfAngles_eq {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hγ : 0 < γ) (h : α + β + γ = Real.pi) :
    ∃ w : ℂ, UpperHalfSpace.z '' idealTetrahedronOfAngles α β γ = convexHull ℝ {0, 1, w} ∧
      EuclideanGeometry.angle (1 : ℂ) 0 w = α ∧ EuclideanGeometry.angle (0 : ℂ) 1 w = β ∧
      EuclideanGeometry.angle (0 : ℂ) w 1 = γ :=
  ⟨angleVertex α β γ, image_z_idealTetrahedronOfAngles α β γ,
    angle_angleVertex_zero hα hβ hγ h, angle_angleVertex_one hα hβ hγ h,
    angle_angleVertex_self hα hβ hγ h⟩

/-- The description of `Δ(α, β, γ)` in the upper half-space: it is the set of the points `(z, t)`
with `z` in the closed triangle `0`, `1`, `(sin β / sin γ) e^{iα}`, that is between the three
vertical planes over its sides, on or above the hemisphere through the three vertices: its
radius is the circumradius `1 / (2 sin γ)` of the triangle, by the law of sines for the side from
`0` to `1`, and its centre is the circumcentre `1 / 2 + (cos γ / (2 sin γ)) i`. -/
theorem mem_idealTetrahedronOfAngles_iff {α β γ : ℝ} (h : α + β + γ = Real.pi)
    (hγ : Real.sin γ ≠ 0) (p : UpperHalfSpace) :
    p ∈ idealTetrahedronOfAngles α β γ ↔
      p.z ∈ convexHull ℝ {0, 1, angleVertex α β γ} ∧
        (1 / (2 * Real.sin γ)) ^ 2 ≤ Complex.normSq
          (p.z - (1 / 2 + (Real.cos γ / (2 * Real.sin γ) : ℝ) * Complex.I)) + p.t ^ 2 := by
  have hs : Real.sin β = Real.sin α * Real.cos γ + Real.cos α * Real.sin γ := by
    rw [← Real.sin_add, show β = Real.pi - (α + γ) by linarith, Real.sin_pi_sub]
  have h1 := Real.sin_sq_add_cos_sq γ
  have hw : angleVertex α β γ = ((Real.sin β / Real.sin γ * Real.cos α : ℝ) : ℂ) +
      ((Real.sin β / Real.sin γ * Real.sin α : ℝ) : ℂ) * Complex.I := by
    rw [angleVertex, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  refine mem_idealSimplex_infty_iff_hemisphere ?_ ?_ ?_ p
  · rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.zero_re, Complex.zero_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    field_simp
    nlinarith
  · rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    field_simp
    nlinarith
  · rw [hw, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_ofNat_re,
      Complex.div_ofNat_im]
    have h2 := Real.sin_sq_add_cos_sq α
    rw [hs]
    simp only [mul_zero, sub_zero, add_zero, mul_one]
    field_simp
    linear_combination (4 * (Real.sin α * Real.cos γ + Real.cos α * Real.sin γ) ^ 2) * h2 + h1

/-- Value: for the angles `π / 2`, `π / 3`, `π / 6` the third vertex of the triangle is `√3 i`:
the triangle `0`, `1`, `√3 i` has a right angle at `0` and the angle `π / 3` at `1`. -/
theorem angleVertex_pi_div_two_pi_div_three :
    angleVertex (Real.pi / 2) (Real.pi / 3) (Real.pi / 6) = √3 * Complex.I := by
  rw [angleVertex, Real.sin_pi_div_three, Real.sin_pi_div_six, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  push_cast
  ring

/-- The point `(√3 i / 2, 2)`, over the midpoint of the side from `0` to `√3 i` and above the
unit hemisphere centred at `(1 + √3 i) / 2`, lies in `Δ(π / 2, π / 3, π / 6)`. -/
theorem mk_mem_idealTetrahedronOfAngles :
    UpperHalfSpace.mk (√3 / 2 * Complex.I) 2 two_pos ∈
      idealTetrahedronOfAngles (Real.pi / 2) (Real.pi / 3) (Real.pi / 6) := by
  rw [idealTetrahedronOfAngles, angleVertex_pi_div_two_pi_div_three, mem_idealSimplex_infty_iff]
  refine ⟨![1 / 2, 0, 1 / 2], ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three]
    norm_num
  · simp [UpperHalfSpace.mk_z]
    ring
  · simp [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t]
    norm_num [Complex.normSq_apply]

/-- The point `(√3 i / 2, 1 / 2)`, over the midpoint of the side from `0` to `√3 i`, lies below
the unit hemisphere centred at `(1 + √3 i) / 2`: it is not in `Δ(π / 2, π / 3, π / 6)`. -/
theorem mk_notMem_idealTetrahedronOfAngles :
    UpperHalfSpace.mk (√3 / 2 * Complex.I) (1 / 2) (by norm_num) ∉
      idealTetrahedronOfAngles (Real.pi / 2) (Real.pi / 3) (Real.pi / 6) := by
  rw [mem_idealTetrahedronOfAngles_iff (by ring) (by rw [Real.sin_pi_div_six]; norm_num),
    Real.sin_pi_div_six, Real.cos_pi_div_six]
  rintro ⟨-, h⟩
  rw [Complex.normSq_apply] at h
  simp [UpperHalfSpace.mk_z, UpperHalfSpace.mk_t] at h
  norm_num at h

/-! ### Isometries -/

/-- The image of an ideal tetrahedron under the Poincaré extension of a Möbius transformation,
an isometry of hyperbolic 3-space, is an ideal tetrahedron. -/
theorem isIdealTetrahedron_smul (g : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    {T : Set UpperHalfSpace} (hT : IsIdealTetrahedron T) : IsIdealTetrahedron (g • T) :=
  hT.smul g

/-- After a suitable isometry an ideal tetrahedron has a single vertex at `∞` and the remaining
three `a`, `b`, `c` in the boundary plane. -/
theorem exists_smul_eq_idealSimplex_infty {T : Set UpperHalfSpace} (hT : IsIdealTetrahedron T) :
    ∃ (g : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a b c : ℂ),
      g • T = idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] :=
  hT.exists_smul_eq_idealSimplex_infty

/-- The similarity class of the triangle determines the tetrahedron up to isometry: for a
similarity `x ↦ s x + d` of the boundary plane, `s ≠ 0`, the ideal simplices with vertices `∞`,
`a`, `b`, `c` and `∞`, `s a + d`, `s b + d`, `s c + d` are congruent. -/
theorem exists_smul_idealSimplex_similar {s : ℂ} (hs : s ≠ 0) (d a b c : ℂ) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      g • idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)] =
        idealSimplex ![∞, ((s * a + d : ℂ) : OnePoint ℂ), ((s * b + d : ℂ) : OnePoint ℂ),
          ((s * c + d : ℂ) : OnePoint ℂ)] :=
  exists_smul_idealSimplex_similarity hs d a b c

/-- The tetrahedron depends only on the triangle up to similarity: `Δ(α, β, γ)` and
`Δ(β, γ, α)`, whose triangles are similar, are congruent. -/
theorem exists_smul_idealTetrahedronOfAngles_rotate {α β γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hαπ : α < Real.pi) (hγπ : γ < Real.pi) (h : α + β + γ = Real.pi) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      g • idealTetrahedronOfAngles α β γ = idealTetrahedronOfAngles β γ α := by
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα hαπ
  have hsγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ hγπ
  have e := one_sub_angleVertex h hsγ.ne'
  have hne : angleVertex α β γ - 1 ≠ 0 := fun e0 => by
    have h1 : (1 - angleVertex α β γ) = 0 := by rw [← neg_sub, e0, neg_zero]
    rw [e] at h1
    exact mul_ne_zero (by exact_mod_cast (div_pos hsα hsγ).ne') (Complex.exp_ne_zero _) h1
  obtain ⟨g, hg⟩ := exists_smul_idealSimplex_similarity (inv_ne_zero hne)
    (-(angleVertex α β γ - 1)⁻¹) 0 1 (angleVertex α β γ)
  refine ⟨g, ?_⟩
  have e1 : (angleVertex α β γ - 1)⁻¹ * 0 + -(angleVertex α β γ - 1)⁻¹ = angleVertex β γ α := by
    rw [mul_zero, zero_add, ← inv_neg, neg_sub, e, angleVertex, mul_inv, ← Complex.exp_neg,
      neg_neg, ← Complex.ofReal_inv, inv_div]
  have e2 : (angleVertex α β γ - 1)⁻¹ * 1 + -(angleVertex α β γ - 1)⁻¹ = 0 := by ring
  have e3 : (angleVertex α β γ - 1)⁻¹ * angleVertex α β γ + -(angleVertex α β γ - 1)⁻¹ = 1 := by
    field_simp
    ring
  rw [idealTetrahedronOfAngles, hg, e1, e2, e3, idealTetrahedronOfAngles,
    ← idealSimplex_comp_equiv _ (Equiv.swap 1 2 * Equiv.swap 2 3)]
  congr 1
  funext i
  fin_cases i <;> simp [Equiv.swap_apply_def]

/-! ### Not examples -/

/-- The empty set is not an ideal tetrahedron. -/
theorem not_isIdealTetrahedron_empty : ¬ IsIdealTetrahedron ∅ := fun h =>
  Set.not_nonempty_empty h.nonempty

/-- The whole of hyperbolic 3-space is not an ideal tetrahedron: after an isometry, an ideal
tetrahedron lies over a triangle of the boundary plane, which is bounded. -/
theorem not_isIdealTetrahedron_univ : ¬ IsIdealTetrahedron (Set.univ : Set UpperHalfSpace) := by
  intro h
  obtain ⟨g, a, b, c, hg⟩ := exists_smul_eq_idealSimplex_infty h
  rw [Set.smul_set_univ] at hg
  have hp : UpperHalfSpace.mk ((‖a‖ + ‖b‖ + ‖c‖ + 1 : ℝ) : ℂ) 1 one_pos ∈
      (Set.univ : Set UpperHalfSpace) := Set.mem_univ _
  rw [hg, mem_idealSimplex_infty_iff] at hp
  obtain ⟨w, hw, hw1, hz, -⟩ := hp
  rw [UpperHalfSpace.mk_z, Fin.sum_univ_three] at *
  have hn := congrArg norm hz
  have h0 := norm_nonneg a
  have h1 := norm_nonneg b
  have h2 := norm_nonneg c
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hn
  have hle : ‖w 0 • a + w 1 • b + w 2 • c‖ ≤ w 0 * ‖a‖ + w 1 * ‖b‖ + w 2 * ‖c‖ := by
    refine (norm_add₃_le).trans ?_
    rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hw 0), Real.norm_of_nonneg (hw 1),
      Real.norm_of_nonneg (hw 2)]
  have e0 : w 0 * ‖a‖ ≤ ‖a‖ := mul_le_of_le_one_left h0 (by linarith [hw 1, hw 2])
  have e1 : w 1 * ‖b‖ ≤ ‖b‖ := mul_le_of_le_one_left h1 (by linarith [hw 0, hw 2])
  have e2 : w 2 * ‖c‖ ≤ ‖c‖ := mul_le_of_le_one_left h2 (by linarith [hw 0, hw 1])
  linarith

/-- Four points on a line, here `∞`, `0`, `1`, `2`, are not the vertices of an ideal
tetrahedron: their null matrices are linearly dependent. -/
theorem not_linearIndependent_idealPointMatrix_line :
    ¬ LinearIndependent ℝ fun i => idealPointMatrix
      (![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ)] i) := by
  intro h
  rw [Fintype.linearIndependent_iff] at h
  have := h ![-2, 1, -2, 1] (by
    rw [sum_smul_idealPointMatrix_infty]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofNat] <;> norm_num) 1
  simp at this

/-- An ideal simplex is an ideal tetrahedron exactly when its four vertices are in general
position, not on one circle or line: the condition does not depend on the choice of the vertices
that span the set. -/
theorem isIdealTetrahedron_idealSimplex_iff (u : Fin 4 → OnePoint ℂ) :
    IsIdealTetrahedron (idealSimplex u) ↔
      LinearIndependent ℝ fun i => idealPointMatrix (u i) :=
  ⟨fun ⟨_, hv, h⟩ => linearIndependent_idealPointMatrix_of_idealSimplex_eq hv h,
    fun h => ⟨u, h, rfl⟩⟩

/-- A flat ideal quadrilateral is not an ideal tetrahedron: the hyperbolic convex hull of the
four points `∞`, `0`, `1`, `2` of a line, a subset of the vertical half-plane over the real axis,
is not an ideal tetrahedron. -/
theorem not_isIdealTetrahedron_idealSimplex_line :
    ¬ IsIdealTetrahedron (idealSimplex
      ![∞, ((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((2 : ℂ) : OnePoint ℂ)]) :=
  fun h => not_linearIndependent_idealPointMatrix_line
    ((isIdealTetrahedron_idealSimplex_iff _).1 h)

/-- The ideal simplex with vertices `∞`, `a`, `b`, `c` is an ideal tetrahedron exactly when `a`,
`b`, `c` are not on a line. -/
theorem isIdealTetrahedron_idealSimplex_infty_iff {a b c : ℂ} :
    IsIdealTetrahedron
        (idealSimplex ![∞, (a : OnePoint ℂ), (b : OnePoint ℂ), (c : OnePoint ℂ)]) ↔
      ((b - a) * conj (c - a)).im ≠ 0 :=
  (isIdealTetrahedron_idealSimplex_iff _).trans linearIndependent_idealPointMatrix_infty_iff

/-! ### The same notions on triples of reals -/

/-- The point `(x + i y, t)` of the upper half-space of pairs in `ℂ × ℝ` that is the point
`(x, y, t)` of the upper half-space `_root_.UpperHalfSpace` of triples of reals. -/
def ofTriple (p : _root_.UpperHalfSpace) : UpperHalfSpace :=
  UpperHalfSpace.mk ⟨p.1 0, p.1 1⟩ (p.1 2) p.height_pos

/-- The Hermitian matrix of a point is the same in both models of the upper half-space. -/
theorem herm_ofTriple (p : _root_.UpperHalfSpace) :
    HalfSpaceAux.herm (ofTriple p).z (ofTriple p).t = p.hermitianMatrix := by
  have ht : ((p.1 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast p.height_pos.ne'
  have ht' : (p.1 2 : ℝ) ≠ 0 := p.height_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j
  · simp [HalfSpaceAux.herm, _root_.UpperHalfSpace.hermitianMatrix, ofTriple,
      Complex.normSq_apply]
    ring
  · apply Complex.ext <;>
      simp [HalfSpaceAux.herm, _root_.UpperHalfSpace.hermitianMatrix, ofTriple,
        Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> field_simp
  · apply Complex.ext <;>
      simp [HalfSpaceAux.herm, _root_.UpperHalfSpace.hermitianMatrix, ofTriple,
        Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> field_simp
  · simp [HalfSpaceAux.herm, _root_.UpperHalfSpace.hermitianMatrix, ofTriple]

/-- The ideal simplex is the ideal simplex `_root_.UpperHalfSpace.idealSimplex` of the upper
half-space of triples of reals. -/
theorem ofTriple_mem_idealSimplex_iff (v : Fin 4 → OnePoint ℂ) (p : _root_.UpperHalfSpace) :
    ofTriple p ∈ idealSimplex v ↔ p ∈ _root_.UpperHalfSpace.idealSimplex v := by
  have hM : ∀ w : OnePoint ℂ, idealPointMatrix w = _root_.UpperHalfSpace.idealPointMatrix w := by
    intro w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z => rfl
  simp only [idealSimplex, _root_.UpperHalfSpace.idealSimplex, Set.mem_ofPred_eq, herm_ofTriple,
    hM]

/-- The tetrahedron `Δ(α, β, γ)` is the tetrahedron
`_root_.UpperHalfSpace.idealTetrahedronOfAngles α β γ` of the upper half-space of triples of
reals. -/
theorem ofTriple_mem_idealTetrahedronOfAngles_iff (α β γ : ℝ) (p : _root_.UpperHalfSpace) :
    ofTriple p ∈ idealTetrahedronOfAngles α β γ ↔
      p ∈ _root_.UpperHalfSpace.idealTetrahedronOfAngles α β γ := by
  have hv : angleVertex α β γ = _root_.UpperHalfSpace.angleVertex α β γ := by
    rw [angleVertex, _root_.UpperHalfSpace.angleVertex, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> ring
  rw [idealTetrahedronOfAngles, _root_.UpperHalfSpace.idealTetrahedronOfAngles,
    ofTriple_mem_idealSimplex_iff, hv]

/-- The set of an ideal tetrahedron `T` with labelled vertices, in the upper half-space of
triples of reals, is an ideal tetrahedron. -/
theorem isIdealTetrahedron_setOf_ofTriple (T : _root_.UpperHalfSpace.IdealTetrahedron) :
    IsIdealTetrahedron (ofTriple '' T.toSet) := by
  have hM : ∀ w : OnePoint ℂ, idealPointMatrix w = _root_.UpperHalfSpace.idealPointMatrix w := by
    intro w
    induction w using OnePoint.rec with
    | infty => rfl
    | coe z => rfl
  refine ⟨T.vertex, by simpa only [hM] using T.linearIndependent, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact (ofTriple_mem_idealSimplex_iff _ p).2 hp
  · intro hq
    have e : ofTriple ⟨!₂[q.z.re, q.z.im, q.t], q.t_pos⟩ = q :=
      UpperHalfSpace.ext (by simp [ofTriple]) (by simp [ofTriple])
    refine ⟨⟨!₂[q.z.re, q.z.im, q.t], q.t_pos⟩, ?_, e⟩
    refine (ofTriple_mem_idealSimplex_iff _ _).1 ?_
    rw [e]
    exact hq

end Hyperbolic
