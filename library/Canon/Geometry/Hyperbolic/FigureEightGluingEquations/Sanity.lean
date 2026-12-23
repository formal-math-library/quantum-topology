import Canon.Geometry.Hyperbolic.DehnSurgery
import Canon.Geometry.Hyperbolic.FigureEightGluingEquations
import Canon.Lemmas.Hyperbolic.FigureEightEdgeClasses
import Canon.Topology.Knot.VolumeConjecture.DehnFilling

noncomputable section

namespace FigureEightKnot

open TuraevViro Complex

open Classical in
/-- The two edge-gluing equations written out: the class of the edge `01` of `T` holds both
edges of `T` with the first parameter, one with the second, both edges of `T′` with the first
and one with the second; the other class holds both edges with the third parameter and the other
edge with the second, in each tetrahedron. -/
private lemma edge_prod_iff (f : Fin 2 → Fin 3 → ℂ) :
    (∀ e : gluing.Edge,
      ∏ x ∈ Finset.univ.filter fun x : Fin 2 × TetrahedronEdge => Quot.mk gluing.EdgeGlued x = e,
        f x.1 (edgeLabel x.1 x.2) = 1) ↔
      f 0 0 ^ 2 * f 0 1 * f 1 0 ^ 2 * f 1 1 = 1 ∧ f 0 2 ^ 2 * f 0 1 * f 1 2 ^ 2 * f 1 1 = 1 := by
  have l001 : edgeLabel 0 (tetrahedronEdge 0 1) = 0 := by decide
  have l023 : edgeLabel 0 (tetrahedronEdge 2 3) = 0 := by decide
  have l012 : edgeLabel 0 (tetrahedronEdge 1 2) = 1 := by decide
  have l003 : edgeLabel 0 (tetrahedronEdge 0 3) = 1 := by decide
  have l002 : edgeLabel 0 (tetrahedronEdge 0 2) = 2 := by decide
  have l013 : edgeLabel 0 (tetrahedronEdge 1 3) = 2 := by decide
  have l103 : edgeLabel 1 (tetrahedronEdge 0 3) = 0 := by decide
  have l112 : edgeLabel 1 (tetrahedronEdge 1 2) = 0 := by decide
  have l113 : edgeLabel 1 (tetrahedronEdge 1 3) = 1 := by decide
  have l102 : edgeLabel 1 (tetrahedronEdge 0 2) = 1 := by decide
  have l101 : edgeLabel 1 (tetrahedronEdge 0 1) = 2 := by decide
  have l123 : edgeLabel 1 (tetrahedronEdge 2 3) = 2 := by decide
  constructor
  · intro h
    have h1 := h (gluing.edge 0 0 1)
    have h2 := h (gluing.edge 0 0 2)
    rw [prod_edge_zero_one] at h1
    rw [prod_edge_zero_two] at h2
    simp only [l001, l023, l012, l103, l112, l113] at h1
    simp only [l002, l013, l003, l101, l123, l102] at h2
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  · rintro ⟨h1, h2⟩ e
    rcases edge_eq_or e with rfl | rfl
    · rw [prod_edge_zero_one]
      simp only [l001, l023, l012, l103, l112, l113]
      linear_combination h1
    · rw [prod_edge_zero_two]
      simp only [l002, l013, l003, l101, l123, l102]
      linear_combination h2

namespace ShapedIdealTriangulation

private lemma shape_ne_zero (s : ShapedIdealTriangulation) (t : Fin 2) (i : Fin 3) :
    s.shape t i ≠ 0 := fun h => by
  have := s.im_pos t i
  rw [h] at this
  simp at this

/-- The relations between the three parameters of one tetrahedron: `z₁ z₂ = z₁ - 1` and
`z₁ z₂ z₃ = -1`. -/
theorem shape_mul (s : ShapedIdealTriangulation) (t : Fin 2) :
    s.shape t 0 * s.shape t 1 = s.shape t 0 - 1 ∧
      s.shape t 0 * s.shape t 1 * s.shape t 2 = -1 := by
  have h0 := s.shape_ne_zero t 0
  have h1 := s.shape_ne_zero t 1
  have e1 : s.shape t 1 = 1 - 1 / s.shape t 0 := s.shape_succ t 0
  have e2 : s.shape t 2 = 1 - 1 / s.shape t 1 := s.shape_succ t 1
  have a : s.shape t 0 * s.shape t 1 = s.shape t 0 - 1 := by
    rw [e1]; field_simp
  have b : s.shape t 1 * s.shape t 2 = s.shape t 1 - 1 := by
    rw [e2]; field_simp
  exact ⟨a, by linear_combination (s.shape t 0) * b + a⟩

/-- The edge-gluing equations as Thurston reads them off: `z₁² z₂ w₁² w₂ = 1` around the first
edge and `z₃² z₂ w₃² w₂ = 1` around the second. -/
theorem edge_equations (s : ShapedIdealTriangulation) :
    s.shape 0 0 ^ 2 * s.shape 0 1 * s.shape 1 0 ^ 2 * s.shape 1 1 = 1 ∧
      s.shape 0 2 ^ 2 * s.shape 0 1 * s.shape 1 2 ^ 2 * s.shape 1 1 = 1 :=
  (edge_prod_iff s.shape).1 s.edge_prod

/-- Thurston's equation 4.3.1: with `z = z₁` and `w = w₁` the gluing condition is
`z (z - 1) w (w - 1) = 1`. -/
theorem gluing_condition (s : ShapedIdealTriangulation) :
    s.shape 0 0 * (s.shape 0 0 - 1) * (s.shape 1 0 * (s.shape 1 0 - 1)) = 1 := by
  have h := s.edge_equations.1
  have a := (s.shape_mul 0).1
  have b := (s.shape_mul 1).1
  linear_combination h - s.shape 0 0 * s.shape 1 0 ^ 2 * s.shape 1 1 * a -
    s.shape 0 0 * (s.shape 0 0 - 1) * s.shape 1 0 * b

/-- The triangulation is determined by the parameters `z = z₁` and `w = w₁`. -/
theorem eq_of_shape_zero (s s' : ShapedIdealTriangulation) (h0 : s.shape 0 0 = s'.shape 0 0)
    (h1 : s.shape 1 0 = s'.shape 1 0) : s = s' := by
  have h : s.shape = s'.shape := by
    have key : ∀ t, s.shape t 0 = s'.shape t 0 := fun t => by
      fin_cases t
      exacts [h0, h1]
    funext t i
    have e1 : s.shape t 1 = s'.shape t 1 := by
      rw [show s.shape t 1 = 1 - 1 / s.shape t 0 from s.shape_succ t 0,
        show s'.shape t 1 = 1 - 1 / s'.shape t 0 from s'.shape_succ t 0, key t]
    fin_cases i
    · exact key t
    · exact e1
    · change s.shape t 2 = s'.shape t 2
      rw [show s.shape t 2 = 1 - 1 / s.shape t 1 from s.shape_succ t 1,
        show s'.shape t 2 = 1 - 1 / s'.shape t 1 from s'.shape_succ t 1, e1]
  cases s
  cases s'
  cases h
  rfl

end ShapedIdealTriangulation

/-- The three parameters of a tetrahedron of shape `z`. -/
private def shapeTriple (z : ℂ) : Fin 3 → ℂ := ![z, 1 - 1 / z, 1 / (1 - z)]

private lemma shapeTriple_im_pos {z : ℂ} (hz : 0 < z.im) (i : Fin 3) :
    0 < (shapeTriple z i).im := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h1 : 1 - z ≠ 0 := fun h => by
    have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  fin_cases i
  · exact hz
  · change 0 < (1 - 1 / z).im
    rw [one_div, sub_im, one_im, inv_im, zero_sub, neg_div, neg_neg]
    exact div_pos hz (normSq_pos.2 h0)
  · change 0 < (1 / (1 - z)).im
    rw [one_div, inv_im, sub_im, one_im, zero_sub, neg_neg]
    exact div_pos hz (normSq_pos.2 h1)

private lemma shapeTriple_succ {z : ℂ} (hz : 0 < z.im) (i : Fin 3) :
    shapeTriple z (i + 1) = 1 - 1 / shapeTriple z i := by
  have h0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have h1 : 1 - z ≠ 0 := fun h => by
    have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  have h2 : z - 1 ≠ 0 := fun h => h1 (by linear_combination -h)
  fin_cases i
  · rfl
  · change 1 / (1 - z) = 1 - 1 / (1 - 1 / z)
    have h3 : 1 - 1 / z ≠ 0 := by
      rw [show 1 - 1 / z = (z - 1) / z from by field_simp]
      exact div_ne_zero h2 h0
    field_simp
    ring
  · change z = 1 - 1 / (1 / (1 - z))
    field_simp
    ring

/-- Conversely, every pair `z`, `w` in the upper half plane with `z (z - 1) w (w - 1) = 1` is
the pair of first parameters of a triangulation. -/
theorem exists_of_gluing_condition (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (h : z * (z - 1) * (w * (w - 1)) = 1) :
    ∃ s : ShapedIdealTriangulation, s.shape 0 0 = z ∧ s.shape 1 0 = w := by
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have hz1 : 1 - z ≠ 0 := fun h => by
    have : z = 1 := by linear_combination -h
    rw [this] at hz; simp at hz
  have hw1 : 1 - w ≠ 0 := fun h => by
    have : w = 1 := by linear_combination -h
    rw [this] at hw; simp at hw
  refine ⟨⟨![shapeTriple z, shapeTriple w], fun t i => ?_, fun t i => ?_,
    (edge_prod_iff _).2 ⟨?_, ?_⟩⟩, rfl, rfl⟩
  · fin_cases t
    exacts [shapeTriple_im_pos hz i, shapeTriple_im_pos hw i]
  · fin_cases t
    exacts [shapeTriple_succ hz i, shapeTriple_succ hw i]
  · change z ^ 2 * (1 - 1 / z) * w ^ 2 * (1 - 1 / w) = 1
    field_simp
    linear_combination h
  · change (1 / (1 - z)) ^ 2 * (1 - 1 / z) * (1 / (1 - w)) ^ 2 * (1 - 1 / w) = 1
    field_simp
    linear_combination (-(z - 1) * (w - 1)) * h

private lemma regular_sq : (⟨1 / 2, √3 / 2⟩ : ℂ) * ⟨1 / 2, √3 / 2⟩ = ⟨1 / 2, √3 / 2⟩ - 1 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  apply Complex.ext
  · simp only [mul_re, sub_re, one_re]
    nlinarith
  · simp only [mul_im, sub_im, one_im]
    ring

/-- The complete structure: both tetrahedra regular, with all six parameters `e^{πi/3}`. -/
theorem exists_regular :
    ∃ s : ShapedIdealTriangulation, ∀ t i, s.shape t i = ⟨1 / 2, √3 / 2⟩ := by
  have hpos : 0 < (⟨1 / 2, √3 / 2⟩ : ℂ).im := by
    change 0 < √3 / 2
    positivity
  have h0 : (⟨1 / 2, √3 / 2⟩ : ℂ) ≠ 0 := fun h => by rw [h] at hpos; simp at hpos
  have hnext : (1 : ℂ) - 1 / ⟨1 / 2, √3 / 2⟩ = ⟨1 / 2, √3 / 2⟩ := by
    field_simp
    linear_combination -regular_sq
  obtain ⟨s, hs0, hs1⟩ := exists_of_gluing_condition ⟨1 / 2, √3 / 2⟩ ⟨1 / 2, √3 / 2⟩ hpos hpos
    (by linear_combination (⟨1 / 2, √3 / 2⟩ * ⟨1 / 2, √3 / 2⟩ - (⟨1 / 2, √3 / 2⟩ : ℂ) - 1) *
      regular_sq)
  have key : ∀ t, s.shape t 0 = ⟨1 / 2, √3 / 2⟩ := fun t => by
    fin_cases t
    exacts [hs0, hs1]
  refine ⟨s, fun t i => ?_⟩
  have e1 : s.shape t 1 = ⟨1 / 2, √3 / 2⟩ := by
    rw [show s.shape t 1 = 1 - 1 / s.shape t 0 from s.shape_succ t 0, key t, hnext]
  fin_cases i
  · exact key t
  · exact e1
  · change s.shape t 2 = _
    rw [show s.shape t 2 = 1 - 1 / s.shape t 1 from s.shape_succ t 1, e1, hnext]

/-- Two tetrahedra of shape `i` do not fit together: `(i (i - 1))² = 2i`. -/
theorem not_exists_shape_I :
    ¬∃ s : ShapedIdealTriangulation, s.shape 0 0 = I ∧ s.shape 1 0 = I := by
  rintro ⟨s, h0, h1⟩
  have h := congrArg Complex.im s.gluing_condition
  rw [h0, h1] at h
  norm_num at h

/-- If the two tetrahedra have the same shape, they are regular. -/
theorem regular_of_shape_eq (s : ShapedIdealTriangulation) (h : s.shape 0 0 = s.shape 1 0) :
    s.shape 0 0 = ⟨1 / 2, √3 / 2⟩ := by
  have hc := s.gluing_condition
  rw [← h] at hc
  have hy := s.im_pos 0 0
  generalize s.shape 0 0 = z at hc hy
  have hcases : z * (z - 1) = 1 ∨ z * (z - 1) = -1 := by
    have : (z * (z - 1) - 1) * (z * (z - 1) + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (by linear_combination h1)
    · exact Or.inr (by linear_combination h1)
  have him : ∀ c : ℂ, z * (z - 1) = c → c.im = 0 → z.re = 1 / 2 := fun c hzc hc0 => by
    have h2 := congrArg Complex.im hzc
    rw [hc0] at h2
    simp only [mul_im, sub_re, one_re, sub_im, one_im, sub_zero] at h2
    have : z.im * (2 * z.re - 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 hy.ne'
    · linarith
  rcases hcases with h1 | h1
  · exfalso
    have hx := him 1 h1 (by simp)
    have h2 := congrArg Complex.re h1
    simp only [mul_re, sub_re, one_re, sub_im, one_im, sub_zero] at h2
    rw [hx] at h2
    nlinarith
  · have hx := him (-1) h1 (by simp)
    have h2 := congrArg Complex.re h1
    simp only [mul_re, sub_re, one_re, sub_im, one_im, sub_zero, neg_re] at h2
    rw [hx] at h2
    have h3 : √3 = 2 * z.im :=
      (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by linarith)).2 (by nlinarith)
    apply Complex.ext
    · exact hx
    · change z.im = √3 / 2
      rw [h3]
      ring

/-- A triangulation that is not regular, with all six parameters: `T` of shape `(1 + i)/2`, with
the parameters `(1 + i)/2`, `i`, `1 + i`, and `T′` of shape `(1 + √7 i)/2`, with the parameters
`(1 + √7 i)/2`, `(3 + √7 i)/4`, `(1 + √7 i)/4` (using `z (z - 1) = -1/2` and
`w (w - 1) = -2`). -/
theorem exists_irregular :
    ∃ s : ShapedIdealTriangulation, s.shape 0 = ![⟨1 / 2, 1 / 2⟩, I, ⟨1, 1⟩] ∧
      s.shape 1 = ![⟨1 / 2, √7 / 2⟩, ⟨3 / 4, √7 / 4⟩, ⟨1 / 4, √7 / 4⟩] := by
  have h7 : √7 * √7 = 7 := Real.mul_self_sqrt (by norm_num)
  have h7pos : 0 < √7 := by positivity
  have hz : (⟨1 / 2, 1 / 2⟩ : ℂ) * (⟨1 / 2, 1 / 2⟩ - 1) = -(1 / 2) := by
    apply Complex.ext <;> norm_num
  have hw : (⟨1 / 2, √7 / 2⟩ : ℂ) * (⟨1 / 2, √7 / 2⟩ - 1) = -2 := by
    apply Complex.ext
    · simp only [mul_re, sub_re, one_re, sub_im, one_im, sub_zero, neg_re]
      norm_num
      nlinarith
    · simp only [mul_im, sub_re, one_re, sub_im, one_im, sub_zero, neg_im]
      norm_num
      ring
  obtain ⟨s, hs0, hs1⟩ := exists_of_gluing_condition ⟨1 / 2, 1 / 2⟩ ⟨1 / 2, √7 / 2⟩
    (by norm_num) (by change 0 < √7 / 2; positivity) (by rw [hz, hw]; norm_num)
  have z0 : (⟨1 / 2, 1 / 2⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have w0 : (⟨1 / 2, √7 / 2⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have w0' : (⟨3 / 4, √7 / 4⟩ : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  have z1 : (1 : ℂ) - 1 / ⟨1 / 2, 1 / 2⟩ = I := by
    field_simp
    apply Complex.ext <;> norm_num
  have z2 : (1 : ℂ) - 1 / I = ⟨1, 1⟩ := by
    field_simp
    apply Complex.ext <;> norm_num
  have w1 : (1 : ℂ) - 1 / ⟨1 / 2, √7 / 2⟩ = ⟨3 / 4, √7 / 4⟩ := by
    field_simp
    apply Complex.ext
    · simp only [mul_re, sub_re, one_re]
      nlinarith
    · simp only [mul_im, sub_im, one_im]
      ring
  have w2 : (1 : ℂ) - 1 / ⟨3 / 4, √7 / 4⟩ = ⟨1 / 4, √7 / 4⟩ := by
    field_simp
    apply Complex.ext
    · simp only [mul_re, sub_re, one_re]
      nlinarith
    · simp only [mul_im, sub_im, one_im]
      ring
  have e01 : s.shape 0 1 = I := by
    rw [show s.shape 0 1 = 1 - 1 / s.shape 0 0 from s.shape_succ 0 0, hs0, z1]
  have e02 : s.shape 0 2 = ⟨1, 1⟩ := by
    rw [show s.shape 0 2 = 1 - 1 / s.shape 0 1 from s.shape_succ 0 1, e01, z2]
  have e11 : s.shape 1 1 = ⟨3 / 4, √7 / 4⟩ := by
    rw [show s.shape 1 1 = 1 - 1 / s.shape 1 0 from s.shape_succ 1 0, hs1, w1]
  have e12 : s.shape 1 2 = ⟨1 / 4, √7 / 4⟩ := by
    rw [show s.shape 1 2 = 1 - 1 / s.shape 1 1 from s.shape_succ 1 1, e11, w2]
  refine ⟨s, funext fun i => ?_, funext fun i => ?_⟩
  · fin_cases i
    exacts [hs0, e01, e02]
  · fin_cases i
    exacts [hs1, e11, e12]

/-- The edge equations in product form, for the parameters `z`, `1/(1 - z)`, `1 - 1/z` of
`UpperHalfSpace.edgeParameters` at `z = z₁` and `z = w₁`: around the first edge the three
parameters occur with the exponents `2`, `0`, `1` in each tetrahedron, around the second edge
with the exponents `0`, `2`, `1`. -/
theorem prod_edgeParameters_pow (s : ShapedIdealTriangulation) (c : Fin 2) :
    ∏ k : Fin 2, ∏ j : Fin 3, UpperHalfSpace.edgeParameters (s.shape k 0) j ^
      ((![![2, 0, 1], ![0, 2, 1]] : Fin 2 → Fin 3 → ℕ) c j) = 1 := by
  have h1 : ∀ k, s.shape k 1 = 1 - 1 / s.shape k 0 := fun k => s.shape_succ k 0
  have h2 : ∀ k, s.shape k 2 = 1 / (1 - s.shape k 0) := fun k => by
    have h := s.shape_succ k 2
    have h0 := s.shape_ne_zero k 2
    have e : 1 - s.shape k 0 = 1 / s.shape k 2 := by
      rw [show s.shape k 0 = 1 - 1 / s.shape k 2 from h]; ring
    rw [e, one_div_one_div]
  obtain ⟨e1, e2⟩ := s.edge_equations
  rw [h1 0, h1 1] at e1
  rw [h1 0, h1 1, h2 0, h2 1] at e2
  have hz : ∀ k, s.shape k 0 ≠ 0 := fun k => s.shape_ne_zero k 0
  have hz1 : ∀ k, 1 - s.shape k 0 ≠ 0 := fun k h => by
    have him := s.im_pos k 0
    rw [show s.shape k 0 = 1 from by linear_combination -h] at him
    simp at him
  have hz0 := hz 0
  have hz1' := hz 1
  have hy0 := hz1 0
  have hy1 := hz1 1
  fin_cases c
  · simp [UpperHalfSpace.edgeParameters, Fin.prod_univ_succ]
    linear_combination e1
  · simp [UpperHalfSpace.edgeParameters, Fin.prod_univ_succ]
    field_simp at e2 ⊢
    linear_combination e2

/-- The triangulations with shape parameters are the solutions of the gluing equation
`z w (z - 1) (w - 1) = 1` in the upper half plane: each solution `(z, w)` is the pair of first
parameters `(z₁, w₁)` of exactly one triangulation. -/
theorem existsUnique_of_gluing_condition (z w : ℂ) (hz : 0 < z.im) (hw : 0 < w.im)
    (h : z * w * (z - 1) * (w - 1) = 1) :
    ∃! s : ShapedIdealTriangulation, s.shape 0 0 = z ∧ s.shape 1 0 = w := by
  obtain ⟨s, h0, h1⟩ := exists_of_gluing_condition z w hz hw (by linear_combination h)
  exact ⟨s, ⟨h0, h1⟩, fun s' hs' => s'.eq_of_shape_zero s (hs'.1.trans h0.symm)
    (hs'.2.trans h1.symm)⟩

open scoped OnePoint in
/-- The labels are those of the hyperbolic tetrahedra: when `T` has its vertices `0`, `1`, `2`,
`3` at `∞`, `0`, `1`, `z` and `T′` has them at `∞`, `1`, `w`, `0`, the parameter attached to the
edge from the vertex `0` to another vertex is the cross-ratio of the four ideal vertices read from
that edge. -/
theorem shape_edgeLabel_eq_shapeParameter (s : ShapedIdealTriangulation) :
    s.shape 0 (edgeLabel 0 (tetrahedronEdge 0 1)) =
        UpperHalfSpace.shapeParameter ∞ (0 : ℂ) (1 : ℂ) (s.shape 0 0) ∧
      s.shape 0 (edgeLabel 0 (tetrahedronEdge 0 2)) =
        UpperHalfSpace.shapeParameter ∞ (1 : ℂ) (s.shape 0 0) (0 : ℂ) ∧
      s.shape 0 (edgeLabel 0 (tetrahedronEdge 0 3)) =
        UpperHalfSpace.shapeParameter ∞ (s.shape 0 0) (0 : ℂ) (1 : ℂ) ∧
      s.shape 1 (edgeLabel 1 (tetrahedronEdge 0 1)) =
        UpperHalfSpace.shapeParameter ∞ (1 : ℂ) (s.shape 1 0) (0 : ℂ) ∧
      s.shape 1 (edgeLabel 1 (tetrahedronEdge 0 2)) =
        UpperHalfSpace.shapeParameter ∞ (s.shape 1 0) (0 : ℂ) (1 : ℂ) ∧
      s.shape 1 (edgeLabel 1 (tetrahedronEdge 0 3)) =
        UpperHalfSpace.shapeParameter ∞ (0 : ℂ) (1 : ℂ) (s.shape 1 0) := by
  have h1 : ∀ k, s.shape k 1 = 1 - 1 / s.shape k 0 := fun k => s.shape_succ k 0
  have h2 : ∀ k, s.shape k 2 = 1 / (1 - s.shape k 0) := fun k => by
    have h := s.shape_succ k 2
    have e : 1 - s.shape k 0 = 1 / s.shape k 2 := by
      rw [show s.shape k 0 = 1 - 1 / s.shape k 2 from h]; ring
    rw [e, one_div_one_div]
  have hz : ∀ k, s.shape k 0 ≠ 0 := fun k => s.shape_ne_zero k 0
  have hz1 : ∀ k, 1 - s.shape k 0 ≠ 0 := fun k h => by
    have him := s.im_pos k 0
    rw [show s.shape k 0 = 1 from by linear_combination -h] at him
    simp at him
  have hz2 : ∀ k, s.shape k 0 - 1 ≠ 0 := fun k h => hz1 k (by linear_combination -h)
  have l001 : edgeLabel 0 (tetrahedronEdge 0 1) = 0 := by decide
  have l002 : edgeLabel 0 (tetrahedronEdge 0 2) = 2 := by decide
  have l003 : edgeLabel 0 (tetrahedronEdge 0 3) = 1 := by decide
  have l101 : edgeLabel 1 (tetrahedronEdge 0 1) = 2 := by decide
  have l102 : edgeLabel 1 (tetrahedronEdge 0 2) = 1 := by decide
  have l103 : edgeLabel 1 (tetrahedronEdge 0 3) = 0 := by decide
  have key : ∀ k, s.shape k 0 = UpperHalfSpace.shapeParameter ∞ (0 : ℂ) (1 : ℂ) (s.shape k 0) ∧
      s.shape k 2 = UpperHalfSpace.shapeParameter ∞ (1 : ℂ) (s.shape k 0) (0 : ℂ) ∧
      s.shape k 1 = UpperHalfSpace.shapeParameter ∞ (s.shape k 0) (0 : ℂ) (1 : ℂ) := fun k => by
    have a := hz k
    have b := hz1 k
    have c := hz2 k
    refine ⟨?_, ?_, ?_⟩
    · change s.shape k 0 = (s.shape k 0 - 0) / (1 - 0)
      simp
    · rw [h2 k]
      change 1 / (1 - s.shape k 0) = (0 - 1) / (s.shape k 0 - 1)
      field_simp
      ring
    · rw [h1 k]
      change 1 - 1 / s.shape k 0 = (1 - s.shape k 0) / (0 - s.shape k 0)
      field_simp
      ring
  rw [l001, l002, l003, l101, l102, l103]
  exact ⟨(key 0).1, (key 0).2.1, (key 0).2.2, (key 1).2.1, (key 1).2.2, (key 1).1⟩

/-- Opposite edges of a tetrahedron carry the same parameter. -/
theorem shape_edgeLabel_opposite (s : ShapedIdealTriangulation) (t : Fin 2) :
    s.shape t (edgeLabel t (tetrahedronEdge 0 1)) = s.shape t (edgeLabel t (tetrahedronEdge 2 3)) ∧
      s.shape t (edgeLabel t (tetrahedronEdge 0 2)) =
        s.shape t (edgeLabel t (tetrahedronEdge 1 3)) ∧
      s.shape t (edgeLabel t (tetrahedronEdge 0 3)) =
        s.shape t (edgeLabel t (tetrahedronEdge 1 2)) := by
  have h : ∀ t, edgeLabel t (tetrahedronEdge 0 1) = edgeLabel t (tetrahedronEdge 2 3) ∧
      edgeLabel t (tetrahedronEdge 0 2) = edgeLabel t (tetrahedronEdge 1 3) ∧
      edgeLabel t (tetrahedronEdge 0 3) = edgeLabel t (tetrahedronEdge 1 2) := by decide
  rw [(h t).1, (h t).2.1, (h t).2.2]
  exact ⟨rfl, rfl, rfl⟩

open Classical in
/-- The twelve edges of the two tetrahedra fall into exactly two classes of six edges each. -/
theorem card_edge_classes :
    Nat.card gluing.Edge = 2 ∧ ∀ e : gluing.Edge, (Finset.univ.filter
      fun x : Fin 2 × TetrahedronEdge => Quot.mk gluing.EdgeGlued x = e).card = 6 := by
  refine ⟨Nat.card_eq_two_iff.2 ⟨_, _, edge_zero_one_ne_edge_zero_two,
    Set.eq_univ_of_forall fun e => ?_⟩, fun e => ?_⟩
  · rcases edge_eq_or e with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rcases edge_eq_or e with rfl | rfl
    · have h := prod_edge_zero_one fun _ => (2 : ℕ)
      rw [Finset.prod_const] at h
      exact Nat.pow_right_injective le_rfl h
    · have h := prod_edge_zero_two fun _ => (2 : ℕ)
      rw [Finset.prod_const] at h
      exact Nat.pow_right_injective le_rfl h

end FigureEightKnot

end
