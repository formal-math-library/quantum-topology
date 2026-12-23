/-
Tests for the cone metric along a link, defining functions, the extended Hessian and the smooth
orbifold pairs.
-/
import Canon.InstantonFloer.Orbifold
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.HopfFn
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tests for `SingularInstanton.coneMetric` and `SingularInstanton.extendedHessian`

The examples use the complex coordinates `z₁ = x₀ + x₁ i` and `z₂ = x₂ + x₃ i` of the quaternion
`x = z₁ + z₂ j`, and the Hopf link of the great circles `z₂ = 0` and `z₁ = 0` with a quarter of
a great circle as its arc (`Canon.Lemmas.InstantonFloer.GreatHopf`).

* The cone metric: a constant function gives the round metric; the Gram matrix is symmetric and
  positive definite, and on a tangent vector `v` the metric is `|v|² + |dζ(v)|² / (4 |ζ|)`; it
  is the identity where the function vanishes.  For `ζ = z₁`, which vanishes on a great circle,
  the Gram matrix at the point `1` is `diag(5/4, 1, 1)`; its entry in the direction `e₁`, along
  which `ζ` rotates, is `1 + |ζ| / 4`, and in the direction `e₂` it is
  `1 + (1 - |ζ|²) / (4 |ζ|)`, unbounded near the circle.  For a square `ζ = w²` the metric is
  the round metric plus `|dw|²`: the pullback of a smooth metric under the branched double
  cover, so the cone angle is `π`.
* Defining functions: `z₁ z₂` is a defining function of the Hopf link of the two great circles;
  `z₁` is not (it does not vanish on one of the circles) and `(z₁ z₂)²` is not (its differential
  vanishes on the link).
* The Hodge star: for the round metric it keeps the components; its square is the identity on
  1-forms; its values for the metrics `4 g` and `4 e¹ ⊗ e¹ + e² ⊗ e² + e³ ⊗ e³`.
* The extended Hessian: for the round metric it is `(γ, b) ↦ (div_A b, curl_A b - d_A γ)`; its
  second component on `(0, b)` is the derivative of the curvature in the direction `b`; at the
  connection `c θ`, on the Maurer-Cartan form `θ`, it is multiplication by `4 c - 2`; on a
  constant function it is minus the bracket with the connection; on the exact form `d(Re x) v`
  it gives `-3 Re(x) v`, the Laplace eigenvalue `3` of the linear functions; for the metric
  `4 g` the three parts scale by `1/4`, `1/2` and `1`.
* The pointwise norm and the smooth orbifold pairs: the zero pair and, on the round sphere, the
  Maurer-Cartan form are smooth orbifold pairs; a pair with a real part is not, and neither is
  the function `|z₂|⁻¹ i` on the complement of the Hopf link, which is unbounded near the link.
-/

namespace SingularInstanton

namespace OrbifoldSanity

open scoped Quaternion ContDiff RealInnerProductSpace ComplexConjugate
open Metric

noncomputable section

/-! ### The cone metric -/

/-- A constant function gives the round metric. -/
theorem coneMetric_const (c : ℂ) (x : ℍ[ℝ]) : coneMetric (fun _ => c) x = 1 := by
  ext a b
  simp [coneMetric, frameDeriv_const]

/-- Where the function vanishes the Gram matrix is the identity. -/
theorem coneMetric_of_eq_zero (ζ : ℍ[ℝ] → ℂ) {x : ℍ[ℝ]} (h : ζ x = 0) : coneMetric ζ x = 1 := by
  ext a b
  simp [coneMetric, h]

/-- The Gram matrix of the cone metric is symmetric. -/
theorem coneMetric_isSymm (ζ : ℍ[ℝ] → ℂ) (x : ℍ[ℝ]) : (coneMetric ζ x).IsSymm := by
  ext a b
  by_cases hab : a = b
  · subst hab
    rfl
  · simp [coneMetric, hab, Ne.symm hab]
    ring

/-- The cone metric on the tangent vector `∑ₐ vₐ e_a`: its length squared is the round one plus
`|dζ(v)|² / (4 |ζ|)`. -/
theorem dotProduct_coneMetric_mulVec (ζ : ℍ[ℝ] → ℂ) (x : ℍ[ℝ]) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (coneMetric ζ x).mulVec v =
      v ⬝ᵥ v + ‖∑ a, (v a : ℂ) * frameDeriv a ζ x‖ ^ 2 / (4 * ‖ζ x‖) := by
  have h : ∀ a b, coneMetric ζ x a b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b +
      ((frameDeriv a ζ x).re * (frameDeriv b ζ x).re +
        (frameDeriv a ζ x).im * (frameDeriv b ζ x).im) / (4 * ‖ζ x‖) := by
    intro a b
    simp [coneMetric]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [dotProduct, Matrix.mulVec, h, Fin.sum_univ_three, Complex.add_re, Complex.add_im,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul, Matrix.one_apply]
  simp
  ring

/-- The Gram matrix of the cone metric is positive definite: the cone metric is a Riemannian
metric, at least as large as the round one. -/
theorem coneMetric_posDef (ζ : ℍ[ℝ] → ℂ) (x : ℍ[ℝ]) : (coneMetric ζ x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv => ?_
  · show (coneMetric ζ x).conjTranspose = coneMetric ζ x
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact coneMetric_isSymm ζ x
  · rw [star_trivial, dotProduct_coneMetric_mulVec]
    have h1 : 0 < v ⬝ᵥ v := by
      have h := Matrix.dotProduct_star_self_pos_iff.2 hv
      rwa [star_trivial] at h
    have h2 : 0 ≤ ‖∑ a, (v a : ℂ) * frameDeriv a ζ x‖ ^ 2 / (4 * ‖ζ x‖) := by positivity
    linarith

/-- The derivative of the complex coordinate along `e₁` is `i` times the coordinate. -/
theorem frameDeriv_coordOne_zero (x : ℍ[ℝ]) : frameDeriv 0 coordOne x = Complex.I * coordOne x := by
  rw [frameDeriv_clm, coordOne_apply, coordOne_apply]
  apply Complex.ext
  · rw [Quaternion.re_mul]
    show x.re * 0 - x.imI * 1 - x.imJ * 0 - x.imK * 0 = _
    simp
  · rw [Quaternion.imI_mul]
    show x.re * 1 + x.imI * 0 + x.imJ * 0 - x.imK * 0 = _
    simp

/-- The derivatives of the complex coordinate at the point `1`: `i` along `e₁`, and zero along
`e₂` and `e₃`, which are tangent to the level sets there. -/
theorem frameDeriv_coordOne_one (a : Fin 3) :
    frameDeriv a coordOne 1 = if a = 0 then Complex.I else 0 := by
  rw [frameDeriv_clm, one_mul, coordOne_apply]
  fin_cases a
  · exact Complex.ext rfl rfl
  · exact Complex.ext rfl rfl
  · exact Complex.ext rfl rfl

/-- The cone metric of the complex coordinate at the point `1`, where the coordinate is `1`:
the direction `e₁` is stretched by the factor `5/4` and the other two are kept. -/
theorem coneMetric_coordOne_one : coneMetric coordOne 1 = Matrix.diagonal ![5 / 4, 1, 1] := by
  ext a b
  have h1 : ‖coordOne 1‖ = 1 := by
    have h : coordOne 1 = 1 := Complex.ext rfl rfl
    rw [h, norm_one]
  simp only [coneMetric, Matrix.add_apply, Matrix.of_apply, frameDeriv_coordOne_one, h1]
  fin_cases a <;> fin_cases b <;> simp
  norm_num

/-- The cone metric of the complex coordinate in the direction `e₁`, along which the coordinate
rotates: the entry is `1 + |ζ| / 4` at every point. -/
theorem coneMetric_coordOne_apply_zero_zero (x : ℍ[ℝ]) :
    coneMetric coordOne x 0 0 = 1 + ‖coordOne x‖ / 4 := by
  have h : (frameDeriv 0 coordOne x * conj (frameDeriv 0 coordOne x)).re = ‖coordOne x‖ ^ 2 := by
    rw [frameDeriv_coordOne_zero, Complex.mul_conj, Complex.ofReal_re, map_mul, Complex.normSq_I,
      one_mul, Complex.normSq_eq_norm_sq]
  simp only [coneMetric, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, h, if_true]
  by_cases h0 : ‖coordOne x‖ = 0
  · simp [h0]
  · field_simp

/-- The cone metric of the coordinate `z₁` in the direction `e₂`, which at the points of the
circle `z₁ = 0` is normal to the circle: on the unit sphere the entry is
`1 + (1 - |ζ|²) / (4 |ζ|)`, which is unbounded near the circle. -/
theorem coneMetric_coordOne_apply_one_one {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    coneMetric coordOne x 1 1 = 1 + (1 - ‖coordOne x‖ ^ 2) / (4 * ‖coordOne x‖) := by
  have h : (frameDeriv 1 coordOne x * conj (frameDeriv 1 coordOne x)).re =
      1 - ‖coordOne x‖ ^ 2 := by
    have e := norm_sq_eq_coord x
    rw [hx, one_pow] at e
    rw [frameDeriv_clm, (coord_mul_imUnit_one x).1, Complex.mul_conj, Complex.ofReal_re,
      Complex.normSq_neg, Complex.normSq_eq_norm_sq]
    linarith
  simp only [coneMetric, Matrix.add_apply, Matrix.of_apply, Matrix.one_apply, h, if_true]

/-- The cone metric of a square `ζ = w²` is the round metric plus `|dw|²`: in the branched double
cover with coordinate `w` the cone metric is smooth. -/
theorem coneMetric_sq {w : ℍ[ℝ] → ℂ} {x : ℍ[ℝ]} (hw : DifferentiableAt ℝ w x) (h0 : w x ≠ 0) :
    coneMetric (fun y => w y ^ 2) x =
      1 + Matrix.of fun a b => (frameDeriv a w x * conj (frameDeriv b w x)).re := by
  have hd : ∀ a, frameDeriv a (fun y => w y ^ 2) x = 2 * w x * frameDeriv a w x := by
    intro a
    have h1 := hw.hasFDerivAt
    have h2 : HasFDerivAt (fun y => w y ^ 2) (w x • fderiv ℝ w x + w x • fderiv ℝ w x) x := by
      have h3 : (fun y => w y ^ 2) = fun y => w y * w y := funext fun y => sq (w y)
      rw [h3]
      exact h1.mul h1
    rw [frameDeriv_eq_of_hasFDerivAt a h2, frameDeriv_eq_of_hasFDerivAt a h1]
    show w x * fderiv ℝ w x (x * imUnit a) + w x * fderiv ℝ w x (x * imUnit a) = _
    ring
  have hn : ‖w x‖ ≠ 0 := norm_ne_zero_iff.2 h0
  ext a b
  simp only [coneMetric, Matrix.add_apply, Matrix.of_apply, hd, norm_pow]
  congr 1
  have e : 2 * w x * frameDeriv a w x * conj (2 * w x * frameDeriv b w x) =
      ((4 * ‖w x‖ ^ 2 : ℝ) : ℂ) * (frameDeriv a w x * conj (frameDeriv b w x)) := by
    have e1 : w x * conj (w x) = ((‖w x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have e2 : conj (2 * w x * frameDeriv b w x) =
        2 * conj (w x) * conj (frameDeriv b w x) := by
      simp only [map_mul, map_ofNat]
    rw [e2]
    push_cast at e1 ⊢
    linear_combination (4 * frameDeriv a w x * conj (frameDeriv b w x)) * e1
  rw [e, Complex.re_ofReal_mul]
  field_simp

/-- The cone metric of `z₁ z₂` is the round metric in the direction `e₁`, along which the
function is constant. -/
theorem coneMetric_hopfFn_apply_zero (x : ℍ[ℝ]) (b : Fin 3) :
    coneMetric hopfFn x 0 b = (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 b := by
  simp [coneMetric, frameDeriv_hopfFn_zero]

/-! ### Defining functions -/

/-- For `ζ = z₁ z₂` the derivatives along `e₂` and `e₃` span the complex plane where
`|z₁| ≠ |z₂|`: the imaginary part of `e₂(ζ) conj(e₃(ζ))` is `|z₂|⁴ - |z₁|⁴`. -/
theorem im_frameDeriv_hopfFn (x : ℍ[ℝ]) :
    (frameDeriv 1 hopfFn x * conj (frameDeriv 2 hopfFn x)).im =
      ‖coordTwo x‖ ^ 4 - ‖coordOne x‖ ^ 4 :=
  SingularInstanton.im_frameDeriv_hopfFn x

/-- An example: `ζ = z₁ z₂` is a defining function of the Hopf link of the two great circles
`z₂ = 0` and `z₁ = 0`. -/
theorem isDefiningFunction_hopfFn : IsDefiningFunction greatHopf hopfFn :=
  SingularInstanton.isDefiningFunction_hopfFn

/-- What fails: the coordinate `z₁` is not a defining function of the Hopf link, since it does
not vanish on the circle `z₂ = 0`. -/
theorem not_isDefiningFunction_coordOne : ¬ IsDefiningFunction greatHopf coordOne := by
  rintro ⟨-, h, -⟩
  have h1 : coordOne 1 ≠ 0 := by
    intro e
    have e0 : (1 : ℝ) = 0 := congrArg Complex.re e
    exact one_ne_zero e0
  refine h1 ((h 1 norm_one).2 ⟨0, 0, ?_⟩)
  ext <;> simp [toQuaternion, greatHopf_link_apply, greatCircle]

/-- What fails: the square of a defining function has the same zeros but is not a defining
function, since its differential vanishes on the link. -/
theorem not_isDefiningFunction_sq : ¬ IsDefiningFunction greatHopf fun x => hopfFn x ^ 2 := by
  rintro ⟨-, -, h⟩
  obtain ⟨a, b, hab⟩ := h 0 0
  have h0 : hopfFn (toQuaternion (greatHopf.link 0 0)) = 0 := by
    rw [hopfFn, show coordTwo (toQuaternion (greatHopf.link 0 0)) = 0 from
      coordTwo_greatCircle_zero 0, mul_zero]
  have hd : ∀ c, frameDeriv c (fun x => hopfFn x ^ 2) (toQuaternion (greatHopf.link 0 0)) = 0 := by
    intro c
    have h2 := (hasFDerivAt_hopfFn (toQuaternion (greatHopf.link 0 0))).pow 2
    rw [frameDeriv_eq_of_hasFDerivAt c h2, h0]
    simp
  rw [hd a] at hab
  simp at hab

/-! ### The Hodge star -/

/-- For the round metric the Hodge star of a 1-form has the same components. -/
theorem starOne_one (b : Form) : starOne (fun _ => 1) b = b := by
  funext a x
  simp [starOne, Matrix.one_apply]

/-- For the round metric the Hodge star of a 2-form has the same components. -/
theorem starTwo_one (β : Form) : starTwo (fun _ => 1) β = β := by
  funext a x
  simp [starTwo, Matrix.one_apply]

/-- For the metric `4 g` the Hodge star multiplies a 1-form by `2`. -/
theorem starOne_four (b : Form) (a : Fin 3) (x : ℍ[ℝ]) :
    starOne (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) b a x = (2 : ℝ) • b a x := by
  have hdet : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8 ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have hinv : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (1 / 4 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  simp only [starOne, hdet, hinv, Real.sqrt_sq (show (0 : ℝ) ≤ 8 by norm_num)]
  simp [Matrix.one_apply, smul_smul]
  norm_num

/-- For the metric `4 g` the Hodge star multiplies a 2-form by `1/2`. -/
theorem starTwo_four (β : Form) (a : Fin 3) (x : ℍ[ℝ]) :
    starTwo (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) β a x = (1 / 2 : ℝ) • β a x := by
  have hdet : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8 ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  simp only [starTwo, hdet, Real.sqrt_sq (show (0 : ℝ) ≤ 8 by norm_num)]
  simp [Matrix.one_apply, smul_smul]
  norm_num

/-- The Hodge star of the Hodge star of a 1-form is the 1-form, for every metric. -/
theorem starTwo_starOne (G : Gram) (b : Form) (a : Fin 3) (x : ℍ[ℝ]) (h : 0 < (G x).det) :
    starTwo G (starOne G b) a x = b a x := by
  have hs : Real.sqrt (G x).det ≠ 0 := (Real.sqrt_pos.2 h).ne'
  have hG : G x * (G x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h.ne')
  have e : ∀ d, (G x a d) • starOne G b d x =
      Real.sqrt (G x).det • ∑ c, (G x a d * (G x)⁻¹ d c) • b c x := by
    intro d
    simp only [starOne, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun c _ => ?_
    congr 1
    ring
  simp only [starTwo, e, ← Finset.smul_sum, smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have e2 : ∀ c, ∑ d, G x a d * (G x)⁻¹ d c = (1 : Matrix (Fin 3) (Fin 3) ℝ) a c := by
    intro c
    rw [← hG, Matrix.mul_apply]
  simp only [e2, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

/-- The Hodge star on 1-forms for the metric `4 e¹ ⊗ e¹ + e² ⊗ e² + e³ ⊗ e³`, whose orthonormal
coframe is `2 e¹, e², e³`: the Hodge star of `e¹` is `(e² ∧ e³) / 2` and that of `e²` is
`2 e³ ∧ e¹`. -/
theorem starOne_diagonal (b : Form) (x : ℍ[ℝ]) :
    starOne (fun _ => Matrix.diagonal ![4, 1, 1]) b 0 x = (1 / 2 : ℝ) • b 0 x ∧
      starOne (fun _ => Matrix.diagonal ![4, 1, 1]) b 1 x = (2 : ℝ) • b 1 x := by
  have hdet : (Matrix.diagonal ![(4 : ℝ), 1, 1]).det = 2 ^ 2 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    show (4 : ℝ) * 1 * 1 = 2 ^ 2
    norm_num
  have hinv : (Matrix.diagonal ![(4 : ℝ), 1, 1])⁻¹ = Matrix.diagonal ![1 / 4, 1, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  simp only [starOne, hdet, hinv, Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
  constructor
  · simp [Matrix.diagonal_apply, smul_smul]
    norm_num
  · simp [Matrix.diagonal_apply]

/-- The Hodge star on 2-forms for the metric `4 e¹ ⊗ e¹ + e² ⊗ e² + e³ ⊗ e³`: the Hodge star of
`e² ∧ e³` is `2 e¹` and that of `e³ ∧ e¹` is `e² / 2`. -/
theorem starTwo_diagonal (β : Form) (x : ℍ[ℝ]) :
    starTwo (fun _ => Matrix.diagonal ![4, 1, 1]) β 0 x = (2 : ℝ) • β 0 x ∧
      starTwo (fun _ => Matrix.diagonal ![4, 1, 1]) β 1 x = (1 / 2 : ℝ) • β 1 x := by
  have hdet : (Matrix.diagonal ![(4 : ℝ), 1, 1]).det = 2 ^ 2 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    show (4 : ℝ) * 1 * 1 = 2 ^ 2
    norm_num
  simp only [starTwo, hdet, Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)]
  constructor
  · simp [Matrix.diagonal_apply, smul_smul]
    norm_num
  · simp [Matrix.diagonal_apply]

/-! ### The extended Hessian -/

/-- For the round metric the extended Hessian is `(γ, b) ↦ (div_A b, curl_A b - d_A γ)`. -/
theorem extendedHessian_round (A : Form) (u : Pair) :
    extendedHessian (fun _ => 1) A u =
      (fun x => covDiv A u.2 x, fun a x => covCurl A u.2 a x - covDeriv A u.1 a x) := by
  simp only [extendedHessian, starOne_one, starTwo_one, Matrix.det_one, Real.sqrt_one, inv_one,
    one_smul]

/-- The extended Hessian of the zero pair is zero, for every metric and every connection. -/
theorem extendedHessian_zero (G : Gram) (A : Form) : extendedHessian G A 0 = 0 := by
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show (Real.sqrt (G x).det)⁻¹ • covDiv A (starOne G fun _ _ => (0 : ℍ[ℝ])) x = 0
    have h : starOne G (fun _ _ => (0 : ℍ[ℝ])) = fun _ _ => 0 := by
      funext a y
      simp [starOne]
    rw [h]
    simp only [covDiv, frameDeriv_const, Ring.lie_def, mul_zero, zero_mul, sub_self, add_zero,
      Finset.sum_const_zero, smul_zero]
  · show starTwo G (covCurl A fun _ _ => (0 : ℍ[ℝ])) a x -
      covDeriv A (fun _ => (0 : ℍ[ℝ])) a x = 0
    have h : covCurl A (fun _ _ => (0 : ℍ[ℝ])) = fun _ _ => 0 := by
      funext c y
      simp only [covCurl, frameDeriv_const, Ring.lie_def, mul_zero, zero_mul, sub_self,
        smul_zero, add_zero]
    rw [h]
    simp only [starTwo, covDeriv, frameDeriv_const, Ring.lie_def, mul_zero, zero_mul, sub_self,
      smul_zero, Finset.sum_const_zero, add_zero]

/-- At the left-invariant connection `c θ` the extended Hessian multiplies the Maurer-Cartan
form `θ`, with `θ(e_a) = u_a`, by `4 c - 2`: the curvature of `c θ` is `2 c (c - 1) θ`, with
derivative `4 c - 2` in `c`; at the trivial connection `θ` is an eigenvector of `* d` with
eigenvalue `-2`. -/
theorem extendedHessian_maurerCartan (c : ℝ) :
    extendedHessian (fun _ => 1) (fun b _ => c • imUnit b) (0, fun a _ => imUnit a) =
      (0, fun a _ => (4 * c - 2) • imUnit a) := by
  rw [extendedHessian_round]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show covDiv (fun b _ => c • imUnit b) (fun a _ => imUnit a) x = 0
    simp only [covDiv, frameDeriv_const, Ring.lie_def, smul_mul_assoc, mul_smul_comm, sub_self,
      add_zero, Finset.sum_const_zero]
  · show covCurl (fun b _ => c • imUnit b) (fun a _ => imUnit a) a x -
      covDeriv (fun b _ => c • imUnit b) (fun _ => (0 : ℍ[ℝ])) a x = (4 * c - 2) • imUnit a
    simp only [covCurl, covDeriv, frameDeriv_const, Ring.lie_def, smul_mul_assoc, mul_smul_comm,
      imUnit_mul_succ, imUnit_mul_pred, mul_zero, zero_mul, sub_self]
    module

/-- At the flat connection `θ` the extended Hessian takes a constant function `q` to minus its
covariant derivative, the 1-form with components `-[u_a, q]`. -/
theorem extendedHessian_const (q : ℍ[ℝ]) :
    extendedHessian (fun _ => 1) (fun b _ => imUnit b) (fun _ => q, 0) =
      (0, fun a _ => -⁅imUnit a, q⁆) := by
  rw [extendedHessian_round]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show covDiv (fun b _ => imUnit b) (fun _ _ => (0 : ℍ[ℝ])) x = 0
    simp only [covDiv, frameDeriv_const, Ring.lie_def, mul_zero, zero_mul, sub_self, add_zero,
      Finset.sum_const_zero]
  · show covCurl (fun b _ => imUnit b) (fun _ _ => (0 : ℍ[ℝ])) a x -
      covDeriv (fun b _ => imUnit b) (fun _ => q) a x = -⁅imUnit a, q⁆
    simp only [covCurl, covDeriv, frameDeriv_const, Ring.lie_def, mul_zero, zero_mul, sub_self,
      smul_zero, add_zero, zero_add, zero_sub]

/-- The value of the previous test for `q = j` in the direction `e₁`: it is `-[i, j] = -2 k`. -/
theorem extendedHessian_const_apply :
    (extendedHessian (fun _ => 1) (fun b _ => imUnit b) (fun _ => imUnit 1, 0)).2 0 1 =
      -((2 : ℝ) • imUnit 2) := by
  rw [extendedHessian_const]
  show -⁅imUnit 0, imUnit 1⁆ = -((2 : ℝ) • imUnit 2)
  have h := lie_imUnit 2
  rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at h
  rw [h]

/-- On the exact form `d(Re x) v`, with components `Re(x u_a) v`, the extended Hessian of the
trivial connection for the round metric is `(-3 Re(x) v, 0)`: the linear function `Re x` is an
eigenfunction of the Laplace operator of the round sphere with eigenvalue `3`, and the exterior
derivative of an exact form vanishes. -/
theorem extendedHessian_exact (v : ℍ[ℝ]) :
    extendedHessian (fun _ => 1) 0 (0, fun a y => (y * imUnit a).re • v) =
      (fun x => (-3 * x.re) • v, 0) := by
  rw [extendedHessian_round]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show covDiv 0 (fun a y => (y * imUnit a).re • v) x = (-3 * x.re) • v
    have h : ∀ a : Fin 3, (x * imUnit a * imUnit a).re = -x.re := by
      intro a
      rw [mul_assoc, imUnit_mul_self]
      simp
    simp only [covDiv, frameDeriv_mul_re_smul, h, Pi.zero_apply, Ring.lie_def, zero_mul,
      mul_zero, sub_self, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    module
  · show covCurl 0 (fun a y => (y * imUnit a).re • v) a x -
      covDeriv 0 (fun _ => (0 : ℍ[ℝ])) a x = 0
    simp only [covCurl, covDeriv, frameDeriv_mul_re_smul, frameDeriv_const, Pi.zero_apply,
      Ring.lie_def, zero_mul, mul_zero, sub_self, mul_assoc x, imUnit_mul_succ, imUnit_mul_pred,
      mul_neg, Quaternion.re_neg]
    module

/-- At the trivial connection, for the round metric, the multiples of the Maurer-Cartan form
are eigenvectors of the extended Hessian with eigenvalue `-2`. -/
theorem extendedHessian_smul_maurerCartan (c : ℝ) :
    extendedHessian (fun _ => 1) 0 (0, fun a _ => c • imUnit a) =
      (0, fun a _ => (-2 * c) • imUnit a) := by
  rw [extendedHessian_round]
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show covDiv 0 (fun a _ => c • imUnit a) x = 0
    simp only [covDiv, frameDeriv_const, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero,
      sub_self, add_zero, Finset.sum_const_zero]
  · show covCurl 0 (fun a _ => c • imUnit a) a x - covDeriv 0 (fun _ => (0 : ℍ[ℝ])) a x =
      (-2 * c) • imUnit a
    simp only [covCurl, covDeriv, frameDeriv_const, Pi.zero_apply, Ring.lie_def, zero_mul,
      mul_zero, sub_self]
    module

/-- The Hessian is the derivative of the curvature: `F_{A + b} = F_A + * d_A b + b ∧ b` for
differentiable forms, where for the round metric `* d_A b` is the second component of the
extended Hessian of `A` on `(0, b)`. -/
theorem curvatureForm_add_eq_extendedHessian (A b : Form) (a : Fin 3) (x : ℍ[ℝ])
    (hA : ∀ c, DifferentiableAt ℝ (A c) x) (hb : ∀ c, DifferentiableAt ℝ (b c) x) :
    curvatureForm (A + b) a x =
      curvatureForm A a x + (extendedHessian (fun _ => 1) A (0, b)).2 a x +
        ⁅b (a + 1) x, b (a + 2) x⁆ := by
  have hadd : ∀ c d, frameDeriv d (A c + b c) x = frameDeriv d (A c) x + frameDeriv d (b c) x :=
    fun c d => by
      rw [frameDeriv_eq_of_hasFDerivAt d ((hA c).hasFDerivAt.add (hb c).hasFDerivAt),
        frameDeriv_eq_of_hasFDerivAt d (hA c).hasFDerivAt,
        frameDeriv_eq_of_hasFDerivAt d (hb c).hasFDerivAt]
      rfl
  rw [extendedHessian_round]
  show curvatureForm (A + b) a x = curvatureForm A a x +
    (covCurl A b a x - covDeriv A (fun _ => (0 : ℍ[ℝ])) a x) + ⁅b (a + 1) x, b (a + 2) x⁆
  simp only [curvatureForm, covCurl, covDeriv, hadd, frameDeriv_const, Ring.lie_def, Pi.add_apply,
    mul_zero, zero_mul, sub_self, add_zero, sub_zero, smul_add]
  noncomm_ring

/-- For the metric `4 g` and the trivial connection the extended Hessian on the Maurer-Cartan
form is multiplication by `-1`: the operator `* d` on 1-forms scales by `1/2`. -/
theorem extendedHessian_four_maurerCartan :
    extendedHessian (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 (0, fun a _ => imUnit a) =
      (0, fun a _ => -imUnit a) := by
  have hdet : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8 ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_)
  · show (Real.sqrt ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det)⁻¹ •
      covDiv 0 (starOne (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        fun a _ => imUnit a) x = 0
    have h : starOne (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (fun a _ => imUnit a) =
        fun a _ => (2 : ℝ) • imUnit a := funext fun a => funext fun x => starOne_four _ a x
    rw [h]
    simp only [covDiv, frameDeriv_const, Pi.zero_apply, Ring.lie_def, zero_mul, mul_zero,
      sub_self, add_zero, Finset.sum_const_zero, smul_zero]
  · show starTwo (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
        (covCurl 0 fun a _ => imUnit a) a x - covDeriv 0 (fun _ => (0 : ℍ[ℝ])) a x = -imUnit a
    rw [starTwo_four]
    simp only [covCurl, covDeriv, frameDeriv_const, Pi.zero_apply, Ring.lie_def, zero_mul,
      mul_zero, sub_self]
    module

/-- For the metric `4 g` the divergence part of the extended Hessian scales by `1/4`: on the
exact form `d(Re x) v` it is `-(3/4) Re(x) v`. -/
theorem extendedHessian_four_exact (v x : ℍ[ℝ]) :
    (extendedHessian (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0
      (0, fun a y => (y * imUnit a).re • v)).1 x = (-(3 / 4) * x.re) • v := by
  have hdet : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det = 8 ^ 2 := by
    rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
    norm_num
  have h : starOne (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun a y => (y * imUnit a).re • v) = fun a y => (y * imUnit a).re • (2 : ℝ) • v := by
    funext a y
    rw [starOne_four, smul_comm]
  have h1 : ∀ a : Fin 3, (x * imUnit a * imUnit a).re = -x.re := by
    intro a
    rw [mul_assoc, imUnit_mul_self]
    simp
  show (Real.sqrt ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).det)⁻¹ •
    covDiv 0 (starOne (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      fun a y => (y * imUnit a).re • v) x = _
  rw [h, hdet, Real.sqrt_sq (show (0 : ℝ) ≤ 8 by norm_num)]
  simp only [covDiv, frameDeriv_mul_re_smul, h1, Pi.zero_apply, Ring.lie_def, zero_mul,
    mul_zero, sub_self, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

/-! ### The pointwise norm -/

/-- For the round metric the pointwise norm of a pair is the Euclidean norm of its four
components. -/
theorem pairNorm_one (u : Pair) (x : ℍ[ℝ]) :
    pairNorm (fun _ => 1) u x = Real.sqrt (‖u.1 x‖ ^ 2 + ∑ a, ‖u.2 a x‖ ^ 2) := by
  simp [pairNorm, Matrix.one_apply]

/-- The Maurer-Cartan form has constant norm `√3` for the round metric. -/
theorem pairNorm_maurerCartan (x : ℍ[ℝ]) :
    pairNorm (fun _ => 1) (0, fun a _ => imUnit a) x = Real.sqrt 3 := by
  rw [pairNorm_one]
  simp [norm_imUnit]

/-- For the metric `4 g` the norm of a 1-form is half its norm for `g`, and the norm of a
function is the same. -/
theorem pairNorm_four (γ : ℍ[ℝ] → ℍ[ℝ]) (b : Form) (x : ℍ[ℝ]) :
    pairNorm (fun _ => (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (γ, b) x =
      Real.sqrt (‖γ x‖ ^ 2 + (∑ a, ‖b a x‖ ^ 2) / 4) := by
  have hinv : ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))⁻¹ = (1 / 4 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  simp only [pairNorm, hinv]
  congr 2
  simp [Matrix.one_apply, Fin.sum_univ_three]
  ring

/-! ### Smooth orbifold pairs -/

/-- An example: the zero pair is a smooth orbifold pair for every metric and every
connection. -/
theorem isOrbifoldSmooth_zero (V : Set ℍ[ℝ]) (G : Gram) (A : Form) :
    IsOrbifoldSmooth V G A 0 := by
  refine ⟨contDiffOn_const, fun a => contDiffOn_const, fun x _ => ⟨rfl, fun a => rfl⟩,
    fun l => ⟨0, fun x _ => ?_⟩⟩
  have h : (extendedHessian G A)^[l] 0 = 0 := Function.iterate_fixed (extendedHessian_zero G A) l
  rw [h]
  simp [pairNorm]

/-- An example: on the whole sphere, for the round metric and the trivial connection, the
Maurer-Cartan form is a smooth orbifold pair; the `l`-th iterate of the extended Hessian on it
is `(-2)^l` times the form, of norm `2^l √3`. -/
theorem isOrbifoldSmooth_maurerCartan :
    IsOrbifoldSmooth (sphere 0 1) (fun _ => 1) 0 (0, fun a _ => imUnit a) := by
  refine ⟨contDiffOn_const, fun a => contDiffOn_const, fun x _ => ⟨rfl, fun a => re_imUnit a⟩,
    fun l => ⟨2 ^ l * Real.sqrt 3, fun x _ => ?_⟩⟩
  have h : ∀ l : ℕ, (extendedHessian (fun _ => 1) 0)^[l] (0, fun a _ => imUnit a) =
      (0, fun a _ => ((-2) ^ l : ℝ) • imUnit a) := by
    intro l
    induction l with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, extendedHessian_smul_maurerCartan, pow_succ]
      congr 1
      funext a y
      congr 1
      ring
  rw [h, pairNorm_one]
  have e : ∀ a : Fin 3, ‖((-2) ^ l : ℝ) • imUnit a‖ ^ 2 = (2 ^ l) ^ 2 := by
    intro a
    rw [norm_smul, norm_imUnit, mul_one, Real.norm_eq_abs, sq_abs, ← pow_mul, ← pow_mul,
      mul_comm, pow_mul, neg_sq, ← pow_mul]
  simp only [e, Pi.zero_apply, norm_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [show (0 : ℝ) ^ 2 + 3 • (2 ^ l) ^ 2 = (2 ^ l) ^ 2 * 3 by simp; ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- What fails: a pair whose function has a real part is not a smooth orbifold pair; the
sections take values in the Lie algebra, the imaginary quaternions. -/
theorem not_isOrbifoldSmooth_one {V : Set ℍ[ℝ]} (hV : V.Nonempty) (G : Gram) (A : Form) :
    ¬ IsOrbifoldSmooth V G A (fun _ => 1, 0) := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨x, hx⟩ := hV
  exact one_ne_zero (h x hx).1

/-- What fails: on the complement of the Hopf link with its arc, the pair with the function
`|z₂|⁻¹ i`, which is smooth there with imaginary values but unbounded near the circle `z₂ = 0`,
is not a smooth orbifold pair, whatever the metric and the connection. -/
theorem not_isOrbifoldSmooth_inv (G : Gram) (A : Form) :
    ¬ IsOrbifoldSmooth greatHopf.complement G A (fun x => ‖coordTwo x‖⁻¹ • imUnit 0, 0) := by
  rintro ⟨-, -, -, h⟩
  obtain ⟨C, hC⟩ := h 0
  have hpi := Real.one_le_pi_div_two
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 / (|C| + 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    positivity
  have hr1 : r ≤ 1 / 2 := by
    rw [hr, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [abs_nonneg C]
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi hr0 (by linarith)
  have hle : Real.sin r ≤ r := Real.sin_le hr0.le
  have hx := hC (nearPoint r) (nearPoint_mem_complement hr0 (by linarith))
  have e : pairNorm G ((extendedHessian G A)^[0] (fun x => ‖coordTwo x‖⁻¹ • imUnit 0, 0))
      (nearPoint r) = (Real.sin r)⁻¹ := by
    simp only [Function.iterate_zero, id, pairNorm, Pi.zero_apply, inner_zero_left, mul_zero,
      Finset.sum_const_zero, add_zero, norm_smul, norm_imUnit, mul_one, norm_inv,
      norm_coordTwo_nearPoint hs.le, Real.norm_eq_abs, abs_of_pos hs]
    rw [Real.sqrt_sq (inv_nonneg.2 hs.le)]
  rw [e] at hx
  have h2 : |C| + 2 ≤ (Real.sin r)⁻¹ := by
    have h3 : r⁻¹ ≤ (Real.sin r)⁻¹ := inv_anti₀ hs hle
    have h4 : r⁻¹ = |C| + 2 := by rw [hr, one_div, inv_inv]
    rw [h4] at h3
    exact h3
  linarith [le_abs_self C]

end

end OrbifoldSanity

end SingularInstanton
