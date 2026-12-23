/-
Forms on hyperbolic 3-space invariant under a group of isometries.
-/
import Canon.Hyperbolic.Manifold
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.VectorCalculus
import Canon.Lemmas.Hyperbolic.MoebiusDerivative
import Mathlib.LinearAlgebra.Determinant

/-!
# Invariant forms

An isometry of hyperbolic 3-space pulls the components of a 1-form back by its Jacobian matrix in
the coordinates `(x, y, t)`. Hence the triple product of three invariant 1-forms changes by the
Jacobian determinant, which for a Möbius transformation is the cube of the ratio of the heights.

## Main definitions and results

* `FiniteTypeFoundations.jacobian`: the Jacobian matrix.
* `FiniteTypeFoundations.det_jacobian_moebius`: its determinant.
* `FiniteTypeFoundations.IsInvariantForm`: invariance of a 1-form.
* `FiniteTypeFoundations.t_pow_three_mul_triple_eq`: triple products of invariant forms.
-/

noncomputable section

open Matrix Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups

namespace FiniteTypeFoundations

/-- The coordinates of a vector on the three axes. -/
def axisCoord : (ℂ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun v := ![v.1.re, v.1.im, v.2]
  invFun c := (⟨c 0, c 1⟩, c 2)
  map_add' v w := by ext i; fin_cases i <;> simp
  map_smul' r v := by ext i; fin_cases i <;> simp
  left_inv v := by simp
  right_inv c := by ext i; fin_cases i <;> simp

/-- A vector is the combination of the axes by its coordinates. -/
theorem sum_axisCoord_smul (v : ℂ × ℝ) : ∑ i, axisCoord v i • coordAxis i = v := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
    simp [Fin.sum_univ_three, axisCoord, coordAxis]

/-- The matrix of a linear map of `ℂ × ℝ` in the axes. -/
def axisMatrix (D : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => axisCoord (D (coordAxis j)) i

/-- The components of a composite. -/
theorem covector_comp (L : (ℂ × ℝ) →L[ℝ] ℂ) (D : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) :
    covector (L.comp D) = covector L ᵥ* (axisMatrix D).map Complex.ofReal := by
  funext j
  conv_lhs => rw [covector, ContinuousLinearMap.comp_apply, ← sum_axisCoord_smul (D (coordAxis j))]
  simp [map_sum, Matrix.vecMul, dotProduct, covector, axisMatrix, Complex.real_smul, mul_comm]

/-- The determinant in the axes. -/
theorem det_axisMatrix (D : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ)) : (axisMatrix D).det = D.det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.ofEquivFun axisCoord)]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, axisMatrix, Matrix.of_apply]
  simp only [Module.Basis.ofEquivFun_repr_apply, Module.Basis.coe_ofEquivFun,
    ContinuousLinearMap.coe_coe]
  rw [show axisCoord.symm (Pi.single j 1) = coordAxis j from ?_]
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> fin_cases j <;> simp [axisCoord, coordAxis]

/-- The Jacobian matrix of an isometry at a point. -/
def jacobian (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  (axisMatrix (fderiv ℝ (coordinateMap f) (coords p))).map Complex.ofReal

/-- The differential of a function composed with an isometry. -/
theorem gradient_comp (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace)
    {u : ℂ × ℝ → ℂ} (hu : DifferentiableAt ℝ u (coords (f p))) :
    gradient (fun x => u (coordinateMap f x)) (coords p) =
      gradient u (coords (f p)) ᵥ* jacobian f p := by
  have h := fderiv_comp (f := coordinateMap f) (g := u) (coords p)
    (by rwa [coordinateMap_coords]) (differentiableAt_coordinateMap f p)
  rw [coordinateMap_coords] at h
  exact (congrArg covector h).trans (covector_comp _ _)

/-- The square of the determinant of the differential of an isometry. -/
theorem det_axisMatrix_sq (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (p : UpperHalfSpace) :
    (axisMatrix (fderiv ℝ (coordinateMap f) (coords p))).det ^ 2 = (((f p).t / p.t) ^ 2) ^ 3 := by
  set D := fderiv ℝ (coordinateMap f) (coords p)
  have h : (axisMatrix D)ᵀ * axisMatrix D = ((f p).t / p.t) ^ 2 • (1 : Matrix _ _ ℝ) := by
    ext i j
    have hij := inner_fderiv_coordinateMap f p (coordAxis i) (coordAxis j)
    have ht := p.t_pos.ne'
    have e : ((coordAxis i).1 * (starRingEnd ℂ) (coordAxis j).1).re +
        (coordAxis i).2 * (coordAxis j).2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      fin_cases i <;> fin_cases j <;> simp [coordAxis]
    rw [e] at hij
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      axisMatrix, Matrix.of_apply, Fin.sum_univ_three]
    simp only [axisCoord, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at hij
    field_simp
    linear_combination hij
  have := congrArg Matrix.det h
  simpa [Matrix.det_mul, Matrix.det_transpose, sq] using this

/-- **The Jacobian determinant of a Möbius transformation.** -/
theorem det_jacobian_moebius (A : SL(2, ℂ)) (p : UpperHalfSpace) :
    (jacobian (moebius A) p).det = (((moebius A p).t / p.t : ℝ) : ℂ) ^ 3 := by
  have hpos : 0 < (axisMatrix (fderiv ℝ (coordinateMap (moebius A)) (coords p))).det :=
    (det_axisMatrix _).symm ▸ det_fderiv_moebius_pos A p
  have hd := det_axisMatrix_sq (moebius A) p
  rw [← pow_mul, show 2 * 3 = 3 * 2 from rfl, pow_mul] at hd
  have he := (pow_left_inj₀ hpos.le
    (pow_nonneg (div_nonneg (moebius A p).t_pos.le p.t_pos.le) 3) two_ne_zero).1 hd
  show ((axisMatrix _).map Complex.ofRealHom).det = _
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, he]
  simp

/-- The Jacobian determinant of an orientation preserving isometry. -/
theorem det_jacobian {f : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hf : f ∈ moebius.range)
    (p : UpperHalfSpace) : (jacobian f p).det = (((f p).t / p.t : ℝ) : ℂ) ^ 3 := by
  obtain ⟨A, rfl⟩ := MonoidHom.mem_range.1 hf
  exact det_jacobian_moebius A p

/-- A 1-form, given by its components, is invariant under a group of isometries. -/
def IsInvariantForm (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (α : ℂ × ℝ → Fin 3 → ℂ) : Prop :=
  ∀ γ ∈ Γ, ∀ p, α (coords (γ p)) ᵥ* jacobian γ p = α (coords p)

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {α β : ℂ × ℝ → Fin 3 → ℂ}

/-- Sums of invariant forms. -/
theorem IsInvariantForm.add (hα : IsInvariantForm Γ α) (hβ : IsInvariantForm Γ β) :
    IsInvariantForm Γ fun x => α x + β x := fun γ hγ p => by
  simp only [add_vecMul, hα γ hγ p, hβ γ hγ p]

/-- Differences of invariant forms. -/
theorem IsInvariantForm.sub (hα : IsInvariantForm Γ α) (hβ : IsInvariantForm Γ β) :
    IsInvariantForm Γ fun x => α x - β x := fun γ hγ p => by
  simp only [sub_vecMul, hα γ hγ p, hβ γ hγ p]

/-- Products of invariant functions and invariant forms. -/
theorem IsInvariantForm.smul (hα : IsInvariantForm Γ α) {u : ℂ × ℝ → ℂ}
    (hu : ∀ γ ∈ Γ, ∀ p, u (coords (γ p)) = u (coords p)) :
    IsInvariantForm Γ fun x => u x • α x := fun γ hγ p => by
  simp only [smul_vecMul, hα γ hγ p, hu γ hγ p]

/-- Conjugates of invariant forms. -/
theorem IsInvariantForm.conj (hα : IsInvariantForm Γ α) :
    IsInvariantForm Γ fun x i => starRingEnd ℂ (α x i) := fun γ hγ p => by
  funext j
  have h := congrArg (starRingEnd ℂ) (congrFun (hα γ hγ p) j)
  simpa [Matrix.vecMul, dotProduct, jacobian] using h

/-- The differential of an invariant function is invariant. -/
theorem IsInvariantForm.gradient {u : ℂ × ℝ → ℂ}
    (hd : ∀ p : UpperHalfSpace, DifferentiableAt ℝ u (coords p))
    (hu : ∀ γ ∈ Γ, ∀ p, u (coords (γ p)) = u (coords p)) :
    IsInvariantForm Γ (FiniteTypeFoundations.gradient u) := fun γ hγ p => by
  rw [← gradient_comp γ p (hd _)]
  refine congrArg covector (Filter.EventuallyEq.fderiv_eq ?_)
  filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
    (show (0 : ℝ) < (coords p).2 from p.t_pos)] with y hy
  show u (coordinateMap γ y) = u y
  rw [coordinateMap, dif_pos hy, hu γ hγ]
  rfl

/-- Pullback scales a triple product by the determinant. -/
theorem triple_vecMul (a b c : Fin 3 → ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) :
    (a ᵥ* M) ⬝ᵥ ((b ᵥ* M) ⨯₃ (c ᵥ* M)) = M.det * (a ⬝ᵥ (b ⨯₃ c)) := by
  rw [triple_product_eq_det, triple_product_eq_det]
  show (Matrix.of ![a ᵥ* M, b ᵥ* M, c ᵥ* M]).det = M.det * (Matrix.of ![a, b, c]).det
  rw [mul_comm, ← Matrix.det_mul]
  congr 1
  ext i j
  fin_cases i <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

/-- **The triple product of invariant forms, times the cube of the height, is invariant.** -/
theorem t_pow_three_mul_triple_eq {γ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hf : γ ∈ moebius.range) {p : UpperHalfSpace} {a b c a' b' c' : Fin 3 → ℂ}
    (ha : a' ᵥ* jacobian γ p = a) (hb : b' ᵥ* jacobian γ p = b) (hc : c' ᵥ* jacobian γ p = c) :
    ((γ p).t : ℂ) ^ 3 * (a' ⬝ᵥ (b' ⨯₃ c')) = (p.t : ℂ) ^ 3 * (a ⬝ᵥ (b ⨯₃ c)) := by
  have ht : (p.t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p.t_pos.ne'
  rw [← ha, ← hb, ← hc, triple_vecMul, det_jacobian hf]
  push_cast
  field_simp

end FiniteTypeFoundations

end
