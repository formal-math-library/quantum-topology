/-
Endomorphisms of complex three-space acting on complex four-space.
-/
import Canon.Lemmas.Bordism.P1.ComplexForm

/-!
# Endomorphisms of `ℂ³` acting on `ℂ⁴`

An endomorphism of `ℂ³` acts on `ℂ⁴ = ℂ × ℂ³` by zero on the first factor, and by the identity
there after addition of the projection.  A vector of `ℂ⁴` has a real and an imaginary part in the
model space of a bounding manifold.

## Main definitions

* `BordismB.mulI`: the multiplication by `i`.
* `BordismB.blockEnd`: the action which is zero on the first factor.
* `BordismB.extendEnd`: the action which is the identity on the first factor.
* `BordismB.modelCoord`: the coordinates of a vector of the model space.
* `BordismB.partVec`: the vector of the model space with given parts of complex coordinates.
-/

open Set Filter Module Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB

/-- Multiplication by `i`. -/
def mulI (n : ℕ) : ComplexEnd n := matrixEnd n (Complex.I • 1)

/-- The value of the multiplication. -/
theorem mulI_apply {n : ℕ} (c : Fin n → ℂ) : mulI n c = Complex.I • c := by
  rw [mulI, matrixEnd_apply, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- The endomorphism of a complex matrix commutes with the multiplication by `i`. -/
theorem commute_mulI_matrixEnd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Commute (mulI n) (matrixEnd n A) := by
  rw [Commute, SemiconjBy, mulI, ← matrixEnd_mul, ← matrixEnd_mul, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one]

/-- The inclusion of `ℂ³` in `ℂ⁴` as the last three coordinates. -/
def lastIncl : (Fin 3 → ℂ) →L[ℝ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => Fin.cons 0 c
      map_add' := fun c d => funext fun i => by cases i using Fin.cases <;> simp
      map_smul' := fun r c => funext fun i => by cases i using Fin.cases <;> simp }

/-- The last three coordinates. -/
def lastProj : (Fin 4 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c i => c i.succ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- The value of the inclusion. -/
theorem lastIncl_apply (c : Fin 3 → ℂ) : lastIncl c = Fin.cons 0 c := rfl

/-- The value of the projection. -/
theorem lastProj_apply (c : Fin 4 → ℂ) (i : Fin 3) : lastProj c i = c i.succ := rfl

/-- An endomorphism of `ℂ³` acting on `ℂ⁴`, zero on the first coordinate. -/
def blockEnd : ComplexEnd 3 →L[ℝ] ComplexEnd 4 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => lastIncl.comp (X.comp lastProj)
      map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => map_add lastIncl _ _
      map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => map_smul lastIncl _ _ }

/-- The value of the action. -/
theorem blockEnd_apply (X : ComplexEnd 3) (c : Fin 4 → ℂ) :
    blockEnd X c = lastIncl (X (lastProj c)) := rfl

/-- The action is multiplicative. -/
theorem blockEnd_mul (X Y : ComplexEnd 3) : blockEnd (X * Y) = blockEnd X * blockEnd Y := rfl

/-- The trace of the action. -/
theorem reTrace_blockEnd (X : ComplexEnd 3) : reTrace 4 (blockEnd X) = reTrace 3 X :=
  congrArg ((1 / 2 : ℝ) * ·)
    (LinearMap.trace_comp_comm' (lastIncl : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 4 → ℂ))
      ((X : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)).comp (lastProj : (Fin 4 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ)))).symm

/-- The action commutes with the multiplication by `i` when the endomorphism does. -/
theorem commute_blockEnd {X : ComplexEnd 3} (h : Commute (mulI 3) X) :
    Commute (mulI 4) (blockEnd X) := by
  have h1 : ∀ c, Complex.I • lastIncl c = lastIncl (Complex.I • c) := fun c =>
    funext fun i => by cases i using Fin.cases <;> simp [lastIncl_apply]
  refine ContinuousLinearMap.ext fun c => ?_
  have h2 := DFunLike.congr_fun h.eq (lastProj c)
  simp only [mul_apply_eq_comp, mulI_apply, blockEnd_apply] at h2 ⊢
  rw [h1, h2]
  rfl

/-- An endomorphism of `ℂ³` acting on `ℂ⁴`, the identity on the first coordinate. -/
def extendEnd (X : ComplexEnd 3) : ComplexEnd 4 := 1 - blockEnd 1 + blockEnd X

/-- The value of the action. -/
theorem extendEnd_apply (X : ComplexEnd 3) (a : ℂ) (c : Fin 3 → ℂ) :
    extendEnd X (Fin.cons a c) = Fin.cons a (X c) := by
  show Fin.cons a c - lastIncl (lastProj (Fin.cons a c)) +
    lastIncl (X (lastProj (Fin.cons a c))) = _
  funext i
  cases i using Fin.cases with
  | zero => simp [lastIncl_apply]
  | succ k =>
    simp [lastIncl_apply, lastProj_apply]
    rfl

/-- The extended action on the action which is zero on the first coordinate. -/
theorem extendEnd_mul_blockEnd (X Y : ComplexEnd 3) :
    extendEnd X * blockEnd Y = blockEnd (X * Y) := by
  rw [extendEnd, add_mul, sub_mul, ← blockEnd_mul, ← blockEnd_mul, one_mul, one_mul, sub_self,
    zero_add]

/-- The extended action of a unit is a unit. -/
theorem isUnit_extendEnd {X : ComplexEnd 3} (h : IsUnit X) : IsUnit (extendEnd X) := by
  have hm : ∀ X Y : ComplexEnd 3, extendEnd X * extendEnd Y = extendEnd (X * Y) := fun X Y => by
    have h1 : extendEnd X * extendEnd Y = extendEnd X * 1 - extendEnd X * blockEnd 1 +
      extendEnd X * blockEnd Y := by
      rw [← mul_sub, ← mul_add]
      rfl
    rw [h1, extendEnd_mul_blockEnd, extendEnd_mul_blockEnd, mul_one, mul_one, extendEnd, extendEnd]
    abel
  have h1 : extendEnd 1 = 1 := by rw [extendEnd, sub_add_cancel]
  obtain ⟨u, rfl⟩ := h
  exact ⟨⟨extendEnd u, extendEnd ↑u⁻¹, by rw [hm, Units.mul_inv, h1],
    by rw [hm, Units.inv_mul, h1]⟩, rfl⟩

/-- The extended action commutes with the multiplication by `i` when the endomorphism does. -/
theorem commute_extendEnd {X : ComplexEnd 3} (h : Commute (mulI 3) X) :
    Commute (mulI 4) (extendEnd X) :=
  ((Commute.one_right _).sub_right (commute_blockEnd (Commute.one_right _))).add_right
    (commute_blockEnd h)

/-- The derivative of the extended action. -/
theorem hasFDerivAt_extendEnd (X : ComplexEnd 3) : HasFDerivAt extendEnd blockEnd X :=
  blockEnd.hasFDerivAt.const_add _

/-- The extended action is smooth. -/
theorem contDiff_extendEnd : ContDiff ℝ ∞ extendEnd := contDiff_const.add blockEnd.contDiff

/-- The coordinates of a vector of the model space, as complex numbers. -/
def modelCoord : BoundingModel →L[ℝ] (Fin 4 → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => (boundingBasis.repr v i : ℂ)
      map_add' := fun v w => funext fun i => by simp
      map_smul' := fun r v => funext fun i => by simp }

/-- The values of the coordinates. -/
theorem modelCoord_apply (v : BoundingModel) (i : Fin 4) :
    modelCoord v i = (boundingBasis.repr v i : ℂ) := rfl

/-- The vector of the model space whose coordinates are the values of `φ` at the complex numbers
`c`. -/
def partVec (φ : ℂ →L[ℝ] ℝ) : (Fin 4 → ℂ) →L[ℝ] BoundingModel :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c => ∑ i, φ (c i) • boundingBasis i
      map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp only [Pi.smul_apply, map_smul, smul_assoc, RingHom.id_apply, Finset.smul_sum] }

/-- The coordinates of the vector. -/
theorem modelCoord_partVec (φ : ℂ →L[ℝ] ℝ) (c : Fin 4 → ℂ) (i : Fin 4) :
    modelCoord (partVec φ c) i = (φ (c i) : ℂ) := by
  rw [modelCoord_apply]
  exact congrArg (fun r : ℝ => (r : ℂ)) (congrFun (boundingBasis.repr_sum_self fun i => φ (c i)) i)

/-- A complex vector from its real and imaginary parts. -/
theorem modelCoord_add_modelCoord (c : Fin 4 → ℂ) :
    modelCoord (partVec Complex.reCLM c) +
      Complex.I • modelCoord (partVec Complex.imCLM c) = c := by
  funext i
  rw [Pi.add_apply, Pi.smul_apply, modelCoord_partVec, modelCoord_partVec, smul_eq_mul, mul_comm]
  exact Complex.re_add_im (c i)

/-- The endomorphism of the model space given by a part of an endomorphism of `ℂ⁴`. -/
def partEnd (φ : ℂ →L[ℝ] ℝ) (X : ComplexEnd 4) : BoundingModel →L[ℝ] BoundingModel :=
  (partVec φ).comp (X.comp modelCoord)

/-- The complexification acts on real vectors as the endomorphism. -/
theorem complexify_modelCoord (a : ℂ) (X : BoundingModel →L[ℝ] BoundingModel) (v : BoundingModel) :
    complexifyMul a X (modelCoord v) = a • modelCoord (X v) := by
  rw [complexifyMul_apply, matrixEnd_apply, Matrix.smul_mulVec]
  congr 1
  funext i
  have h := LinearMap.toMatrix_mulVec_repr boundingBasis boundingBasis
    (X : BoundingModel →ₗ[ℝ] BoundingModel) v
  have h' := congrArg (fun r : ℝ => (r : ℂ)) (congrFun h i)
  refine Eq.trans ?_ h'
  simp [Matrix.mulVec, dotProduct, complexMatrix, modelCoord_apply]

/-- **A complex-linear endomorphism from its real and imaginary parts.** -/
theorem complexify_partEnd {X : ComplexEnd 4} (h : Commute (mulI 4) X) :
    complexify (partEnd Complex.reCLM X) + complexifyMul Complex.I (partEnd Complex.imCLM X) =
      X := by
  set Y := complexify (partEnd Complex.reCLM X) +
    complexifyMul Complex.I (partEnd Complex.imCLM X) with hY
  have hYI : Commute (mulI 4) Y := by
    rw [hY, complexifyMul_apply, complexifyMul_apply, ← map_add]
    exact commute_mulI_matrixEnd _
  have hreal : ∀ v, Y (modelCoord v) = X (modelCoord v) := fun v => by
    rw [hY, add_apply, complexify_modelCoord, complexify_modelCoord, one_smul]
    exact modelCoord_add_modelCoord _
  refine ContinuousLinearMap.ext fun c => ?_
  have h1 : ∀ d, X (Complex.I • d) = Complex.I • X d := fun d => by
    have := DFunLike.congr_fun h.eq d
    simpa only [mul_apply_eq_comp, mulI_apply] using this.symm
  have h2 : ∀ d, Y (Complex.I • d) = Complex.I • Y d := fun d => by
    have := DFunLike.congr_fun hYI.eq d
    simpa only [mul_apply_eq_comp, mulI_apply] using this.symm
  rw [← modelCoord_add_modelCoord c, map_add, map_add, h1, h2, hreal, hreal]

end BordismB

end
