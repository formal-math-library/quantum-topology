import Canon.Geometry.Manifold.VectorBundle.Connection.VectorCalculus
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Bundle
open scoped Manifold InnerProductSpace

noncomputable section

namespace VectorCalculusSanity

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- A section of the tangent bundle of Euclidean three-space that is differentiable as a section
is differentiable as a map. -/
theorem differentiableAt_of_mdifferentiableAt {σ : Π x : E3, TangentSpace 𝓘(ℝ, E3) x} {x : E3}
    (h : MDiffAt (T% σ) x) : DifferentiableAt ℝ (fun y => (σ y : E3)) x := by
  rw [mdifferentiableAt_section] at h
  simp only [trivializationAt_model_space_apply] at h
  exact mdifferentiableAt_iff_differentiableAt.mp h

/-- On Euclidean three-space the manifold derivative of a function is its derivative. -/
theorem mvfderiv_eq_fderiv (g : E3 → ℝ) (x : E3) :
    mvfderiv 𝓘(ℝ, E3) g x = fderiv ℝ g x := by
  rw [mvfderiv, mfderiv_eq_fderiv]
  rfl

/-- The flat connection `∇_v σ = dσ(v)` on the tangent bundle of Euclidean three-space. -/
def flat : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 => TangentSpace 𝓘(ℝ, E3) x) where
  toFun σ x := fderiv ℝ (fun y => (σ y : E3)) x
  isCovariantDerivativeOnUniv :=
    { add := fun {σ σ' x} hσ hσ' _ =>
        fderiv_add (differentiableAt_of_mdifferentiableAt hσ)
          (differentiableAt_of_mdifferentiableAt hσ')
      leibniz := fun {σ g x} hσ hg _ => by
        have hσ' := differentiableAt_of_mdifferentiableAt hσ
        have hg' : DifferentiableAt ℝ g x := mdifferentiableAt_iff_differentiableAt.mp hg
        refine (fderiv_smul hg' hσ').trans ?_
        congr 2
        exact (mvfderiv_eq_fderiv g x).symm }

/-- The flat connection is the derivative of the section as a map. -/
theorem flat_apply (σ : Π x : E3, TangentSpace 𝓘(ℝ, E3) x) (x : E3) :
    flat σ x = fderiv ℝ (fun y => (σ y : E3)) x := rfl

/-- Every tangent space of Euclidean three-space is three-dimensional. -/
instance instFactFinrankTangentSpace (x : E3) :
    Fact (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E3) x) = 3) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The standard orientation of Euclidean three-space, on every tangent space. -/
def stdOrientation : Π x : E3, Orientation ℝ (TangentSpace 𝓘(ℝ, E3) x) (Fin 3) :=
  fun _ => (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

/-- The positively oriented orthonormal frame of `T_x` in which the curl is computed. -/
def frame (x : E3) : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) x) :=
  (stdOrientation x).finOrthonormalBasis three_pos Fact.out

/-- The radial vector field `X(v) = v`. -/
def radial : Π x : E3, TangentSpace 𝓘(ℝ, E3) x := fun v => v

/-- The covariant derivative of the radial field is the identity of every tangent space. -/
theorem flat_radial (x : E3) :
    flat radial x = ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E3) x) := by
  rw [flat_apply]
  exact fderiv_fun_id

/-- The source's formula `Σ ∇_{eᵢ} X · eᵢ`, in every orthonormal basis of the tangent space,
gives `3` for the radial field. A step of `divergence_radial`. -/
theorem sum_inner_radial (x : E3) (b : OrthonormalBasis (Fin 3) ℝ (TangentSpace 𝓘(ℝ, E3) x)) :
    ∑ i, ⟪flat radial x (b i), b i⟫_ℝ = 3 := by
  simp [flat_radial]

/-- The radial field has divergence `3`, the dimension: `trace ∇X = trace id`. A determinant or a
sum of off-diagonal entries would give `1` or `0`. -/
theorem divergence_radial (x : E3) : flat.divergence radial x = 3 := by
  rw [flat.divergence_eq_sum_inner radial x (frame x)]
  exact sum_inner_radial x (frame x)

/-- The radial field has curl `0`: its covariant derivative is symmetric. -/
theorem curl_radial (x : E3) : flat.curl stdOrientation radial x = 0 := by
  rw [CovariantDerivative.curl, flat_radial]
  simp [Orientation.curl]

/-- The unit rotation about `e₂` of `T_x`: `v ↦ ⟪e₀, v⟫ e₁ − ⟪e₁, v⟫ e₀`. -/
def rotation (x : E3) : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] TangentSpace 𝓘(ℝ, E3) x :=
  (innerSL ℝ (frame x 0)).smulRight (frame x 1) - (innerSL ℝ (frame x 1)).smulRight (frame x 0)

/-- The linear vector field `y ↦ R y` for the rotation `R` of `T_x`. -/
def rotationField (x : E3) : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y => rotation x y

/-- The covariant derivative of the linear field of a rotation `R` is `R`. -/
theorem flat_rotationField (x : E3) : flat (rotationField x) x = rotation x := by
  rw [flat_apply]
  exact (rotation x).fderiv

/-- The rotation field has curl `2 e₂` at `x`, computed in the frame that defines the curl.
Dropping the factor or the sign of the frame formula would give `e₂` or `-2 e₂`. -/
theorem curl_rotationField (x : E3) :
    flat.curl stdOrientation (rotationField x) x = (2 : ℝ) • frame x 2 := by
  rw [CovariantDerivative.curl, flat_rotationField]
  simp [Orientation.curl, Fin.sum_univ_three, rotation, frame, inner_sub_left,
    OrthonormalBasis.inner_eq_ite]
  norm_num

/-- The rotation field has divergence `0`: a rotation is trace free. -/
theorem divergence_rotationField (x : E3) : flat.divergence (rotationField x) x = 0 := by
  rw [flat.divergence_eq_sum_inner (rotationField x) x (frame x), flat_rotationField]
  simp [Fin.sum_univ_three, rotation, innerSL_apply_apply, inner_sub_left,
    OrthonormalBasis.inner_eq_ite]

/-- The rotation field has non-zero curl, while the radial field has curl `0`. -/
theorem curl_rotationField_ne_zero (x : E3) :
    flat.curl stdOrientation (rotationField x) x ≠ 0 := by
  rw [curl_rotationField]
  exact smul_ne_zero two_ne_zero ((frame x).orthonormal.ne_zero 2)

/-- The standard orthonormal basis `e₀, e₁, e₂` of Euclidean three-space. -/
local notation "b3" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The inner product of a tangent space of Euclidean three-space is the Euclidean one. -/
theorem inner_tangentSpace (x : E3) (u v : TangentSpace 𝓘(ℝ, E3) x) :
    ⟪u, v⟫_ℝ = @inner ℝ E3 _ u v := rfl

/-- The standard global orthonormal frame `e₀, e₁, e₂` of Euclidean three-space, as three
constant vector fields. -/
def stdFrame (i : Fin 3) : Π x : E3, TangentSpace 𝓘(ℝ, E3) x := fun _ => b3 i

/-- The coefficients 11.11 as a tensor: `σ ↦ (v ↦ Γ(v, σ))` with `Γ(e₁, e₀) = e₁`,
`Γ(e₁, e₁) = −e₀`, `Γ(e₂, e₀) = e₂`, `Γ(e₂, e₂) = −e₀` and all other `Γ(eᵢ, eⱼ) = 0`. -/
def horoGamma (x : E3) : TangentSpace 𝓘(ℝ, E3) x →L[ℝ] TangentSpace 𝓘(ℝ, E3) x →L[ℝ]
    TangentSpace 𝓘(ℝ, E3) x :=
  (innerSL ℝ (b3 0)).smulRight
      ((innerSL ℝ (b3 1)).smulRight (b3 1) + (innerSL ℝ (b3 2)).smulRight (b3 2))
    - (innerSL ℝ (b3 1)).smulRight ((innerSL ℝ (b3 1)).smulRight (b3 0))
    - (innerSL ℝ (b3 2)).smulRight ((innerSL ℝ (b3 2)).smulRight (b3 0))

/-- The standard frame is orthonormal at every point. -/
theorem stdFrame_orthonormal (x : E3) : Orthonormal ℝ fun i => stdFrame i x := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_tangentSpace]
  simp [stdFrame, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]

/-- The inner products of the frame fields. -/
theorem inner_stdFrame (x : E3) (i j : Fin 3) :
    ⟪stdFrame i x, stdFrame j x⟫_ℝ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (stdFrame_orthonormal x) i j

/-- The standard frame spans every tangent space. -/
theorem stdFrame_span (x : E3) : ⊤ ≤ Submodule.span ℝ (Set.range fun i => stdFrame i x) :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.span_eq.ge

/-- The tensor `Γ` in the frame: `Γ(v, σ) = σ₀ (v₁ e₁ + v₂ e₂) − σ₁ v₁ e₀ − σ₂ v₂ e₀`, with
`σₖ = eₖ · σ`. -/
theorem horoGamma_apply (x : E3) (σ v : TangentSpace 𝓘(ℝ, E3) x) :
    horoGamma x σ v = ⟪b3 0, σ⟫_ℝ • (⟪b3 1, v⟫_ℝ • b3 1 + ⟪b3 2, v⟫_ℝ • b3 2)
      - ⟪b3 1, σ⟫_ℝ • ⟪b3 1, v⟫_ℝ • b3 0 - ⟪b3 2, σ⟫_ℝ • ⟪b3 2, v⟫_ℝ • b3 0 := by
  rfl

/-- The connection `∇_v σ = dσ(v) + Γ(v, σ)` on the tangent bundle of Euclidean three-space whose
coefficients in the standard frame are the source's 11.11 (`horoCov_coefficients`); they do not
all vanish, `∇_{e₁} e₀ = e₁`. -/
def horoCov : CovariantDerivative 𝓘(ℝ, E3) E3 (fun x : E3 => TangentSpace 𝓘(ℝ, E3) x) where
  toFun σ x := flat σ x + horoGamma x (σ x)
  isCovariantDerivativeOnUniv :=
    flat.isCovariantDerivativeOnUniv.add_one_form horoGamma

/-- On a frame field, `horoCov` is the tensor `Γ`: the frame fields are constant. -/
theorem horoCov_stdFrame (j : Fin 3) (x : E3) (v : TangentSpace 𝓘(ℝ, E3) x) :
    horoCov (stdFrame j) x v = horoGamma x (stdFrame j x) v := by
  have h : horoCov (stdFrame j) x = flat (stdFrame j) x + horoGamma x (stdFrame j x) := rfl
  rw [h, add_apply, flat_apply]
  simp [stdFrame]
  rfl

/-- The source's coefficients 11.11, row by row: `∇_{e₀} eⱼ = 0`; `∇_{e₁} e₀ = e₁`,
`∇_{e₁} e₁ = −e₀`, `∇_{e₁} e₂ = 0`; `∇_{e₂} e₀ = e₂`, `∇_{e₂} e₂ = −e₀`, `∇_{e₂} e₁ = 0`. A swapped
index (`∇_{eⱼ} eᵢ` for `∇_{eᵢ} eⱼ`) fails the second row. -/
theorem horoCov_coefficients (x : E3) :
    (horoCov (stdFrame 0) x (stdFrame 0 x) = 0 ∧ horoCov (stdFrame 1) x (stdFrame 0 x) = 0 ∧
      horoCov (stdFrame 2) x (stdFrame 0 x) = 0) ∧
    (horoCov (stdFrame 0) x (stdFrame 1 x) = stdFrame 1 x ∧
      horoCov (stdFrame 1) x (stdFrame 1 x) = -stdFrame 0 x ∧
      horoCov (stdFrame 2) x (stdFrame 1 x) = 0) ∧
    (horoCov (stdFrame 0) x (stdFrame 2 x) = stdFrame 2 x ∧
      horoCov (stdFrame 2) x (stdFrame 2 x) = -stdFrame 0 x ∧
      horoCov (stdFrame 1) x (stdFrame 2 x) = 0) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
    rw [horoCov_stdFrame, horoGamma_apply] <;>
    simp [stdFrame, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left] <;> rfl

/-- The component function `e^{−3t}`, `t` the first coordinate. -/
def expNeg3 (y : E3) : ℝ := Real.exp (-3 * y 0)

/-- The derivative of `e^{−3t}`. -/
theorem hasFDerivAt_expNeg3 (x : E3) :
    HasFDerivAt expNeg3
      (Real.exp (-3 * x 0) • ((-3 : ℝ) • (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ))) x :=
  ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul (-3)).exp

/-- The components `(0, e^{−3t}, 0)` of the source's field `Z = e^{−3t} e₁`. -/
def zComp : Fin 3 → E3 → ℝ := ![fun _ => 0, expNeg3, fun _ => 0]

/-- The frame derivatives of the components of `Z`: `e₀(e^{−3t}) = −3 e^{−3t}`, all others `0`. -/
theorem mvfderiv_zComp (j i : Fin 3) (x : E3) :
    mvfderiv 𝓘(ℝ, E3) (zComp j) x (stdFrame i x) =
      if j = 1 ∧ i = 0 then -3 * Real.exp (-3 * x 0) else 0 := by
  rw [mvfderiv_eq_fderiv]
  fin_cases j
  · simp [zComp]
    rfl
  · change fderiv ℝ expNeg3 x (b3 i : E3) = _
    rw [(hasFDerivAt_expNeg3 x).fderiv]
    fin_cases i
    · simp [EuclideanSpace.basisFun_apply, PiLp.proj_apply]
      ring
    · simp [EuclideanSpace.basisFun_apply, PiLp.proj_apply]
    · simp [EuclideanSpace.basisFun_apply, PiLp.proj_apply]
  · simp [zComp]
    rfl

/-- The orientation of every tangent space in which the standard frame is positive: that of the
source's positively oriented coordinates `t, x₁, x₂`. -/
def frameOrientation : Π x : E3, Orientation ℝ (TangentSpace 𝓘(ℝ, E3) x) (Fin 3) :=
  fun x => (OrthonormalBasis.mk (stdFrame_orthonormal x) (stdFrame_span x)).toBasis.orientation

/-- The frame fields are differentiable sections. -/
theorem stdFrame_mdifferentiableAt (j : Fin 3) (x : E3) : MDiffAt (T% (stdFrame j)) x := by
  rw [mdifferentiableAt_section]
  simp only [trivializationAt_model_space_apply, stdFrame]
  exact mdifferentiableAt_const

/-- The components of `Z` are differentiable. -/
theorem zComp_mdifferentiableAt (j : Fin 3) (x : E3) : MDiffAt (zComp j) x := by
  refine mdifferentiableAt_iff_differentiableAt.mpr ?_
  fin_cases j
  · exact differentiableAt_const _
  · exact (hasFDerivAt_expNeg3 x).differentiableAt
  · exact differentiableAt_const _

/-- The source's field `Z = e^{−3t} e₁`, as `Σⱼ Zⱼ eⱼ`. -/
def fieldZ : Π y : E3, TangentSpace 𝓘(ℝ, E3) y := fun y => ∑ j, zComp j y • stdFrame j y

/-- The components `(1, 0, 0)` of the unit normal field `e₀` of the horospheres. -/
def e0Comp : Fin 3 → E3 → ℝ := ![fun _ => 1, fun _ => 0, fun _ => 0]

/-- The frame derivatives of constant components vanish. -/
theorem mvfderiv_e0Comp (j i : Fin 3) (x : E3) :
    mvfderiv 𝓘(ℝ, E3) (e0Comp j) x (stdFrame i x) = 0 := by
  rw [mvfderiv_eq_fderiv]
  fin_cases j <;> simp [e0Comp] <;> rfl

end VectorCalculusSanity
