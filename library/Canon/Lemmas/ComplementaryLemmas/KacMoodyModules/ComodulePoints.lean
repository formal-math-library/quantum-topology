/-
The action of the points of an affine group with values in any algebra on a representation.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.ComoduleAction
import Canon.RingTheory.HopfAlgebra.AdjointPoints

/-!
# Points with values in an algebra acting on a representation

Let `G = Spec H` be an affine group over a field `k`, `V` a representation of `G`, that is a
comodule over `H`, and `R` a commutative `k`-algebra.  The points of `G` with values in `R` act on
`R ⊗ V`, and so does `R ⊗ Lie G`, by the derivative.  Both actions come from one action of the
convolution algebra of linear maps `H → R`, so the derivative is equivariant for the adjoint action.

## Main definitions

All names are in `ComplementaryLemmas.ComodulePoints`.

* `formAct P R`: the action of the convolution algebra of linear maps `H → R` on `R ⊗ V`.
* `act P R`: the representation of `G(R)` on `R ⊗ V`.
* `lieAct P R`: the action of `R ⊗ Lie G` on `R ⊗ V`.

## Main results

* `act_pointsMap`: the action is natural in `R`.
* `act_lieAct`: the derivative is equivariant.
* `act_infinitesimalPoint`: the point `1 + e u` acts as `1 + e u`.
-/

universe u v w

noncomputable section

open WithConv Coalgebra HopfAlgebra
open scoped TensorProduct

namespace ComplementaryLemmas.ComodulePoints

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {V : Type v} [AddCommGroup V] [Module k V] (P : RightComodule k H V)
  (R : Type w) [CommRing R] [Algebra k R]

/-- The action of a linear map `φ : H → R` on `R ⊗ V`: it sends `1 ⊗ v` to `∑ φ(hᵢ) ⊗ vᵢ` when the
coaction sends `v` to `∑ vᵢ ⊗ hᵢ`. -/
def formEnd (φ : H →ₗ[k] R) : Module.End R (R ⊗[k] V) :=
  LinearMap.liftBaseChange R ((TensorProduct.comm k V R).toLinearMap ∘ₗ φ.lTensor V ∘ₗ P.coact)

variable {R}

/-- The values of the action. -/
theorem formEnd_tmul (φ : H →ₗ[k] R) (r : R) (v : V) :
    formEnd P R φ (r ⊗ₜ v) = r • TensorProduct.comm k V R (φ.lTensor V (P.coact v)) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

/-- The action of the counit is the identity. -/
theorem formEnd_one : formEnd P R (1 : WithConv (H →ₗ[k] R)).ofConv = 1 := by
  have key : ∀ t : V ⊗[k] H, TensorProduct.comm k V R
      ((1 : WithConv (H →ₗ[k] R)).ofConv.lTensor V t) =
      (1 : R) ⊗ₜ[k] TensorProduct.rid k V ((counit (R := k)).lTensor V t) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu, TensorProduct.tmul_add]
    | tmul v h =>
      rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
        TensorProduct.rid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        ← Algebra.algebraMap_eq_smul_one]
      rfl
  refine TensorProduct.AlgebraTensorModule.ext fun r v ↦ ?_
  rw [formEnd_tmul, key, show TensorProduct.rid k V ((counit (R := k)).lTensor V (P.coact v)) = v
    from LinearMap.congr_fun P.coact_counit v, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rfl

/-- The action of a convolution product is the composite of the actions. -/
theorem formEnd_mul (φ ψ : WithConv (H →ₗ[k] R)) :
    formEnd P R (φ * ψ).ofConv = formEnd P R φ.ofConv * formEnd P R ψ.ofConv := by
  let m : H ⊗[k] H →ₗ[k] R := LinearMap.mul' k R ∘ₗ TensorProduct.map φ.ofConv ψ.ofConv
  have key : ∀ (t : V ⊗[k] H) (h : H), TensorProduct.comm k V R
      (m.lTensor V (TensorProduct.assoc k V H H (t ⊗ₜ h))) =
      ψ.ofConv h • TensorProduct.comm k V R (φ.ofConv.lTensor V t) := fun t h ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, TensorProduct.add_tmul, ht, hu, smul_add]
    | tmul v g => simp [m, TensorProduct.smul_tmul', mul_comm]
  have key' : ∀ t : V ⊗[k] H, TensorProduct.comm k V R
      (m.lTensor V (TensorProduct.assoc k V H H (P.coact.rTensor H t))) =
      formEnd P R φ.ofConv (TensorProduct.comm k V R (ψ.ofConv.lTensor V t)) := fun t ↦ by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add t u ht hu => simp only [map_add, ht, hu]
    | tmul v h => rw [LinearMap.rTensor_tmul, key, LinearMap.lTensor_tmul,
        TensorProduct.comm_tmul, formEnd_tmul]
  refine TensorProduct.AlgebraTensorModule.ext fun r v ↦ ?_
  rw [Module.End.mul_apply, formEnd_tmul, formEnd_tmul, map_smul, ← key']
  congr 2
  change (m ∘ₗ comul).lTensor V (P.coact v) = _
  rw [LinearMap.lTensor_comp_apply]
  exact congrArg _ (LinearMap.congr_fun P.coassoc v).symm

variable (R)

/-- The action of the convolution algebra of linear maps `H → R` on `R ⊗ V`. -/
def formAct : WithConv (H →ₗ[k] R) →ₐ[R] Module.End R (R ⊗[k] V) :=
  AlgHom.ofLinearMap
    { toFun φ := formEnd P R φ.ofConv
      map_add' φ ψ := TensorProduct.AlgebraTensorModule.ext fun r v ↦ by
        rw [LinearMap.add_apply, formEnd_tmul, formEnd_tmul, formEnd_tmul, ofConv_add,
          LinearMap.lTensor_add, LinearMap.add_apply, map_add, smul_add]
      map_smul' r φ := TensorProduct.AlgebraTensorModule.ext fun s v ↦ by
        have key : ∀ t : V ⊗[k] H, TensorProduct.comm k V R ((r • φ.ofConv).lTensor V t) =
            r • TensorProduct.comm k V R (φ.ofConv.lTensor V t) := fun t ↦ by
          induction t using TensorProduct.induction_on with
          | zero => simp
          | add t u ht hu => simp only [map_add, ht, hu, smul_add]
          | tmul v h => simp [TensorProduct.smul_tmul']
        rw [LinearMap.smul_apply, formEnd_tmul, formEnd_tmul, ofConv_smul, key, smul_comm]
        rfl } (formEnd_one P) (formEnd_mul P)

/-- The values of the action of the convolution algebra. -/
theorem formAct_tmul (φ : WithConv (H →ₗ[k] R)) (r : R) (v : V) :
    formAct P R φ (r ⊗ₜ v) = r • TensorProduct.comm k V R (φ.ofConv.lTensor V (P.coact v)) :=
  formEnd_tmul P _ r v

/-- The representation of the points of `G` with values in `R` on `R ⊗ V`: the point `g` sends
`1 ⊗ v` to `∑ g(hᵢ) ⊗ vᵢ` when the coaction sends `v` to `∑ vᵢ ⊗ hᵢ`. -/
def act : Representation R (Points k H R) (R ⊗[k] V) :=
  (formAct P R : WithConv (H →ₗ[k] R) →* Module.End R (R ⊗[k] V)).comp
    (AdjointPoints.pointForm k H R)

/-- The action of `R ⊗ Lie G` on `R ⊗ V` by the derivative of the representation `V`. -/
def lieAct : R ⊗[k] PointDerivation k H →ₗ[R] Module.End R (R ⊗[k] V) :=
  LinearMap.liftBaseChange R
    ((LinearMap.baseChangeHom k R V V) ∘ₗ (P.lieAction : PointDerivation k H →ₗ[k] Module.End k V))

variable {R}

/-- The values of the action of the points. -/
theorem act_tmul (g : Points k H R) (r : R) (v : V) : act P R g (r ⊗ₜ v) =
    r • TensorProduct.comm k V R ((AdjointPoints.pointForm k H R g).ofConv.lTensor V (P.coact v)) :=
  formEnd_tmul P _ r v

/-- The values of the derivative. -/
@[simp]
theorem lieAct_tmul (r s : R) (ξ : PointDerivation k H) (v : V) :
    lieAct P R (r ⊗ₜ ξ) (s ⊗ₜ v) = (r * s) ⊗ₜ P.lieAction ξ v :=
  rfl

/-- The derivative is the action of the forms of the elements of `R ⊗ Lie G`. -/
theorem lieAct_eq_formAct (u : R ⊗[k] PointDerivation k H) :
    lieAct P R u = formAct P R (toConv (AdjointPoints.tensorForm k H R u)) := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, toConv_zero, map_zero]
  | add u w hu hw => rw [map_add, map_add, toConv_add, map_add, hu, hw]
  | tmul r ξ =>
    refine TensorProduct.AlgebraTensorModule.ext fun s v ↦ ?_
    have key : ∀ t : V ⊗[k] H, TensorProduct.comm k V R
        ((AdjointPoints.tensorForm k H R (r ⊗ₜ ξ)).lTensor V t) =
        r ⊗ₜ TensorProduct.rid k V ((PointDerivation.toForm k H ξ).lTensor V t) := fun t ↦ by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu => simp only [map_add, ht, hu, TensorProduct.tmul_add]
      | tmul v h =>
        rw [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, LinearMap.lTensor_tmul,
          TensorProduct.rid_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          AdjointPoints.tensorForm_tmul, Algebra.smul_def, mul_comm]
    rw [lieAct_tmul, formAct_tmul, ofConv_toConv, key, TensorProduct.smul_tmul', smul_eq_mul,
      mul_comm]
    rfl

/-- The derivative respects brackets. -/
theorem lieAct_lie (u w : R ⊗[k] PointDerivation k H) :
    lieAct P R ⁅u, w⁆ = ⁅lieAct P R u, lieAct P R w⁆ := by
  simp only [lieAct_eq_formAct, AdjointPoints.toConv_tensorForm_lie, map_sub, map_mul]
  rfl

/-- The point `1 + e u`, for `e` of square zero, acts as `1 + e u`. -/
theorem act_infinitesimalPoint (e : R) (he : e * e = 0) (u : R ⊗[k] PointDerivation k H)
    (x : R ⊗[k] V) :
    act P R (AdjointPoints.infinitesimalPoint e he u) x = x + e • lieAct P R u x := by
  change formAct P R (AdjointPoints.pointForm k H R _) x = _
  rw [AdjointPoints.pointForm_infinitesimalPoint, map_add, map_one, map_smul, lieAct_eq_formAct]
  rfl

/-- The derivative is equivariant for the adjoint action. -/
theorem act_lieAct [Algebra.FiniteType k H] (g : Points k H R) (u : R ⊗[k] PointDerivation k H)
    (x : R ⊗[k] V) :
    act P R g (lieAct P R u x) =
      lieAct P R (AdjointPoints.adjointPoints k H R g u) (act P R g x) := by
  have h : AdjointPoints.pointForm k H R g⁻¹ * AdjointPoints.pointForm k H R g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have e : act P R g = formAct P R (AdjointPoints.pointForm k H R g) := rfl
  rw [lieAct_eq_formAct, lieAct_eq_formAct, AdjointPoints.toConv_tensorForm_adjointPoints, e,
    ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, mul_assoc, h, mul_one]

section Naturality

variable {R' : Type*} [CommRing R'] [Algebra k R'] (φ : R →ₐ[k] R')

/-- The action of linear forms is natural in the algebra of values. -/
theorem rTensor_formAct (ψ : WithConv (H →ₗ[k] R)) (x : R ⊗[k] V) :
    φ.toLinearMap.rTensor V (formAct P R ψ x) =
      formAct P R' (toConv (φ.toLinearMap ∘ₗ ψ.ofConv)) (φ.toLinearMap.rTensor V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul r v =>
    have key : ∀ t : V ⊗[k] H, φ.toLinearMap.rTensor V
        (r • TensorProduct.comm k V R (ψ.ofConv.lTensor V t)) =
        φ r • TensorProduct.comm k V R' ((φ.toLinearMap ∘ₗ ψ.ofConv).lTensor V t) := fun t ↦ by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add t u ht hu => simp only [map_add, smul_add, ht, hu]
      | tmul v h => simp [TensorProduct.smul_tmul']
    rw [formAct_tmul, key, LinearMap.rTensor_tmul, formAct_tmul]
    rfl

/-- The action of the points is natural in the algebra of values. -/
theorem act_pointsMap (g : Points k H R) (x : R ⊗[k] V) :
    φ.toLinearMap.rTensor V (act P R g x) =
      act P R' (pointsMap k H φ g) (φ.toLinearMap.rTensor V x) :=
  rTensor_formAct P φ _ x

/-- The derivative is natural in the algebra of values. -/
theorem rTensor_lieAct (u : R ⊗[k] PointDerivation k H) (x : R ⊗[k] V) :
    φ.toLinearMap.rTensor V (lieAct P R u x) =
      lieAct P R' (φ.toLinearMap.rTensor _ u) (φ.toLinearMap.rTensor V x) := by
  rw [lieAct_eq_formAct, lieAct_eq_formAct, rTensor_formAct, AdjointPoints.tensorForm_rTensor]

end Naturality

end ComplementaryLemmas.ComodulePoints
