/-
Evaluation at points of functions on a product with a group, and composition of point actions.
-/
import Canon.AlgebraicGeometry.Hamiltonian.CotangentFunctions
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Action
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.PointTranslation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# Points acting, adjoint action, evaluation

The points of a group compose by convolution; their actions compose accordingly, and so does the
adjoint action.  Functions on `X × G` are evaluated at points of `G`; a point `g` acting on them
by `x ↦ g x` and a translation of `G` determines those fixed by all points from their value at
the unit.

## Main definitions

* `ComplexAlgebraicGroup.evalPoint`: evaluation at a point of the group.

## Main results

* `HamiltonianAction.act_act`: composition of the actions of points.
* `ComplexAlgebraicGroup.exists_adjoint_element`: an element of `ℂ[G] ⊗ 𝔤` restricting to the
  adjoint action, read off from a cotangent trivialisation.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule WithConv Coalgebra

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup}

/-- The unit point. -/
abbrev unitPoint : G.Point := Bialgebra.counitAlgHom ℂ G.functions

/-- The unit point is the unit for convolution. -/
theorem toConv_unitPoint : toConv (unitPoint (G := G)) = 1 :=
  rfl

/-- A point at the inverse of a left translate. -/
theorem apply_leftShift_pointInv (g h : G.Point) (f : G.functions) :
    h (leftShift (pointInv g) f) = ((toConv g)⁻¹ * toConv h).ofConv f :=
  apply_leftShift _ h f

/-- The adjoint actions of inverse points cancel. -/
theorem adjoint_pointInv_adjoint (g : G.Point) (ξ : G.LieAlg) :
    PointDerivation.adjoint (pointInv g) (PointDerivation.adjoint g ξ) = ξ := by
  rw [PointDerivation.adjoint_adjoint, toConv_pointInv, inv_mul_cancel]
  exact PointDerivation.adjoint_one ξ

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

/-- Evaluation at a point of the group of functions on a product with it. -/
def evalPoint (A : Type) [CommRing A] [Algebra ℂ A] (g : G.Point) :
    A ⊗[ℂ] G.functions →ₐ[ℂ] A :=
  (Algebra.TensorProduct.rid ℂ ℂ A).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℂ A) g)

/-- Evaluation of a pure tensor. -/
@[simp]
theorem evalPoint_tmul (g : G.Point) (x : A) (f : G.functions) :
    evalPoint A g (x ⊗ₜ f) = g f • x := by
  simp [evalPoint]

/-- Evaluation is the contraction with the point. -/
theorem evalPoint_apply (g : G.Point) (u : A ⊗[ℂ] G.functions) :
    evalPoint A g u = TensorProduct.rid ℂ A (g.toLinearMap.lTensor A u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x f => simp

/-- Evaluation after maps of both factors. -/
theorem evalPoint_map (g : G.Point) (f : A →ₐ[ℂ] B) (F : G.functions →ₐ[ℂ] G.functions)
    (u : A ⊗[ℂ] G.functions) :
    evalPoint B g (Algebra.TensorProduct.map f F u) = f (evalPoint A (g.comp F) u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x a => simp

/-- The points separate functions on a product with the group. -/
theorem evalPoint_ext [Algebra.Smooth ℂ G.functions] {u v : A ⊗[ℂ] G.functions}
    (h : ∀ g : G.Point, evalPoint A g u = evalPoint A g v) : u = v :=
  tensor_ext_of_forall_point fun g ↦ by simpa only [evalPoint_apply] using h g

/-- The points separate functions on the trivialised cotangent bundle. -/
theorem restrictFibre_ext [Algebra.Smooth ℂ G.functions] {u v : G.CotangentFunctions}
    (h : ∀ g : G.Point, restrictFibre g u = restrictFibre g v) : u = v := by
  have key : ∀ g (w : G.CotangentFunctions), evalPoint _ g
      (Algebra.TensorProduct.comm ℂ _ _ w) = restrictFibre g w := fun g w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add w w' hw hw' => simp only [map_add, hw, hw']
    | tmul f s => simp [restrictFibre]
  refine (Algebra.TensorProduct.comm ℂ _ _).injective (evalPoint_ext fun g ↦ ?_)
  rw [key, key, h]

/-- An algebra map out of the trivialised cotangent bundle is determined on base and fibre. -/
theorem cotangentFunctions_algHom_ext {F F' : G.CotangentFunctions →ₐ[ℂ] A}
    (hf : ∀ f, F (baseFunction f) = F' (baseFunction f))
    (hη : ∀ η, F (fibreFunction η) = F' (fibreFunction η)) : F = F' :=
  Algebra.TensorProduct.ext (AlgHom.ext hf)
    (SymmetricAlgebra.algHom_ext (LinearMap.ext hη))

/-- Evaluation after a linear map applied to the fibre. -/
theorem exists_adjoint_element [Algebra.Smooth ℂ G.functions]
    (L : G.LieAlg → G.CotangentFunctions)
    (hL : ∀ (g : G.Point) ξ, restrictFibre g (L ξ) =
      SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ))
    (η : G.LieAlg) : ∃ γ : G.functions ⊗[ℂ] G.LieAlg, ∀ g : G.Point,
      TensorProduct.lid ℂ G.LieAlg (g.toLinearMap.rTensor G.LieAlg γ) =
        PointDerivation.adjoint g η := by
  have hι : LinearMap.ker (SymmetricAlgebra.ι ℂ G.LieAlg) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun x hx ↦ (Module.forall_dual_apply_eq_zero_iff ℂ x).mp fun f ↦ by
      rw [← SymmetricAlgebra.lift_ι_apply f x, hx, map_zero]
  obtain ⟨p, hp⟩ := LinearMap.exists_leftInverse_of_injective _ hι
  refine ⟨TensorProduct.map (antipode ℂ) p (L η), fun g ↦ ?_⟩
  have key : ∀ u : G.CotangentFunctions, TensorProduct.lid ℂ G.LieAlg
      (g.toLinearMap.rTensor G.LieAlg (TensorProduct.map (antipode ℂ) p u)) =
        p (restrictFibre (pointInv g) u) := fun u ↦ by
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul f s => simp [restrictFibre, pointInv]
  rw [key, hL, show pointInv (pointInv g) = g from
    congrArg ofConv (inv_inv (toConv g))]
  exact LinearMap.congr_fun hp _

end ComplexAlgebraicGroup

namespace HamiltonianAction

open ComplexAlgebraicGroup

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G : ComplexAlgebraicGroup}

/-- Actions of points compose by convolution. -/
theorem act_act (a : HamiltonianAction P G) (g h : G.Point) (x : A) :
    a.act g (a.act h x) = a.act (toConv g * toConv h).ofConv x := by
  simp only [act_eq_reynolds, reynolds_apply]
  rw [← rid_lTensor_rTensor a.coaction.coact h.toLinearMap, rid_lTensor_tensor (k := ℂ),
    a.coaction.assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply,
    ← LinearMap.lTensor_comp_apply]
  refine congrArg (TensorProduct.rid ℂ A)
    (LinearMap.congr_fun (congrArg (LinearMap.lTensor A) (LinearMap.ext fun f ↦ ?_)) _)
  rw [AlgHom.toLinearMap_apply, AlgHom.convMul_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [mul_comm]

/-- The unit acts trivially. -/
theorem act_unitPoint (a : HamiltonianAction P G) (x : A) : a.act unitPoint x = x := by
  rw [act_eq_reynolds, reynolds_apply]
  exact a.coaction.rid_lTensor_counit_coact x

/-- A point cancels its inverse. -/
theorem act_act_pointInv (a : HamiltonianAction P G) (g : G.Point) (x : A) :
    a.act g (a.act (pointInv g) x) = x := by
  rw [act_act, toConv_pointInv, mul_inv_cancel]
  exact a.act_unitPoint x

/-- Evaluation of the coaction is the action. -/
theorem evalPoint_coact (a : HamiltonianAction P G) (g : G.Point) (x : A) :
    evalPoint A g (a.coaction.coact x) = a.act g x := by
  rw [evalPoint_apply, act_eq_reynolds, reynolds_apply]

end HamiltonianAction
