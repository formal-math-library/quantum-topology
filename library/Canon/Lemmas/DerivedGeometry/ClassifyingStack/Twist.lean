import Canon.Lemmas.DerivedGeometry.ClassifyingStack.SemifreeModel
import Canon.Lemmas.DerivedGeometry.Cells.Semifree
import Canon.DerivedGeometry.DG.DegreeZeroAlgebra
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.RingTheory.Bialgebra.Convolution

/-!
# A point of the group acts on the extension of scalars of a complex of comodules

For an algebra `R` a complex of comodules `M` has the extension of scalars `R ⊗ M`, taken in the
semifree model.  An algebra map `g : H → R`, a point of the group over `R`, gives the map
`M → R ⊗ M` that expands the coaction and applies `g` to the coefficients.  It is linear over the
ground field, keeps degrees and commutes with the differentials.

## Main definitions

* `DerivedGeometry.ComoduleComplex.extension`: the extension of scalars.
* `DerivedGeometry.ComoduleComplex.toExtension`: the map `x ↦ 1 ⊗ x`.
* `DerivedGeometry.ComoduleComplex.twist`: the action of a point.
-/

universe u

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace DerivedGeometry.ComoduleComplex

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  (M : ComoduleComplex k H) (R : CommAlgCat.{u} k)

/-- The map from the ground field to an algebra in degree zero. -/
abbrev unitMap : (groundAlgebra k).obj ⟶ (CommDGAlgCat.ofAlgebra k R).obj :=
  (fromGround (CommDGAlgCat.ofAlgebra k R)).hom

/-- The extension of scalars of a complex of comodules to an algebra. -/
abbrev extension : DGModule (CommDGAlgCat.ofAlgebra k R).obj :=
  (M.model.baseChange (unitMap R)).toDGModule

/-- An element, in the extension of scalars. -/
def toExtension : M.toComod.carrier →ₗ[k] ((Σ n, M.IndexIn n) →₀ R) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap k R) ∘ₗ M.toModel.toLinearMap

theorem toExtension_eq (x : M.toComod.carrier) :
    M.toExtension R x = M.model.toBaseChange (unitMap R) (M.toModel x) := by
  refine Finsupp.ext fun i => ?_
  exact ((unitMap R).toAlgHom.commutes (M.toModel x i)).symm

theorem toExtension_mem {n : ℤ} {x : M.toComod.carrier} (hx : x ∈ M.deg n) :
    M.toExtension R x ∈ (M.extension R).deg n := by
  rw [toExtension_eq]
  exact M.model.toBaseChange_mem (unitMap R) (M.toModel_mem hx)

/-- The differential of the extension of scalars, on finitely supported functions. -/
abbrev extensionD : ((Σ n, M.IndexIn n) →₀ R) →+ ((Σ n, M.IndexIn n) →₀ R) :=
  (M.extension R).d

theorem toExtension_diff (x : M.toComod.carrier) :
    M.toExtension R (M.diff x) = M.extensionD R (M.toExtension R x) := by
  rw [toExtension_eq, toExtension_eq, M.toModel_diff]
  exact M.model.toBaseChange_d (unitMap R) _

variable {R}

/-- Scalars of the algebra are of degree zero. -/
theorem scalar_mem (r : R) : r ∈ (CommDGAlgCat.ofAlgebra k R).obj.deg 0 :=
  CommDGAlgCat.mem_degreeZeroDeg_zero r

/-- The differential is linear over the algebra. -/
theorem d_smul_scalar (r : R) (x : (Σ n, M.IndexIn n) →₀ R) :
    M.extensionD R (r • x) = r • M.extensionD R x := by
  refine ((M.extension R).d_smul x (scalar_mem r)).trans ?_
  change (0 : R) • x + (((0 : ℤ).negOnePow : ℤˣ) : ℤ) • (r • M.extensionD R x) = _
  rw [zero_smul, zero_add, Int.negOnePow_zero, Units.val_one, one_smul]

/-- Scalars keep degrees. -/
theorem smul_scalar_mem {n : ℤ} (r : R) {x : (Σ n, M.IndexIn n) →₀ R}
    (hx : x ∈ (M.extension R).deg n) : r • x ∈ (M.extension R).deg n := by
  have h := (M.extension R).smul_mem (scalar_mem r) hx
  rwa [zero_add] at h

/-- A tensor `y ⊗ h`, as `g h • (1 ⊗ y)`. -/
def evalTensor (g : H →ₐ[k] R) :
    M.toComod.carrier ⊗[k] H →ₗ[k] ((Σ n, M.IndexIn n) →₀ R) :=
  TensorProduct.lift (LinearMap.mk₂ k (fun y h => g h • M.toExtension R y)
    (fun y y' h => by rw [map_add, smul_add])
    (fun c y h => by rw [map_smul, smul_comm])
    (fun y h h' => by rw [map_add, add_smul])
    (fun c y h => by rw [map_smul, smul_assoc]))

@[simp]
theorem evalTensor_tmul (g : H →ₐ[k] R) (y : M.toComod.carrier) (h : H) :
    M.evalTensor g (y ⊗ₜ[k] h) = g h • M.toExtension R y :=
  rfl

/-- A tensor over one piece of the complex is sent into that degree. -/
theorem evalTensor_mem (g : H →ₐ[k] R) {n : ℤ} (t : M.deg n ⊗[k] H) :
    M.evalTensor g ((M.deg n).subtype.rTensor H t) ∈ (M.extension R).deg n := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero]
    exact zero_mem _
  | tmul y h => exact M.smul_scalar_mem _ (M.toExtension_mem R y.2)
  | add t t' ht ht' =>
    rw [map_add, map_add]
    exact add_mem ht ht'

/-- The action of a point on an element, in the extension of scalars. -/
def twist (g : H →ₐ[k] R) : M.toComod.carrier →ₗ[k] ((Σ n, M.IndexIn n) →₀ R) :=
  M.evalTensor g ∘ₗ M.toComod.coact

theorem twist_apply (g : H →ₐ[k] R) (x : M.toComod.carrier) :
    M.twist g x = M.evalTensor g (M.toComod.coact x) :=
  rfl

/-- The action keeps degrees. -/
theorem twist_mem (g : H →ₐ[k] R) {n : ℤ} {x : M.toComod.carrier} (hx : x ∈ M.deg n) :
    M.twist g x ∈ (M.extension R).deg n := by
  obtain ⟨t, ht⟩ := M.coact_mem hx
  rw [twist_apply, ← ht]
  exact M.evalTensor_mem g t

/-- The action commutes with the differentials. -/
theorem twist_diff (g : H →ₐ[k] R) (x : M.toComod.carrier) :
    M.twist g (M.diff x) = M.extensionD R (M.twist g x) := by
  have key : ∀ t : M.toComod.carrier ⊗[k] H,
      M.evalTensor g (M.diff.rTensor H t) = M.extensionD R (M.evalTensor g t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y h =>
      rw [LinearMap.rTensor_tmul, evalTensor_tmul, evalTensor_tmul, toExtension_diff,
        d_smul_scalar]
    | add t t' ht ht' =>
      rw [map_add, map_add, map_add, ht, ht']
      exact ((M.extensionD R).map_add _ _).symm
  rw [twist_apply, twist_apply, ← key]
  exact congrArg (M.evalTensor g) (Comod.Hom.comm_apply M.d x)

/-- The unit point acts by `x ↦ 1 ⊗ x`. -/
theorem twist_counit (x : M.toComod.carrier) :
    M.twist ((Algebra.ofId k R).comp (Bialgebra.counitAlgHom k H)) x = M.toExtension R x := by
  have key : ∀ t : M.toComod.carrier ⊗[k] H,
      M.evalTensor ((Algebra.ofId k R).comp (Bialgebra.counitAlgHom k H)) t =
        M.toExtension R (TensorProduct.rid k M.toComod.carrier
          ((Coalgebra.counit (R := k) (A := H)).lTensor M.toComod.carrier t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y h =>
      rw [evalTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      exact algebraMap_smul R _ _
    | add t t' ht ht' => simp only [map_add, ht, ht']
  rw [twist_apply, key, M.toComod.counit_apply, TensorProduct.rid_tmul, one_smul]

/-- Applying a map of algebras to the coefficients of one action and then another point: the
product of the points acts, by coassociativity. -/
theorem evalTensor_twist {S : CommAlgCat.{u} k} (g : H →ₐ[k] S) (g' : H →ₐ[k] S)
    (Φ : M.toComod.carrier ⊗[k] H →ₗ[k] ((Σ n, M.IndexIn n) →₀ S))
    (hΦ : ∀ y h, Φ (y ⊗ₜ[k] h) = g h • M.twist g' y) (x : M.toComod.carrier) :
    Φ (M.toComod.coact x) =
      M.twist (WithConv.ofConv (WithConv.toConv g' * WithConv.toConv g)) x := by
  let Λ : M.toComod.carrier ⊗[k] (H ⊗[k] H) →ₗ[k] ((Σ n, M.IndexIn n) →₀ S) :=
    TensorProduct.lift (LinearMap.mk₂ k
      (fun y t => Algebra.TensorProduct.lmul' k (Algebra.TensorProduct.map g' g t) •
        M.toExtension S y)
      (fun y y' t => by rw [map_add, smul_add])
      (fun c y t => by rw [map_smul, smul_comm])
      (fun y t t' => by rw [map_add, map_add, add_smul])
      (fun c y t => by rw [map_smul, map_smul, smul_assoc]))
  have h₁ : ∀ t : M.toComod.carrier ⊗[k] H,
      Φ t = Λ (TensorProduct.assoc k _ H H (M.toComod.coact.rTensor H t)) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y h =>
      rw [hΦ, LinearMap.rTensor_tmul, twist_apply]
      induction M.toComod.coact y using TensorProduct.induction_on with
      | zero => simp
      | tmul z a =>
        rw [evalTensor_tmul, TensorProduct.assoc_tmul, smul_smul, mul_comm]
        simp [Λ]
      | add s s' hs hs' => simp only [map_add, smul_add, TensorProduct.add_tmul, hs, hs']
    | add t t' ht ht' => simp only [map_add, ht, ht']
  have h₂ : ∀ t : M.toComod.carrier ⊗[k] H,
      M.evalTensor (WithConv.ofConv (WithConv.toConv g' * WithConv.toConv g)) t =
        Λ ((Coalgebra.comul (R := k) (A := H)).lTensor M.toComod.carrier t) := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul y h =>
      rw [evalTensor_tmul, LinearMap.lTensor_tmul]
      rfl
    | add t t' ht ht' => simp only [map_add, ht, ht']
  rw [h₁, M.toComod.coassoc_apply, twist_apply, h₂]

end DerivedGeometry.ComoduleComplex
