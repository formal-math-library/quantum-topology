/-
The sum of a tensor product of families of vector spaces.
-/
import Canon.Lemmas.Comodule.GradedEquivalence.Basic
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.GradedObject.Braiding
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The sum of a tensor product of graded vector spaces

For families `A` and `B` indexed by an additive commutative monoid the tensor product of the
sums is the sum of the tensor product of the families, `u ⊗ v` in degrees `a` and `b` going to
degree `a + b`.

## Main definitions

* `FDComod.familyTensorator`: this isomorphism.
* `FDComod.familyUnitEquiv`: the sum of the unit family is the ground field.

## Main results

* `FDComod.familyTensorator_assoc`, `FDComod.familyTensorator_braiding`: it respects the
  associativity and commutativity constraints.
-/

open CategoryTheory DirectSum MonoidalCategory
open scoped TensorProduct
open GradedObject.Monoidal (ιTensorObj tensorObjDesc tensorObj_ext tensorUnit₀)

attribute [local instance] Classical.propDecidable

universe u

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {X : Type u} [AddCommMonoid X]
  (A B C : GradedObject X (ModuleCat.{u} k))

/-- The product of a vector of degree `a` and one of degree `b`, in degree `j = a + b`. -/
def familyProd (a b j : X) (h : a + b = j) : (A a) ⊗[k] (B b) →ₗ[k] (A ⊗ B : GradedObject X _) j :=
  (ιTensorObj A B a b j h).hom

/-- The product in a degree equal to `a + b`, read in the sum. -/
theorem lof_familyProd (a b j : X) (h : a + b = j) (x : (A a) ⊗[k] (B b)) :
    lof k X (fun χ => (A ⊗ B : GradedObject X _) χ) j (familyProd A B a b j h x) =
      lof k X (fun χ => (A ⊗ B : GradedObject X _) χ) (a + b)
        (familyProd A B a b (a + b) rfl x) := by
  subst h
  rfl

/-- Multiplication of the vectors of two sums. -/
def familyMul : (⨁ a, A a) ⊗[k] (⨁ b, B b) →ₗ[k] ⨁ χ, (A ⊗ B : GradedObject X _) χ :=
  (toModule k (X × X) _ fun i => lof k X _ (i.1 + i.2) ∘ₗ
      familyProd A B i.1 i.2 (i.1 + i.2) rfl) ∘ₗ
    (TensorProduct.directSum k k (fun a => A a) (fun b => B b)).toLinearMap

/-- The product of vectors of two degrees. -/
theorem familyMul_lof (a b : X) (u : A a) (v : B b) :
    familyMul A B (lof k X (fun a => A a) a u ⊗ₜ[k] lof k X (fun b => B b) b v) =
      lof k X (fun χ => (A ⊗ B : GradedObject X _) χ) (a + b)
        (familyProd A B a b (a + b) rfl (u ⊗ₜ[k] v)) := by
  simp [familyMul, TensorProduct.directSum_lof_tmul_lof]

/-- A vector of the tensor product of the families, as a tensor of vectors of the sums. -/
def familyComul : (⨁ χ, (A ⊗ B : GradedObject X _) χ) →ₗ[k] (⨁ a, A a) ⊗[k] (⨁ b, B b) :=
  toModule k X _ fun j => ModuleCat.Hom.hom (tensorObjDesc (X₁ := A) (X₂ := B)
    (A := ModuleCat.of k ((⨁ a, A a) ⊗[k] (⨁ b, B b))) (k := j) fun a b _ =>
      ModuleCat.ofHom (TensorProduct.map (lof k X (fun a => A a) a) (lof k X (fun b => B b) b)))

/-- The splitting of a product. -/
theorem familyComul_familyProd (a b j : X) (h : a + b = j) (x : (A a) ⊗[k] (B b)) :
    familyComul A B (lof k X _ j (familyProd A B a b j h x)) =
      TensorProduct.map (lof k X (fun a => A a) a) (lof k X (fun b => B b) b) x := by
  rw [familyComul, toModule_lof]
  exact ConcreteCategory.congr_hom (GradedObject.Monoidal.ι_tensorObjDesc (X₁ := A) (X₂ := B)
    (A := ModuleCat.of k ((⨁ a, A a) ⊗[k] (⨁ b, B b)))
    (fun a b _ => ModuleCat.ofHom
      (TensorProduct.map (lof k X (fun a => A a) a) (lof k X (fun b => B b) b))) a b h) x

/-- The sum of the tensor product of two families is the tensor product of the sums. -/
def familyTensorator :
    (⨁ a, A a) ⊗[k] (⨁ b, B b) ≃ₗ[k] ⨁ χ, (A ⊗ B : GradedObject X _) χ :=
  LinearEquiv.ofLinearMap (familyMul A B) (familyComul A B)
    (linearMap_ext k fun j => by
      have key : ModuleCat.ofHom ((familyMul A B ∘ₗ familyComul A B) ∘ₗ lof k X _ j) =
          ModuleCat.ofHom (lof k X (fun χ => (A ⊗ B : GradedObject X _) χ) j) := by
        refine tensorObj_ext _ _ fun a b h => ModuleCat.hom_ext (TensorProduct.ext' fun u v => ?_)
        show familyMul A B (familyComul A B (lof k X _ j (familyProd A B a b j h (u ⊗ₜ[k] v)))) =
          lof k X _ j (familyProd A B a b j h (u ⊗ₜ[k] v))
        rw [familyComul_familyProd, TensorProduct.map_tmul, familyMul_lof]
        exact (lof_familyProd A B a b j h _).symm
      exact ModuleCat.hom_ext_iff.1 key)
    (TensorProduct.ext <| linearMap_ext k fun a => LinearMap.ext fun u =>
      linearMap_ext k fun b => LinearMap.ext fun v => by
        show familyComul A B (familyMul A B (lof k X _ a u ⊗ₜ[k] lof k X _ b v)) = _
        rw [familyMul_lof, familyComul_familyProd, TensorProduct.map_tmul]
        rfl)

/-- The tensorator on vectors of two degrees. -/
theorem familyTensorator_lof (a b : X) (u : A a) (v : B b) :
    familyTensorator A B (lof k X (fun a => A a) a u ⊗ₜ[k] lof k X (fun b => B b) b v) =
      lof k X (fun χ => (A ⊗ B : GradedObject X _) χ) (a + b)
        (familyProd A B a b (a + b) rfl (u ⊗ₜ[k] v)) :=
  familyMul_lof A B a b u v

omit [AddCommMonoid X] in
/-- Maps out of a tensor product of two sums are equal when equal on vectors of two degrees. -/
theorem familyTensor_ext {N : Type u} [AddCommGroup N] [Module k N]
    {f g : (⨁ a, A a) ⊗[k] (⨁ b, B b) →ₗ[k] N}
    (h : ∀ a b (u : A a) (v : B b),
      f (lof k X (fun a => A a) a u ⊗ₜ[k] lof k X (fun b => B b) b v) =
        g (lof k X (fun a => A a) a u ⊗ₜ[k] lof k X (fun b => B b) b v)) : f = g :=
  TensorProduct.ext <| linearMap_ext k fun a => LinearMap.ext fun u =>
    linearMap_ext k fun b => LinearMap.ext fun v => h a b u v

variable (k X) in
/-- A scalar, as a vector of the unit family in degree zero. -/
def unitVec : k →ₗ[k] ((𝟙_ (GradedObject X (ModuleCat.{u} k))) 0 : ModuleCat.{u} k) :=
  ModuleCat.Hom.hom (tensorUnit₀ (I := X) (C := ModuleCat.{u} k)).inv

variable (k X) in
/-- The scalar of a vector of the unit family in degree zero. -/
def unitCoord : ((𝟙_ (GradedObject X (ModuleCat.{u} k))) 0 : ModuleCat.{u} k) →ₗ[k] k :=
  ModuleCat.Hom.hom (tensorUnit₀ (I := X) (C := ModuleCat.{u} k)).hom

/-- The scalar of the vector of a scalar. -/
theorem unitCoord_unitVec (c : k) : unitCoord k X (unitVec k X c) = c :=
  ConcreteCategory.congr_hom (tensorUnit₀ (I := X) (C := ModuleCat.{u} k)).inv_hom_id c

/-- The vector of the scalar of a vector. -/
theorem unitVec_unitCoord (a : ((𝟙_ (GradedObject X (ModuleCat.{u} k))) 0 : ModuleCat.{u} k)) :
    unitVec k X (unitCoord k X a) = a :=
  ConcreteCategory.congr_hom (tensorUnit₀ (I := X) (C := ModuleCat.{u} k)).hom_inv_id a

/-- The sum of the unit family is the ground field. -/
def familyUnitEquiv : k ≃ₗ[k] ⨁ χ, (𝟙_ (GradedObject X (ModuleCat.{u} k))) χ :=
  LinearEquiv.ofLinearMap
    (lof k X (fun χ => (𝟙_ (GradedObject X (ModuleCat.{u} k))) χ) 0 ∘ₗ unitVec k X)
    (unitCoord k X ∘ₗ component k X (fun χ => (𝟙_ (GradedObject X (ModuleCat.{u} k))) χ) 0)
    (linearMap_ext k fun χ => LinearMap.ext fun a => by
      by_cases hχ : χ = 0
      · subst hχ
        simp only [LinearMap.comp_apply, component.lof_self, unitVec_unitCoord, LinearMap.id_apply]
      · have : Subsingleton ↥((𝟙_ (GradedObject X (ModuleCat.{u} k))) χ : ModuleCat.{u} k) :=
          ModuleCat.subsingleton_of_isZero
            (GradedObject.Monoidal.isInitialTensorUnitApply χ hχ).isZero
        rw [Subsingleton.elim a 0, map_zero, map_zero])
    (LinearMap.ext fun c => by
      simp only [LinearMap.comp_apply, component.lof_self, unitCoord_unitVec, LinearMap.id_apply])

/-- A map of the tensor product on a product. -/
theorem tensorHom_familyProd {A' B' : GradedObject X (ModuleCat.{u} k)} (f : A ⟶ A') (g : B ⟶ B')
    (a b j : X) (h : a + b = j) (u : A a) (v : B b) :
    ((f ⊗ₘ g) j).hom (familyProd A B a b j h (u ⊗ₜ[k] v)) =
      familyProd A' B' a b j h (f a u ⊗ₜ[k] g b v) :=
  ConcreteCategory.congr_hom (GradedObject.Monoidal.ι_tensorHom f g a b j h) (u ⊗ₜ[k] v)

/-- The braiding on a product. -/
theorem braiding_familyProd (a b j : X) (h : a + b = j) (u : A a) (v : B b) :
    ((β_ A B).hom j).hom (familyProd A B a b j h (u ⊗ₜ[k] v)) =
      familyProd B A b a j (by rw [add_comm, h]) (v ⊗ₜ[k] u) :=
  ConcreteCategory.congr_hom (GradedObject.Monoidal.ι_tensorObjDesc (X₁ := A) (X₂ := B)
    (fun a b hab => (β_ (A a) (B b)).hom ≫ ιTensorObj B A b a j
      (by simpa only [add_comm b a] using hab)) a b h) (u ⊗ₜ[k] v)

/-- The associator on a product. -/
theorem associator_familyProd (a b c : X) (u : A a) (v : B b) (w : C c) :
    ((α_ A B C).hom (a + b + c)).hom (familyProd (A ⊗ B) C (a + b) c (a + b + c) rfl
        (familyProd A B a b (a + b) rfl (u ⊗ₜ[k] v) ⊗ₜ[k] w)) =
      familyProd A (B ⊗ C) a (b + c) (a + b + c) (add_assoc a b c).symm
        (u ⊗ₜ[k] familyProd B C b c (b + c) rfl (v ⊗ₜ[k] w)) :=
  ConcreteCategory.congr_hom (GradedObject.Monoidal.ιTensorObj₃'_associator_hom A B C a b c
    (a + b + c) rfl) ((u ⊗ₜ[k] v) ⊗ₜ[k] w)

/-- The left unitor on a product. -/
theorem leftUnitor_familyProd (a : X) (c : k) (u : A a) :
    ((λ_ A).hom a).hom (familyProd (𝟙_ _) A 0 a a (zero_add a)
      (unitVec k X c ⊗ₜ[k] u)) = c • u := by
  have h : familyProd (𝟙_ _) A 0 a a (zero_add a)
      (unitVec k X c ⊗ₜ[k] u) = ((λ_ A).inv a).hom (c • u) := by
    rw [show (λ_ A).inv a = _ from GradedObject.Monoidal.leftUnitor_inv_apply A a]
    show _ = familyProd (𝟙_ _) A 0 a a (zero_add a)
      (unitVec k X 1 ⊗ₜ[k] (c • u))
    congr 1
    erw [← TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
  rw [h]
  exact ConcreteCategory.congr_hom (congrFun (λ_ A).inv_hom_id a) (c • u)

/-- The right unitor on a product. -/
theorem rightUnitor_familyProd (a : X) (c : k) (u : A a) :
    ((ρ_ A).hom a).hom (familyProd A (𝟙_ _) a 0 a (add_zero a)
      (u ⊗ₜ[k] unitVec k X c)) = c • u := by
  have h : familyProd A (𝟙_ _) a 0 a (add_zero a)
      (u ⊗ₜ[k] unitVec k X c) = ((ρ_ A).inv a).hom (c • u) := by
    rw [show (ρ_ A).inv a = _ from GradedObject.Monoidal.rightUnitor_inv_apply A a]
    show _ = familyProd A (𝟙_ _) a 0 a (add_zero a)
      ((c • u) ⊗ₜ[k] unitVec k X 1)
    congr 1
    erw [TensorProduct.smul_tmul, ← map_smul, smul_eq_mul, mul_one]
  rw [h]
  exact ConcreteCategory.congr_hom (congrFun (ρ_ A).inv_hom_id a) (c • u)

/-- The tensorator is natural. -/
theorem familyTensorator_comp_map {A' B' : GradedObject X (ModuleCat.{u} k)} (f : A ⟶ A')
    (g : B ⟶ B') :
    (familyTensorator A' B').toLinearMap ∘ₗ TensorProduct.map (familyMap f) (familyMap g) =
      familyMap (f ⊗ₘ g) ∘ₗ (familyTensorator A B).toLinearMap :=
  familyTensor_ext A B fun a b u v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul, familyMap_lof,
      familyTensorator_lof]
    exact congrArg _ (tensorHom_familyProd A B f g a b (a + b) rfl u v).symm

/-- The tensorator is associative. -/
theorem familyTensorator_assoc :
    familyMap (α_ A B C).hom ∘ₗ (familyTensorator (A ⊗ B) C).toLinearMap ∘ₗ
        (familyTensorator A B).toLinearMap.rTensor (⨁ c, C c) =
      (familyTensorator A (B ⊗ C)).toLinearMap ∘ₗ
        (familyTensorator B C).toLinearMap.lTensor (⨁ a, A a) ∘ₗ
          (TensorProduct.assoc k (⨁ a, A a) (⨁ b, B b) (⨁ c, C c)).toLinearMap :=
  TensorProduct.ext <| familyTensor_ext A B fun a b u v => linearMap_ext k fun c =>
    LinearMap.ext fun w => by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.compr₂ₛₗ_apply,
        TensorProduct.mk_apply, TensorProduct.assoc_tmul, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, familyTensorator_lof, familyMap_lof]
      exact (congrArg _ (associator_familyProd A B C a b c u v w)).trans
        (lof_familyProd A (B ⊗ C) a (b + c) (a + b + c) (add_assoc a b c).symm _)

/-- The tensorator is left unital. -/
theorem familyTensorator_leftUnit :
    familyMap (λ_ A).hom ∘ₗ (familyTensorator (𝟙_ _) A).toLinearMap ∘ₗ
        (familyUnitEquiv (k := k) (X := X)).toLinearMap.rTensor (⨁ a, A a) =
      (TensorProduct.lid k (⨁ a, A a)).toLinearMap :=
  TensorProduct.ext <| LinearMap.ext fun c => linearMap_ext k fun a => LinearMap.ext fun u => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    show familyMap (λ_ A).hom (familyTensorator (𝟙_ _) A
      (lof k X _ 0 (unitVec k X c) ⊗ₜ[k] lof k X _ a u)) = _
    rw [familyTensorator_lof, ← lof_familyProd (𝟙_ _) A 0 a a (zero_add a), familyMap_lof,
      leftUnitor_familyProd, map_smul]

/-- The tensorator is right unital. -/
theorem familyTensorator_rightUnit :
    familyMap (ρ_ A).hom ∘ₗ (familyTensorator A (𝟙_ _)).toLinearMap ∘ₗ
        (familyUnitEquiv (k := k) (X := X)).toLinearMap.lTensor (⨁ a, A a) =
      (TensorProduct.rid k (⨁ a, A a)).toLinearMap :=
  TensorProduct.ext <| linearMap_ext k fun a => LinearMap.ext fun u => LinearMap.ext fun c => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.compr₂ₛₗ_apply,
      TensorProduct.mk_apply, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
    show familyMap (ρ_ A).hom (familyTensorator A (𝟙_ _)
      (lof k X _ a u ⊗ₜ[k] lof k X _ 0 (unitVec k X c))) = _
    rw [familyTensorator_lof, ← lof_familyProd A (𝟙_ _) a 0 a (add_zero a), familyMap_lof,
      rightUnitor_familyProd, map_smul]

/-- The tensorator carries the braiding to the exchange of the factors. -/
theorem familyTensorator_braiding :
    familyMap (β_ A B).hom ∘ₗ (familyTensorator A B).toLinearMap =
      (familyTensorator B A).toLinearMap ∘ₗ
        (TensorProduct.comm k (⨁ a, A a) (⨁ b, B b)).toLinearMap :=
  familyTensor_ext A B fun a b u v => by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul, familyMap_lof,
      familyTensorator_lof]
    exact (congrArg _ (braiding_familyProd A B a b (a + b) rfl u v)).trans
      (lof_familyProd B A b a (a + b) (add_comm b a) _)

end FDComod
