/-
The monoidal equivalence between families of vector spaces and comodules of a monoid algebra.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Comodule.GradedEquivalence.Tensorator
import Canon.Lemmas.Comodule.Tannaka.Forgetful
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Graded vector spaces and comodules of a monoid algebra as monoidal categories

For an additive commutative monoid `X` the finitely supported families of finite-dimensional
vector spaces form a monoidal subcategory of all families, and the functor `FDComod.ofFamily`
to the comodules of `k[X]` is monoidal, carries the braiding of families to the exchange of
tensor factors and, forgetting the coaction, is the sum of the members.

## Main results

* `FDComod.ofFamily.monoidal`: the monoidal structure of `FDComod.ofFamily`.
* `FDComod.ofFamily_map_braiding`: the braiding goes to the exchange of the factors.
* `FDComod.coprodIsoDirectSum_hom_naturality`: forgetting the coaction is the sum of the
  members.
-/

open CategoryTheory DirectSum MonoidalCategory
open LanglandsStatement (IsFiniteFamily)
open scoped TensorProduct
open Functor.LaxMonoidal (μ)

attribute [local instance] Classical.propDecidable

universe u

noncomputable section

namespace FDComod

variable {k : Type u} [Field k] {X : Type u}

variable [AddCommMonoid X]

/-- The tensorator respects the coactions. -/
theorem familyCoact_comp_familyTensorator (A B : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) :
    ((ofFamily k X).obj (A ⊗ B)).coact ∘ₗ (familyTensorator A.obj B.obj).toLinearMap =
      (familyTensorator A.obj B.obj).toLinearMap.rTensor (AddMonoidAlgebra k X) ∘ₗ
        tensorCoact ((ofFamily k X).obj A) ((ofFamily k X).obj B) :=
  familyTensor_ext A.obj B.obj fun a b u v => by
    show familyCoact (A.obj ⊗ B.obj) (familyTensorator A.obj B.obj
        (lof k X (fun a => A.obj a) a u ⊗ₜ[k] lof k X (fun b => B.obj b) b v)) =
      (familyTensorator A.obj B.obj).toLinearMap.rTensor _
        (mulTensor k _ _ _ (familyCoact A.obj (lof k X (fun a => A.obj a) a u) ⊗ₜ[k]
          familyCoact B.obj (lof k X (fun b => B.obj b) b v)))
    rw [familyTensorator_lof, familyCoact_lof, familyCoact_lof, familyCoact_lof, mulTensor_tmul,
      AddMonoidAlgebra.single_mul_single, one_mul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
      familyTensorator_lof]

variable (k X) in
/-- The unit comparison respects the coactions. -/
theorem familyCoact_comp_familyUnitEquiv :
    ((ofFamily k X).obj (𝟙_ _)).coact ∘ₗ (familyUnitEquiv (k := k) (X := X)).toLinearMap =
      (familyUnitEquiv (k := k) (X := X)).toLinearMap.rTensor (AddMonoidAlgebra k X) ∘ₗ
        (unitObj k (AddMonoidAlgebra k X)).coact :=
  LinearMap.ext fun c => by
    show familyCoact (𝟙_ _) (lof k X _ 0 (unitVec k X c)) =
      (familyUnitEquiv (k := k) (X := X)).toLinearMap.rTensor _ (c ⊗ₜ[k] 1)
    rw [familyCoact_lof, LinearMap.rTensor_tmul, AddMonoidAlgebra.one_def]
    rfl

/-- The comparison of the tensor product of comodules of families with the comodule of the
tensor product. -/
def ofFamilyMuIso (A B : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) :
    (ofFamily k X).obj A ⊗ (ofFamily k X).obj B ≅ (ofFamily k X).obj (A ⊗ B) :=
  isoOfLinearEquiv (familyTensorator A.obj B.obj) (familyCoact_comp_familyTensorator A B)

/-- The comparison on vectors of two degrees. -/
theorem ofFamilyMuIso_hom_lof (A B : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) (a b : X)
    (u : A.obj a) (v : B.obj b) :
    Hom.toLinearMap (ofFamilyMuIso A B).hom
        (lof k X (fun a => A.obj a) a u ⊗ₜ[k] lof k X (fun b => B.obj b) b v) =
      lof k X (fun χ => (A.obj ⊗ B.obj : GradedObject X _) χ) (a + b)
        (familyProd A.obj B.obj a b (a + b) rfl (u ⊗ₜ[k] v)) :=
  familyTensorator_lof A.obj B.obj a b u v

variable (k X) in
/-- The data of a monoidal structure on `FDComod.ofFamily`. -/
def ofFamily.coreMonoidal : (ofFamily k X).CoreMonoidal where
  εIso := isoOfLinearEquiv (familyUnitEquiv (k := k) (X := X))
    (familyCoact_comp_familyUnitEquiv k X)
  μIso := ofFamilyMuIso
  μIso_hom_natural_left {A B} f C := hom_ext <| by
    have h := familyTensorator_comp_map A.obj C.obj f.hom (𝟙 C.obj)
    rw [familyMap_id, MonoidalCategory.tensorHom_id] at h
    exact h
  μIso_hom_natural_right {A B} C f := hom_ext <| by
    have h := familyTensorator_comp_map C.obj A.obj (𝟙 C.obj) f.hom
    rw [familyMap_id, MonoidalCategory.id_tensorHom] at h
    exact h
  associativity A B C := hom_ext <| familyTensorator_assoc A.obj B.obj C.obj
  left_unitality A := hom_ext <| (familyTensorator_leftUnit A.obj).symm
  right_unitality A := hom_ext <| (familyTensorator_rightUnit A.obj).symm

instance ofFamily.monoidal : (ofFamily k X).Monoidal :=
  (ofFamily.coreMonoidal k X).toMonoidal

/-- The tensorator of `FDComod.ofFamily` is the comparison of sums. -/
theorem μ_ofFamily (A B : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) :
    μ (ofFamily k X) A B = (ofFamilyMuIso A B).hom :=
  rfl

/-- `FDComod.ofFamily` carries the braiding of families to the exchange of the tensor factors. -/
theorem ofFamily_map_braiding (A B : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory) :
    μ (ofFamily k X) A B ≫ (ofFamily k X).map (β_ A B).hom =
      flip ((ofFamily k X).obj A) ((ofFamily k X).obj B) ≫ μ (ofFamily k X) B A :=
  hom_ext <| familyTensorator_braiding A.obj B.obj

omit [AddCommMonoid X] in
/-- Forgetting the coaction, the comodule of a family is the sum of its members, naturally. -/
theorem coprodIsoDirectSum_hom_naturality {A B : (IsFiniteFamily (k := k) (Λ := X)).FullSubcategory}
    (f : A ⟶ B) :
    Limits.Sigma.map (fun χ => f.hom χ) ≫ (ModuleCat.coprodIsoDirectSum _).hom =
      (ModuleCat.coprodIsoDirectSum _).hom ≫ forgetModule.map ((ofFamily k X).map f) := by
  refine Limits.Sigma.hom_ext _ _ fun χ => ?_
  rw [Limits.Sigma.ι_map_assoc, ModuleCat.ι_coprodIsoDirectSum_hom]
  exact (ModuleCat.hom_ext (LinearMap.ext fun a => (familyMap_lof f.hom χ a).symm)).trans
    ((congrArg (· ≫ forgetModule.map ((ofFamily k X).map f))
      (ModuleCat.ι_coprodIsoDirectSum_hom (fun χ => A.obj χ) χ).symm).trans
        (Category.assoc _ _ _))

end FDComod
