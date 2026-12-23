/-
The loop of a finite-dimensional representation of a group is its dimension.
-/
import Canon.Lemmas.Bicategory.DualPairModels
import Canon.Lemmas.CategoryTheory.Bicategory.DeloopVect
import Canon.Lemmas.TensorCat.RepDihedral

/-!
# The loop of a representation

In a braided monoidal category an object `X` with a dual `Xᘁ` has the loop
`𝟙 ⟶ X ⊗ Xᘁ ⟶ Xᘁ ⊗ X ⟶ 𝟙` made of the coevaluation, a braiding and the evaluation.  In the
category of the finite-dimensional representations of a group over a field `K` this loop is the
dimension of the representation, for each of the two braidings.  All endomorphisms of the plane
representation of the dihedral group of order six over the complex numbers are scalars.

## Main results

* `Action.rightDual_evaluation_hom`, `Action.rightDual_coevaluation_hom`: the evaluation and the
  coevaluation of an object with an action of a group are those of the underlying object.
* `FDRep.coevaluation_braiding_evaluation`, `FDRep.coevaluation_braiding_inv_evaluation`: the
  loop of a representation is its dimension.
* `FDRep.id_unit_ne_zero`: the identity of the trivial representation is not zero.
* `TensorCat.dihedralThreeRep_end_eq_smul_id`: the endomorphisms of the plane representation of
  the dihedral group of order six are scalars.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace Action

variable {V : Type*} [Category V] [MonoidalCategory V] [RightRigidCategory V] {G : Type*}
  [Group G] (X : Action V G)

/-- The evaluation of the dual of an object with an action of a group is the evaluation of the
underlying objects. -/
theorem rightDual_evaluation_hom : (ε_ X Xᘁ).hom = ε_ X.V X.Vᘁ := by
  have h : (Action.functorCategoryEquivalence V G).functor.map (ε_ X Xᘁ) = _ :=
    Functor.map_preimage _ _
  refine (congrArg (fun t => t.app PUnit.unit) h).trans ?_
  change 𝟙 _ ≫ ((𝟙 _ ▷ X.V) ≫ ε_ X.V X.Vᘁ) ≫ 𝟙 _ = ε_ X.V X.Vᘁ
  simp

/-- The coevaluation of the dual of an object with an action of a group is the coevaluation of
the underlying objects. -/
theorem rightDual_coevaluation_hom : (η_ X Xᘁ).hom = η_ X.V X.Vᘁ := by
  have h : (Action.functorCategoryEquivalence V G).functor.map (η_ X Xᘁ) = _ :=
    Functor.map_preimage _ _
  refine (congrArg (fun t => t.app PUnit.unit) h).trans ?_
  change 𝟙 _ ≫ (η_ X.V X.Vᘁ ≫ X.V ◁ _) ≫ 𝟙 _ = η_ X.V X.Vᘁ
  simp only [Category.id_comp, Category.comp_id, Iso.app_inv,
    Adjunction.toEquivalence_counitIso_inv_app, Equivalence.toAdjunction_counit,
    NatIso.inv_hom_app, functorCategoryEquivalence_counitIso,
    FunctorCategoryEquivalence.counitIso_inv_app_app]
  exact (congrArg (η_ X.V X.Vᘁ ≫ ·) (whiskerLeft_id X.V X.Vᘁ)).trans (Category.comp_id _)

end Action

/-- In the category of finite-dimensional vector spaces the loop made of the coevaluation, the
braiding and the evaluation of a space is its dimension. -/
theorem FGModuleCat.coevaluation_braiding_evaluation (K : Type u) [Field K]
    (V : FGModuleCat.{u} K) :
    η_ V Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ =
      (Module.finrank K V : K) • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  ext
  change contractLeft K V (TensorProduct.comm K V (Module.Dual K V) (coevaluation K V 1)) =
    (Module.finrank K V : K) • (1 : K)
  rw [contractLeft_comm_coevaluation, smul_eq_mul, mul_one]

namespace FDRep

variable {K : Type u} {G : Type v} [Field K] [Group G] (X : FDRep K G)

/-- In the category of the finite-dimensional representations of a group the loop made of the
coevaluation, the braiding and the evaluation of a representation is its dimension. -/
theorem coevaluation_braiding_evaluation :
    η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ = (Module.finrank K X.V : K) • 𝟙 (𝟙_ (FDRep K G)) := by
  apply Action.Hom.ext
  rw [Action.comp_hom, Action.comp_hom, Action.rightDual_evaluation_hom,
    Action.rightDual_coevaluation_hom]
  exact FGModuleCat.coevaluation_braiding_evaluation K X.V

/-- The loop of a representation made with the inverse of the other braiding is its dimension
as well: the braiding of representations is symmetric. -/
theorem coevaluation_braiding_inv_evaluation :
    η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ ε_ X Xᘁ = (Module.finrank K X.V : K) • 𝟙 (𝟙_ (FDRep K G)) := by
  rw [← SymmetricCategory.braiding_swap_eq_inv_braiding]
  exact coevaluation_braiding_evaluation X

/-- The identity of the trivial representation is not zero. -/
theorem id_unit_ne_zero : 𝟙 (𝟙_ (FDRep K G)) ≠ 0 := fun h =>
  MonoidalSingleObj.id_unit_fgModuleCat_ne_zero K (congrArg Action.Hom.hom h)

end FDRep

namespace TensorCat

/-- Every endomorphism of the plane representation of the dihedral group of order six is a
scalar multiple of the identity. -/
theorem dihedralThreeRep_end_eq_smul_id
    (φ : FDRep.of dihedralThreeRep ⟶ FDRep.of dihedralThreeRep) :
    ∃ c : ℂ, φ = c • 𝟙 (FDRep.of dihedralThreeRep) :=
  have := dihedralThreeRep_simple
  (endomorphism_simple_eq_smul_id ℂ φ).imp fun _ h => h.symm

end TensorCat
