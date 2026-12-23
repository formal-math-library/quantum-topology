import Canon.CategoryTheory.Monoidal.Center.Lagrangian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.RingTheory.Polynomial.Basic

namespace LagrangianWidening.ModuleFunctorOverPolynomial

open CategoryTheory MonoidalCategory Polynomial

/-- Right multiplication `- ⊗ W` is a module functor of the regular module category `C` of a
monoidal category over itself: `f_{V,Y} = α_{V,Y,W}`, `μₗ = α⁻¹`. -/
@[instance_reducible]
def tensorRightLeftLinear {C : Type*} [Category C] [MonoidalCategory C]
    (W : C) : (tensorRight W).LeftLinear C where
  μₗ c d := (α_ c d W).inv
  δₗ c d := (α_ c d W).hom
  μₗ_naturality_left f d := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      selfLeftAction_actionHomLeft, whiskerRight_tensor, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Functor.flip_obj_map, curriedTensor_map_app]
  μₗ_naturality_right c f := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      Functor.flip_obj_map, curriedTensor_map_app, selfLeftAction_actionHomRight, whisker_assoc,
      Iso.inv_hom_id_assoc, implies_true]
  μₗ_associativity c c' d := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      selfLeftAction_actionAssocIso, Functor.flip_obj_map, curriedTensor_map_app,
      selfLeftAction_actionHomRight, pentagon_hom_inv_inv_inv_hom]
  μₗ_unitality d := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso, Functor.flip_obj_map, curriedTensor_map_app,
      leftUnitor_whiskerRight, Iso.inv_hom_id_assoc]
  δₗ_naturality_left f d := by
    simp only [selfLeftAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      selfLeftAction_actionHomLeft, Functor.flip_obj_map, curriedTensor_map_app,
      whiskerRight_tensor, Iso.hom_inv_id_assoc]
  δₗ_naturality_right c f := by
    simp only [selfLeftAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      selfLeftAction_actionHomRight, Functor.flip_obj_map, curriedTensor_map_app, whisker_assoc,
      Category.assoc, Iso.inv_hom_id, Category.comp_id, implies_true]
  δₗ_associativity c c' d := by
    simp only [selfLeftAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      selfLeftAction_actionAssocIso, Functor.flip_obj_map, curriedTensor_map_app,
      selfLeftAction_actionHomRight, pentagon]
  δₗ_unitality_inv d := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      selfLeftAction_actionUnitIso, Functor.flip_obj_map, curriedTensor_map_app,
      leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  μₗ_comp_δₗ c d := by
    simp only [Functor.flip_obj_obj, curriedTensor_obj_obj, selfLeftAction_actionObj,
      Iso.inv_hom_id]
  δₗ_comp_μₗ c d := by
    simp only [selfLeftAction_actionObj, Functor.flip_obj_obj, curriedTensor_obj_obj,
      Iso.hom_inv_id]

/-- The regular module `ℚ[X]` over itself, an object of the category of `ℚ[X]`-modules. -/
noncomputable abbrev regularModule : ModuleCat.{0} ℚ[X] := ModuleCat.of ℚ[X] ℚ[X]

/-- Right multiplication `Y ↦ Y ⊗_{ℚ[X]} ℚ[X]` is a `ℚ[X]`-linear module functor of the regular
module category of `ℚ[X]`-modules over itself: a module functor over the ring `ℚ[X]`. -/
noncomputable def tensorRegular :
    LinearModuleFunctor ℚ[X] (ModuleCat.{0} ℚ[X]) (ModuleCat.{0} ℚ[X]) (ModuleCat.{0} ℚ[X]) :=
  letI := tensorRightLeftLinear regularModule
  { toFunctor := tensorRight regularModule }

/-- The module functor is evaluated at objects as `Y ↦ Y ⊗ ℚ[X]`, and its `f_{V,Y} = μₗ⁻¹` is
the associator `α_{V,Y,ℚ[X]}`. -/
theorem tensorRegular_obj_inv_μₗ (V Y : ModuleCat.{0} ℚ[X]) :
    tensorRegular.toFunctor.obj Y = Y ⊗ regularModule ∧
      inv (Functor.LaxLeftLinear.μₗ tensorRegular.toFunctor V Y) =
        (α_ V Y regularModule).hom :=
  ⟨rfl, IsIso.inv_eq_of_hom_inv_id (Iso.inv_hom_id _)⟩

/-- The source's standing assumption fails at this instance: the ring of scalars `ℚ[X]` is not a
field (so a fortiori not an algebraically closed field of characteristic 0). -/
theorem not_isField_scalars : ¬ IsField ℚ[X] :=
  Polynomial.not_isField ℚ

end LagrangianWidening.ModuleFunctorOverPolynomial
