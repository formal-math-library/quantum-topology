import Canon.DerivedGeometry.DGCategory
import Canon.DerivedGeometry.ExteriorProduct
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.LinearSheaves.Stable
import Canon.Lemmas.FurtherTheory.DerivedGeometry.SimplicialModules.TensorColimits
import Canon.Lemmas.InfinityCat.FunctorModule.ActionColimits

/-!
# Quasi-coherent sheaves as a module over complexes

The sheaves on a prestack have all small colimits, and their tensor product preserves them in each
variable.  They are a module over the sheaves on the point, and so over the complexes, to which
these are equivalent.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3.1.

## Main results

* `DerivedGeometry.LinearSheaves.hasSmallColimits_qcoh`
* `DerivedGeometry.LinearSheaves.preservesColimits_tensorProduct`
* `DerivedGeometry.LinearSheaves.isCommutativeModule_sheaves`
* `DerivedGeometry.LinearSheaves.isEquivalence_functorModuleFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
  Limits DerivedGeometry DerivedGeometry.Prestack FurtherTheory.SheafColimits FurtherNotions

namespace DerivedGeometry.LinearSheaves

variable {k : Type u} [CommRing k] [Algebra ℚ k]

attribute [local instance] quasicategory_dgAlgebra

/-- The symmetric monoidal infinity-category of sheaves on a prestack. -/
noncomputable abbrev sheaves (Y : Prestack k) : SymmetricMonoidalInfinityCategory.{u + 1} :=
  ⟨_, qcohProj Y, isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) Y⟩

/-- The sheaves on a prestack have all small colimits. -/
theorem hasSmallColimits_qcoh (Y : Prestack k) : HasSmallColimits.{u} (QCoh Y : SSet.{u + 1}) := by
  have := (isStableCategory_qcoh Y).quasicategory
  intro K hK p
  obtain ⟨h, x, rfl, hh⟩ := (hasColimitsOfShape_qcoh_and_detects hK Y).1 p
  obtain ⟨c, hc, ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
  rw [← hc, ← ha] at hh
  exact ⟨c, hh.sset⟩

/-- The tensor product of sheaves preserves small colimits in each variable. -/
theorem preservesColimits_tensorProduct (Y : Prestack k) {T} (hT : (sheaves Y).IsTensorProduct T) :
    PreservesColimitsInEachVariable.{u} T := by
  have : Quasicategory (underlying (sheaves Y).proj : SSet.{u + 1}) :=
    (isStableCategory_qcoh Y).quasicategory
  refine FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor
    (sheaves Y) (hasSmallColimits_qcoh Y)
    (fun i V G hG => (preservesSmallColimits_iff _).2 fun K hK => ?_) hT
  exact ((isCompatibleWithColimitsOfShape_id_iff K _).1
    (_root_.FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_qcohProj hK Y)).2 2 i V G hG

/-- Evaluation at the ground ring is a symmetric monoidal functor from the sheaves on the point to
the complexes. -/
theorem isSymMonFunctor_evaluation_point :
    IsSymMonFunctor (qcohProj (point k)) (vectProj k) (evaluation (point k) (groundPoint k)) :=
  isSymMonFunctor_evaluation (isCoCartesianFamily_moduleFamilyProj k) _ (groundPoint k)

/-- Evaluation at the ground ring is a trivial fibration from the sheaves on the point to the
complexes. -/
theorem rlp_evaluation_point :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (evaluation (point k) (groundPoint k)) :=
  have := quasicategory_tensor_NFin (DGAlgebra k)
  rlp_evaluation_of_isStronglyInitial (isCoCartesianFamily_moduleFamilyProj k).1 _
    ((isStronglyInitial_dgPoint_iff _ trivialFibrations_point _).1
      (isStronglyInitial_groundSemifree k))

/-- **The sheaves on a prestack are a module over complexes**, which act through pullback along the
map to the point. -/
theorem isCommutativeModule_sheaves (Y : Prestack k) :
    IsCommutativeModule (vectProj k) (functorModule.toBase (qcohProj Y) (pullback (toPoint Y)))
      (functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y)) ≫
        evaluation (point k) (groundPoint k)) :=
  have hq := isCoCartesianFamily_moduleFamilyProj k
  isCommutativeModule_comp (isCommutativeModule_functorModule (isSymmetricMonoidal_qcohProj hq _)
    (isSymmetricMonoidal_qcohProj hq Y) (isSymMonFunctor_pullback hq (toPoint Y)))
    (isSymmetricMonoidal_modProj (groundSemifree k)) isSymMonFunctor_evaluation_point
    rlp_evaluation_point

/-- The underlying infinity-category of this module is that of the sheaves. -/
theorem isEquivalence_functorModuleFamily (Y : Prestack k) :
    IsEquivalence (functorModuleFamily (qcohProj Y) (pullback (toPoint Y)) 0) :=
  have hq := isCoCartesianFamily_moduleFamilyProj k
  isEquivalence_functorModuleFamily_zero (isSymmetricMonoidal_qcohProj hq _)
    (isSymmetricMonoidal_qcohProj hq Y) (isSymMonFunctor_pullback hq (toPoint Y))

end DerivedGeometry.LinearSheaves
