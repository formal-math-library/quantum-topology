import Canon.CategoryTheory.Presentable.DGCategory.Cont
import Canon.CategoryTheory.Presentable.DGCategory.ModuleCategory.Regular
import Canon.Lemmas.ComplementaryLemmas.CoherentMonoidal.TensorData
import Canon.Lemmas.ComplementaryLemmas.StableBridge.Complexes
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Fold

/-!
# Complexes as a category over themselves

The tensor product of complexes over a ring that contains the rational numbers preserves small
colimits in each variable.  So the complexes, with the tensor product as action, are a cocomplete
linear infinity-category over themselves.  The same holds for modules over a semifree algebra.

The pentagon and triangle rules for the chosen associativity and unit homotopies are a hypothesis
here and are not proved.

## Main definitions

* `ComplementaryLemmas.moduleMonoidalData`: the tensor product with its associativity and unitality.
* `ComplementaryLemmas.moduleDGCat`, `ComplementaryLemmas.moduleDGCatCont`: complexes over themselves.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet InfinityCat DerivedGeometry

noncomputable section

namespace ComplementaryLemmas

variable {k : Type u} [CommRing k] [Algebra ℚ k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- A tensor product of modules over `R`. -/
def moduleTensor : moduleCategory R ⊗ moduleCategory R ⟶ moduleCategory R :=
  (FoundationalLemmas.exists_isTensorProduct (modTensorCategory R)).choose

/-- It is the tensor product of the symmetric monoidal infinity-category of modules. -/
theorem isTensorProduct_moduleTensor : (modTensorCategory R).IsTensorProduct (moduleTensor R) :=
  (FoundationalLemmas.exists_isTensorProduct (modTensorCategory R)).choose_spec

/-- **The tensor product of modules preserves small colimits in each variable.** -/
theorem preservesColimitsInEachVariable_moduleTensor :
    PreservesColimitsInEachVariable.{u} (moduleTensor R) := by
  have := quasicategory_moduleCategory R
  refine FurtherTheory.SimplicialModules.preservesColimitsInEachVariable_of_isTensorFunctor
    (modTensorCategory R) (FurtherNotions.PerfectModules.isCocomplete_moduleCategory R)
    (fun i V G hG ↦ (preservesSmallColimits_iff _).2 fun K hK ↦ ?_) (isTensorProduct_moduleTensor R)
  exact ((isCompatibleWithColimitsOfShape_id_iff K _).1
    (FurtherTheory.SheafColimits.isCompatibleWithColimitsOfShape_modProj R K hK)).2 2 i V G hG

/- The associativity and unit homotopies obey the pentagon and triangle rules. -/
variable [hcoh : AdditionalLemmas.IsCoherent
  (CoherentMonoidal.associator (isTensorProduct_moduleTensor R))
  (CoherentMonoidal.rightUnitor (isTensorProduct_moduleTensor R)
    (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R)))
  (CoherentMonoidal.associator (isTensorProduct_moduleTensor R))
  (CoherentMonoidal.leftUnitor (isTensorProduct_moduleTensor R)
    (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R)))]

/-- The tensor product of modules with its associativity and unitality, given that these obey the
pentagon and triangle rules in the homotopy category. -/
def moduleMonoidalData : SSet.MonoidalData (moduleCategory R) :=
  CoherentMonoidal.monoidalData (isTensorProduct_moduleTensor R)
    (isUnitObject_unitObject R (isSymmetricMonoidal_modProj R)) (hcoh := hcoh)

/-- **The modules, as a presentable linear category over themselves.** -/
def moduleDGCat : SSet.DGCat.{u} (moduleCategory R) (moduleMonoidalData R) where
  carrier := moduleCategory R
  isPresentable := isPresentable_moduleCategory R
  isStable := isStable_of_isStableCategory
    (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)
  action := (moduleMonoidalData R).regularAction
  cocontinuous_left := (preservesColimitsInEachVariable_moduleTensor R).1
  cocontinuous_right := (preservesColimitsInEachVariable_moduleTensor R).2

/-- **The modules, as a cocomplete linear category over themselves.** -/
def moduleDGCatCont : SSet.DGCatCont.{u} (moduleCategory R) (moduleMonoidalData R) where
  carrier := moduleCategory R
  isStable := isStable_of_isStableCategory
    (FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)
  isCocomplete := FurtherNotions.PerfectModules.isCocomplete_moduleCategory R
  action := (moduleMonoidalData R).regularAction
  continuous_left := (preservesColimitsInEachVariable_moduleTensor R).1
  continuous_right := (preservesColimitsInEachVariable_moduleTensor R).2

end ComplementaryLemmas
