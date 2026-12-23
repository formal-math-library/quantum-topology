import Canon.CategoryTheory.Presentable.DGCategory
import Canon.Lemmas.ComplementaryLemmas.CoherentModules.Laws

/-!
# Coherent monoidal infinity-categories and their modules give products and actions

The underlying infinity-category of a monoidal infinity-category, in the sense of coCartesian
fibrations over the simplex category, has the structure `SSet.MonoidalData`, for every choice of the
tensor product and of the unit; an infinity-category tensored over it has the structure
`SSet.MonoidalData.LeftAction`, for every choice of the action functor.

## Main definitions

* `ComplementaryLemmas.CoherentModules.monoidalData`: the monoidal structure.
* `ComplementaryLemmas.CoherentModules.leftAction`: the action.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open InfinityCat

namespace ComplementaryLemmas

namespace CoherentModules

variable {A M : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
    (deltaUnderlying 1 p : SSet.{u})} (hT : IsMonoidalProduct p T)
  {e : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (he : IsMonoidalUnit p e)
  {S : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
    (tensoredUnderlying p r : SSet.{u})} (h : IsLeftTensored p r) (hS : IsActionFunctor p r S)

/-- The tensor product, with the object that stands for the pair of its variables. -/
noncomputable def tensorData : TensorData (selfSetting hT.1).over T :=
  Classical.choice (nonempty_tensorData_self hT)

/-- The unit, with the object over `[0]` that it comes from. -/
noncomputable def unitData : UnitData p e :=
  Classical.choice (nonempty_unitData he)

/-- The action, with the object that stands for the pair of its variables. -/
noncomputable def actionData : TensorData (moduleSetting h).over S :=
  Classical.choice (nonempty_tensorData_module h hS)

/-- The associativity transformation of a tensor product. -/
noncomputable def associator : Homotopy ((α_ (deltaUnderlying 1 p : SSet.{u}) (deltaUnderlying 1 p)
    (deltaUnderlying 1 p)).inv ≫ T ▷ (deltaUnderlying 1 p : SSet.{u}) ≫ T)
      ((deltaUnderlying 1 p : SSet.{u}) ◁ T ≫ T) :=
  associatorHomotopy hT.1 (selfSetting hT.1) (tensorData hT) (tensorData hT)

/-- The left unit transformation of a tensor product. -/
noncomputable def leftUnitor :
    Homotopy (lift (SSet.const e) (𝟙 (deltaUnderlying 1 p : SSet.{u})) ≫ T) (𝟙 _) :=
  leftHomotopy hT.1 (selfSetting hT.1) (tensorData hT) (unitData he)

/-- The right unit transformation of a tensor product. -/
noncomputable def rightUnitor :
    Homotopy (lift (𝟙 (deltaUnderlying 1 p : SSet.{u})) (SSet.const e) ≫ T) (𝟙 _) :=
  rightHomotopy hT.1 (tensorData hT) (unitData he)

/-- The laws of the tensor product of a monoidal infinity-category. -/
instance actionLaws_self : ActionLaws (associator hT) (rightUnitor hT he) (associator hT)
    (leftUnitor hT he) :=
  actionLaws hT.1 (selfSetting hT.1) (tensorData hT) (tensorData hT) (unitData he)

/-- The monoidal structure of the underlying infinity-category of a monoidal infinity-category. -/
noncomputable def monoidalData : SSet.MonoidalData (deltaUnderlying 1 p : SSet.{u}) where
  tensor := T
  unit := e
  associator := associator hT
  leftUnitor := leftUnitor hT he
  rightUnitor := rightUnitor hT he
  invertible := ⟨associatorHomotopy_invertible _ _ _ _, leftHomotopy_invertible _ _ _ _,
    rightHomotopy_invertible _ _ _⟩

/-- The associativity transformation of an action. -/
noncomputable def actAssociator : Homotopy ((α_ (deltaUnderlying 1 p : SSet.{u})
    (deltaUnderlying 1 p) (tensoredUnderlying p r)).inv ≫
      T ▷ (tensoredUnderlying p r : SSet.{u}) ≫ S) ((deltaUnderlying 1 p : SSet.{u}) ◁ S ≫ S) :=
  associatorHomotopy hT.1 (moduleSetting h) (tensorData hT) (actionData h hS)

/-- The unit transformation of an action. -/
noncomputable def actUnitor :
    Homotopy (lift (SSet.const e) (𝟙 (tensoredUnderlying p r : SSet.{u})) ≫ S) (𝟙 _) :=
  leftHomotopy h.isDeltaMonoidal (moduleSetting h) (actionData h hS) (unitData he)

/-- The action on an infinity-category tensored over a monoidal one obeys Mac Lane's rules. -/
instance isCoherent_module : AdditionalLemmas.IsCoherent (monoidalData hT he).associator
    (monoidalData hT he).rightUnitor (actAssociator hT h hS) (actUnitor he h hS) :=
  isCoherent_of_actionLaws
    (h := actionLaws hT.1 (moduleSetting h) (tensorData hT) (actionData h hS) (unitData he))

/-- The action on the underlying infinity-category of an infinity-category tensored over a monoidal
infinity-category. -/
noncomputable def leftAction :
    (monoidalData hT he).LeftAction (tensoredUnderlying p r : SSet.{u}) where
  act := S
  associator := actAssociator hT h hS
  unitor := actUnitor he h hS
  invertible := ⟨associatorHomotopy_invertible _ _ _ _, leftHomotopy_invertible _ _ _ _⟩

end CoherentModules

end ComplementaryLemmas
