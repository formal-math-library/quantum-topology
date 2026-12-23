/-
The nerve of a monoidal category as a monoidal infinity-category, and its actions on nerves.
-/
import Canon.CategoryTheory.Presentable.DGCategory
import Canon.Lemmas.ComplementaryLemmas.NerveMonoidal.Laws

/-!
# The monoidal structure on the nerve of a monoidal category

## Main definitions

* `ComplementaryLemmas.NerveMonoidal.nerveMonoidalData`: the tensor product, the unit, the associator and
  the unitors of a monoidal category, on its nerve.
* `ComplementaryLemmas.NerveMonoidal.nerveLeftAction`: an action of a monoidal category, on the nerves.
-/

universe v u

open CategoryTheory MonoidalCategory SSet

namespace ComplementaryLemmas.NerveMonoidal

/-- The tensor product, the unit, the associator and the unitors of a monoidal category give a
monoidal structure on its nerve. -/
noncomputable def nerveMonoidalData (C : Type u) [Category.{v} C] [MonoidalCategory C] :
    MonoidalData (nerve C) where
  tensor := nerveTensor C
  unit := nerveUnit C
  associator := nerveAssociator C
  leftUnitor := nerveLeftUnitor C
  rightUnitor := nerveRightUnitor C
  invertible := ⟨natHomotopy_componentwiseInvertible _ (associatorNatIso C) _ _,
    natHomotopy_componentwiseInvertible _ (leftUnitorNatIso C) _ _,
    natHomotopy_componentwiseInvertible _ (rightUnitorNatIso C) _ _⟩

variable (C M : Type u) [Category.{v} C] [MonoidalCategory C] [Category.{v} M]
  [MonoidalLeftAction C M]

/-- The homotopies of an action obey Mac Lane's rules for an action of the monoidal nerve. -/
instance isCoherent_nerveMonoidalData :
    AdditionalLemmas.IsCoherent (nerveMonoidalData C).associator (nerveMonoidalData C).rightUnitor
      (nerveActAssociator C M) (nerveActUnitor C M) :=
  isCoherent_of_actionLaws (h := actionLaws_nerve C M)

/-- An action of a monoidal category on a category gives an action of its nerve on the nerve. -/
noncomputable def nerveLeftAction : (nerveMonoidalData C).LeftAction (nerve M) where
  act := nerveAct C M
  associator := nerveActAssociator C M
  unitor := nerveActUnitor C M
  invertible := ⟨natHomotopy_componentwiseInvertible _ (actionAssociator C M) _ _,
    natHomotopy_componentwiseInvertible _ (MonoidalLeftAction.actionUnitNatIso C M) _ _⟩

end ComplementaryLemmas.NerveMonoidal
