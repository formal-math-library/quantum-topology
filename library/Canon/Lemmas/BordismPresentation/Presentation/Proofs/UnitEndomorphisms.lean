/-
The endomorphisms of the unit of a symmetric monoidal bicategory as a symmetric category.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Structure
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Braiding

/-!
# Endomorphisms of the unit

The values of closed sentences under a model are endomorphisms of the unit, which form a symmetric
category by the structure of the bicategory.

## Main definitions

* `BordismPresentation.unitEndSymmetric`: the structure, to be used as a local instance.
-/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace BordismPresentation

attribute [local instance] Canon.Bridge.symMon

/-- The endomorphisms of the unit are a symmetric category. -/
@[reducible]
def unitEndSymmetric (N : SymMonBicat.{w, v, u}) :
    SymmetricCategory (N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit) :=
  inferInstanceAs (SymmetricCategory
    ((Canon.SymmetricMonoidalBicategoryData.unit : N.carrier) ⟶
      Canon.SymmetricMonoidalBicategoryData.unit))

end BordismPresentation
