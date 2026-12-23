/-
Pseudofunctors restricted to full sub-bicategories.
-/
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor
import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Restrictions of pseudofunctors

* `DefectTQFT.IsRestriction L P`: the pseudofunctor `L` between induced bicategories is the
  restriction of `P`, the square with the forgetful pseudofunctors commuting on the nose.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃ u₄

namespace DefectTQFT

open CategoryTheory Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {S : Type u₃} {T : Type u₄} {f : S → B} {g : T → C}

/-- A pseudofunctor `L` between full sub-bicategories of `B` and `C` is the **restriction** of
`P : B → C`: followed by the forgetful pseudofunctor it equals the forgetful pseudofunctor
followed by `P`.

See more: kmrs-domain-walls-between p.28
Convention: equality of pseudofunctors, that is commutation on the nose as the source says; full sub-bicategories are Mathlib's induced bicategories. -/
def IsRestriction (L : Pseudofunctor (InducedBicategory B f) (InducedBicategory C g))
    (P : Pseudofunctor B C) : Prop :=
  L.comp InducedBicategory.forget.toPseudofunctor =
    InducedBicategory.forget.toPseudofunctor.comp P

end DefectTQFT
