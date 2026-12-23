/-
Equivalences of bicategories.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence

/-!
# Equivalences of bicategories

* `DefectTQFT.IsBicategoryEquivalence F`: the pseudofunctor `F` is an equivalence of bicategories.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace DefectTQFT

open CategoryTheory Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]

/-- A pseudofunctor is an **equivalence of bicategories** when it is fully faithful, an
equivalence of categories on 1-morphisms between any two objects, and essentially surjective,
every object of the target being equivalent to the value at some object.

See more: kmrs-domain-walls-between p.19
Convention: equivalence is taken by this criterion, which the source gives along with the one by an inverse up to isomorphism. -/
def IsBicategoryEquivalence (F : Pseudofunctor B C) : Prop :=
  F.IsBiequivalence

end DefectTQFT
