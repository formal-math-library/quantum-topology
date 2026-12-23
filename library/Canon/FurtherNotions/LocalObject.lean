/-
Homotopy function complexes and local objects for diagrams of simplicial sets.
-/
import Canon.AlgebraicTopology.SimplicialSet.Smooth
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Local objects

The functors from a small category `J` to simplicial sets have the injective model structure, in
which the cofibrations are the levelwise monomorphisms and the weak equivalences the levelwise weak
homotopy equivalences. The homotopy function complex `map(A, Z)` is the simplicial set of maps from
`A` to a fibrant replacement of `Z`. An object is local for a class of morphisms when these induce
weak equivalences of homotopy function complexes into it. Fibrancy is not part of this notion.

## Main definitions

* `ComparisonTheorems.LocalObject.FibrantReplacement Z`: a weak equivalence from `Z` to a fibrant object.
* `ComparisonTheorems.LocalObject.homotopyFunctionComplex R`: the functor `A ↦ map(A, Z)`, formed with the
  fibrant replacement `R` of `Z`.
* `ComparisonTheorems.LocalObject.IsLocalObject S Z`: the object `Z` is `S`-local.
-/

universe u

open CategoryTheory Limits SimplicialPresheaf

noncomputable section

namespace ComparisonTheorems.LocalObject

variable {J : Type u} [SmallCategory J]

/-- A **fibrant replacement** of a functor `Z` from a small category `J` to simplicial sets, in the
injective model structure: an injectively fibrant functor with a levelwise weak homotopy equivalence
from `Z` to it.

See more: johnson-freyd-scheimbauer-oplax-transformations p.81
See more: grady-pavlov-extended-field-theories-local p.9
Convention: the map from `Z` is any weak equivalence and need not be a cofibration. -/
structure FibrantReplacement (Z : J ⥤ SSet.{u}) where
  /-- The replacement, a functor to simplicial sets. -/
  obj : J ⥤ SSet.{u}
  /-- The map from `Z` to its replacement. -/
  map : Z ⟶ obj
  /-- The map from `Z` is a levelwise weak homotopy equivalence. -/
  weakEquivalence : injectiveWeakEquivalences J map
  /-- The replacement is injectively fibrant. -/
  fibrant : injectiveFibrations J (terminal.from obj)

/-- The **homotopy function complex** `map(A, Z)` of functors from a small category to simplicial
sets, in the injective model structure: the simplicial set `Map(A, RZ)` of maps from `A` to a
fibrant replacement `RZ` of `Z`. It is a contravariant functor of `A`, on which a morphism `A ⟶ B`
acts by composition. These complexes test local objects:
`CategoryTheory.SimplicialPresheaf.isLocal_iff_homotopyFunctionComplex`.

See more: johnson-freyd-scheimbauer-oplax-transformations p.80
See more: johnson-freyd-scheimbauer-oplax-transformations p.81
See more: grady-pavlov-extended-field-theories-local p.13
Convention: every functor is cofibrant in the injective model structure, so `A` is its own cofibrant replacement. -/
def homotopyFunctionComplex {Z : J ⥤ SSet.{u}} (R : FibrantReplacement Z) :
    (J ⥤ SSet.{u})ᵒᵖ ⥤ SSet.{u} where
  obj A := mappingSpace A.unop R.obj
  map s := mappingSpacePrecomp s.unop R.obj
  map_id _ := SSet.KanHomotopy.mappingSpacePrecomp_id _ _
  map_comp _ _ := SSet.KanHomotopy.mappingSpacePrecomp_comp _ _ _

/-- A functor `Z` from a small category to simplicial sets is **`S`-local**, for a class `S` of
morphisms, when every `s : A ⟶ B` in `S` induces a weak equivalence `map(B, Z) ⟶ map(A, Z)` of
homotopy function complexes, whichever fibrant replacement of `Z` these are formed with. The functor
`Z` itself need not be fibrant.

See more: grady-pavlov-extended-field-theories-local p.9
See more: johnson-freyd-scheimbauer-oplax-transformations p.81
Convention: the model category is the injective one on the functors from a small category to simplicial sets. -/
def IsLocalObject (S : MorphismProperty (J ⥤ SSet.{u})) (Z : J ⥤ SSet.{u}) : Prop :=
  ∀ (R : FibrantReplacement Z) ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B), S s →
    SSet.weakEquivalences ((homotopyFunctionComplex R).map s.op)

end ComparisonTheorems.LocalObject

end
