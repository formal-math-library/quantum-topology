import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal
import Canon.FurtherNotions.LocalObject
import Canon.Export.Higher.MappingSpacePostcomp

/-!
# Local fibrant objects by strict mapping spaces
-/

universe u

open CategoryTheory Limits SimplicialPresheaf

namespace ComparisonTheorems.LocalObject

/-- Let `J` be a small category, and give the functors from `J` to simplicial sets the injective
model structure.

* Every object is cofibrant.
* Every object `Z` has a fibrant replacement, and the homotopy function complexes `map(-, Z)` formed
  with two of them are naturally weakly equivalent.
* If `Z` is fibrant and `Z ⟶ RZ` is a fibrant replacement, then the induced map
  `Map(A, Z) ⟶ Map(A, RZ)` is a weak equivalence for every object `A`, and it is natural in `A`.
* For every class `S` of morphisms, the objects `Z` with `SimplicialPresheaf.IsLocal S Z` are the
  fibrant objects that are `S`-local, and they are the fibrant objects of the left Bousfield
  localisation at `S`.

Catalogue: qt-thm-w-std-bridge-2-33-is-local
First proved or stated (we believe): Standard. -/
theorem isLocal_iff_isLocalObject {J : Type u} [SmallCategory J] :
    (∀ A : J ⥤ SSet.{u}, injectiveCofibrations J (initial.to A)) ∧
    (∀ Z : J ⥤ SSet.{u}, Nonempty (FibrantReplacement Z) ∧
      ∀ R R' : FibrantReplacement Z,
        ∃ η : homotopyFunctionComplex R ⟶ homotopyFunctionComplex R',
          ∀ A, SSet.weakEquivalences (η.app A)) ∧
    (∀ Z : J ⥤ SSet.{u}, injectiveFibrations J (terminal.from Z) → ∀ R : FibrantReplacement Z,
      (∀ A, SSet.weakEquivalences (Export.mappingSpacePostcomp A R.map)) ∧
      ∀ ⦃A B : J ⥤ SSet.{u}⦄ (s : A ⟶ B),
        Export.mappingSpacePostcomp B R.map ≫ (homotopyFunctionComplex R).map s.op =
          mappingSpacePrecomp s Z ≫ Export.mappingSpacePostcomp A R.map) ∧
    ∀ (S : MorphismProperty (J ⥤ SSet.{u})) (Z : J ⥤ SSet.{u}),
      (IsLocal S Z ↔ injectiveFibrations J (terminal.from Z) ∧ IsLocalObject S Z) ∧
      (IsLocal S Z ↔ localFibrations S (terminal.from Z)) :=
  sorry

end ComparisonTheorems.LocalObject
