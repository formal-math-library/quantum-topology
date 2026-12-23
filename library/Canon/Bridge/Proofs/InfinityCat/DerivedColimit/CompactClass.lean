import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Cocomplete
import Canon.Bridge.Proofs.InfinityCat.DerivedStable.Stable
import Canon.Lemmas.Algebra.Homology.DerivedCategory.GrothendieckTStructure
import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.InfinityCat.DerivedCategory.DerivedEquivalence
import Canon.Lemmas.InfinityCat.LeftClasses.Compact
import Canon.Lemmas.InfinityCat.LeftClasses.TriangulatedInputs

/-!
# Compactness in the derived infinity-category from compactness in the derived category

The derived infinity-category is stable and cocomplete and its homotopy category is the derived
category, so an object that is compact in the derived category is compact in it (Lurie, *Higher
algebra*, Proposition 1.4.4.1).

## Main results

* `InfinityCat.isCardinalCompact_derived_of_factorsFiniteSums`.
-/

universe w' w v u

open CategoryTheory Limits SSet Simplicial Opposite
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace InfinityCat

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{w} A]
  [HasDerivedCategory.{w'} A]

/-- An object that is compact in the derived category is compact in the derived
infinity-category. -/
theorem isCardinalCompact_derived_of_factorsFiniteSums [UnivLE.{w, max u v}]
    [Small.{w} (ULift.{max u v} ℕ)] {x : (derivedInfinityCategory A) _⦋0⦌}
    (hx : factorsFiniteSums.{w} (DerivedCategory A) ((DerivedHo.toDerived A).obj (hoObj x))) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x := by
  let F := DerivedHo.toDerived A
  have : F.IsEquivalence := DerivedHo.isEquivalence_toDerived.{w', w}
  let E := F.asEquivalence
  let : Preadditive ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory :=
    Preadditive.ofFullyFaithful E.fullyFaithfulFunctor
  have : E.functor.Additive := E.fullyFaithfulFunctor.additive_ofFullyFaithful
  have : F.Additive := this
  have : HasCoproducts.{w} ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory :=
    fun J => Adjunction.hasColimitsOfShape_of_equivalence F
  exact isCardinalCompact_aleph0_of_meetsFinitely (isStableCategory_derivedInfinityCategory A)
    (isCocomplete_derivedInfinityCategory A)
    (LeftClass.meetsFinitely_of_factorsFiniteSums (factorsFiniteSums_of_fullyFaithful (F := F) hx))
    (LeftClass.liftsAlong_of_isEquivalence F _)

end InfinityCat

end
