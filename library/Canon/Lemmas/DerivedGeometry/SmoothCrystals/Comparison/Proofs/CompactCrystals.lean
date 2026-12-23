import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Comparison.Proofs.SectionsLocalisation
import Canon.Lemmas.InfinityCat.LocalizationDescent
import Canon.Lemmas.InfinityCat.Proofs.CompactFiniteSums

/-!
# Crystals of compact complexes are compact

The homotopy category of a localisation of complexes at quasi-isomorphisms is the derived
category.  So, when the crystals are such a localisation, the crystal of a complex of modules over
the operators is compact as soon as every map from the complex to a coproduct in the derived
category factors through finitely many summands.

## Main results

* `InfinityCat.factorsFiniteSums_hoObj_of_isLocalizationAt`;
* `DerivedGeometry.SmoothCrystals.PointModels.isCardinalCompact_crystalSections`.
-/

noncomputable section

universe w u

open CategoryTheory Limits Opposite Simplicial SSet InfinityCat CobordismGeneral.Localisation
open InfinityFoundations
open CategoryTheory.Triangulated (CompactThick.factorsFiniteSums factorsFiniteSums_of_fullyFaithful)

namespace InfinityCat

variable {A : Type (u + 1)} [Category.{u} A] [Abelian A] [HasDerivedCategory.{w} A]
  {L : SSet.{u + 1}}

/-- In a localisation of complexes at quasi-isomorphisms the image of a complex that factors maps
to coproducts through finite sums in the derived category does so as well. -/
theorem factorsFiniteSums_hoObj_of_isLocalizationAt
    [HasCoproducts.{u} (DerivedCategory A)] (hL : IsStableCategory L)
    {i : nerve (CochainComplex A ℤ) ⟶ L}
    (hi : IsLocalizationAt (nerveEdges (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))) i)
    {K : CochainComplex A ℤ}
    (hK : CompactThick.factorsFiniteSums.{u} (DerivedCategory A) (DerivedCategory.Q.obj K)) :
    letI := hoPreadditive hL
    CompactThick.factorsFiniteSums.{u} (hoFunctor.obj L)
      (SSet.hoObj (i.app (op ⦋0⦌) (ComposableArrows.mk₀ K))) := by
  have := hL.quasicategory
  let := hoPreadditive hL
  have := hasZeroObject_hoFunctor hL.exists_zero
  have : HasBinaryBiproducts (hoFunctor.obj L) := hasBinaryBiproducts_hoFunctor hL
  let G : CochainComplex A ℤ ⥤ hoFunctor.obj L :=
    nerveToHo ⋙ SSet.Truncated.mapHomotopyCategory ((truncation 2).map i)
  have : G.IsLocalization (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)) :=
    isLocalization_nerveToHo_comp hi
  let E := Localization.uniq G DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
  have : E.functor.Additive :=
    have := preservesBinaryBiproducts_of_preservesBinaryProducts E.functor
    Functor.additive_of_preservesBinaryBiproducts E.functor
  exact factorsFiniteSums_of_fullyFaithful (F := E.functor)
    ((CompactThick.factorsFiniteSums.{u} _).prop_of_iso
      (((Localization.compUniqFunctor G DerivedCategory.Q
        (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).app K).symm) hK)

end InfinityCat

namespace DerivedGeometry.SmoothCrystals.PointModels

attribute [local instance] functionsModule

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]
  [Algebra.FiniteType k R] [∀ n, Module.Finite R (PrincipalParts k R n)]
  [∀ n, Module.Projective R (PrincipalParts k R n)] {Q : PointModels k R}

/-- **The crystal of a complex that is compact in the derived category is compact.** -/
theorem isCardinalCompact_crystalSections
    [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k R))]
    [HasCoproducts.{u} (DerivedCategory (ModuleCat.{u} (differentialOperators k R)))]
    (hQ : Q.IsResolved) (hC : CorepresentsEvaluation hQ)
    {K : CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ}
    (hK : CompactThick.factorsFiniteSums.{u} _ (DerivedCategory.Q.obj K)) :
    SSet.IsCardinalCompact.{u} Cardinal.aleph0
      ((crystalSections hQ).app (op ⦋0⦌) (ComposableArrows.mk₀ K)) := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hS := Q.isStableCategory_sections
  have := hS.quasicategory
  have hSc : SSet.IsCocomplete.{u} Q.sections :=
    isCocomplete_of_hasColimitsOfShape fun K hK => Q.hasColimitsOfShape_sections hK
  let := hasZeroObject_hoFunctor hS.exists_zero
  let := hoPreadditive hS
  let := suspensionHasShift hS
  let := additive_shiftFunctor_hoFunctor hS
  let := cofiberPretriangulated hS (suspensionShiftIso hS)
  exact (isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete hS hSc _).2
    (factorsFiniteSums_hoObj_of_isLocalizationAt hS (isLocalizationAt_crystalSections hQ hC) hK)

end DerivedGeometry.SmoothCrystals.PointModels

end
