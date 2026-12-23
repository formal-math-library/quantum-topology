import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.BaseChangeColimits
import Canon.Lemmas.DerivedGeometry.SimplicialModules.Proofs.TotalStable
import Canon.Lemmas.InfinityCat.ExactOfPreservesColimits
import Canon.Lemmas.InfinityCat.Stable.StableIso

/-!
# The modules over a simplicial algebra form a stable infinity-category

The fibres of the family of modules over simplicial algebras are localisations of complexes of
simplicial modules at the total quasi-isomorphisms, so they are stable, and their base changes,
preserving colimits, preserve zero objects.

## Main results

* `DerivedGeometry.isStableCategory_fibre_familyAt_simplicialModuleFamilyProj`.
* `DerivedGeometry.exists_isAssociatedFunctor_exact_simplicialModuleFamilyProj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization CobordismGeneral.Localisation SimplicialDifferential

namespace DerivedGeometry

open SimplicialModuleTuple

variable (k : Type u) [CommRing k]

/-- **The fibres of the family of modules over simplicial algebras are stable.** -/
theorem isStableCategory_fibre_familyAt_simplicialModuleFamilyProj
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) :
    IsStableCategory
      (InfinityCat.fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) A : SSet.{u + 1}) := by
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  have : IsIso (nerveBase k) := isIso_lift_nerveMap_fst_nerveSnd
  obtain ⟨hr, _, -, -, hfib⟩ := exists_toBase_fibre_localizations
    (fun X {i} f => X.exists_isStronglyCocartesian f) (isStableVertical_verticalQuasiIso k)
    (nerveBase k) (proj k) (nerveMap_base_comp k) (quasiIsoEdges k)
    (nerveEdges_verticalQuasiIso_iff k)
  obtain ⟨l, -, hl⟩ := hfib (singleBase A)
  have : Quasicategory (InfinityCat.fibre (simplicialModuleFamilyProj k)
      ((nerveBase k).app (op ⦋0⦌) (ComposableArrows.mk₀ (singleBase A))) : SSet.{u + 1}) :=
    @quasicategory_fibre _ _ _ hr.1 _
  have h := isStableCategory_totalQuasiIsos_localisation (D := ⟨_, this⟩)
    (isLocalizationAt_nerveMap_fibreResolution_comp A hl)
  exact isStableCategory_of_iso (fibreIsoOfIsPullback
    (isPullback_familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) (nerveEquiv.symm A)).symm h

/-- **Base change along a map of simplicial algebras is exact and preserves small colimits.** -/
theorem exists_isAssociatedFunctor_exact_simplicialModuleFamilyProj (L : SSet.{u + 1})
    {A B : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌} (φ : Edge A B) :
    ∃ F, IsAssociatedFunctor (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) φ F ∧
      PreservesColimitsOfShape L F ∧
      ∀ v, IsZeroVertex (InfinityCat.fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) A :
          SSet.{u + 1}) v →
        IsZeroVertex (InfinityCat.fibre (familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) B :
          SSet.{u + 1}) (F.app _ v) := by
  have hsA := isStableCategory_fibre_familyAt_simplicialModuleFamilyProj k A
  have hsB := isStableCategory_fibre_familyAt_simplicialModuleFamilyProj k B
  obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective A
  obtain ⟨B, rfl⟩ := nerveEquiv.symm.surjective B
  obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective φ
  obtain ⟨DA, DB, i, j, F, eA, eB, hA, hB, hP, hF⟩ := exists_isAssociatedFunctor_pushFunctor k φ
  obtain ⟨G, R, hG, -, ⟨adj⟩⟩ := exists_adjunction_pushFunctor φ hA hB
  have : Quasicategory DA.obj := DA.property
  have : Quasicategory DB.obj := DB.property
  have := hsA.quasicategory
  have := hsB.quasicategory
  have hFG : AreNaturallyEquivalent G.hom F :=
    areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hA DB.property
      (natEquiv_trans (areNaturallyEquivalent_iff_natEquiv.1 hG)
        (natEquiv_symm (areNaturallyEquivalent_iff_natEquiv.1 hP))))
  have hcol : ∀ K : SSet.{u + 1}, PreservesColimitsOfShape K (eA.hom ≫ F ≫ eB.hom) := fun K =>
    PreservesColimitsOfShape.iso_comp_iso eA eB fun c x hc =>
      (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hFG hc.1).1 (adj.isColimitCocone_comp hc)
  exact ⟨_, hF, hcol L, fun v hv => isZeroVertex_app_of_preservesSmallColimits
    ((preservesSmallColimits_iff.{u} _).2 fun K _ => hcol K) hsB.exists_zero hv⟩

end DerivedGeometry
