import Canon.Bridge.Proofs.InfinityCat.DerivedColimit.Cocomplete
import Canon.InfinityCat.DerivedCategory.Proofs.ChainLocalization
import Canon.Lemmas.Algebra.SimplicialModules.ConstantReplacement
import Canon.Lemmas.Algebra.SimplicialModules.Grothendieck
import Canon.Lemmas.DerivedGeometry.SimplicialModules.FibreLocalisation
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianSectionsRestrictColimits
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.ColimitsOfReplacement
import Canon.Lemmas.InfinityCat.DerivedCategory.Quasicategory
import Canon.Lemmas.InfinityCat.RelativeLocalization.FamilySegal

/-!
# Modules over a simplicial algebra have small colimits

The modules over a simplicial algebra are the complexes of simplicial modules localised at the
total quasi-isomorphisms, a reflective localisation of the derived infinity-category of simplicial
modules, which is cocomplete.  So the fibres of the family of modules over simplicial algebras
have small colimits.

## Main results

* `DerivedGeometry.hasColimitsOfShape_fibre_familyAt_simplicialModuleFamilyProj`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
  InfinityCat.RelativeLocalization SimplicialDifferential

namespace DerivedGeometry

open SimplicialModuleTuple

variable {k : Type u} [CommRing k]

/-- A localisation of complexes of simplicial modules at total quasi-isomorphisms has small
colimits. -/
theorem hasColimitsOfShape_totalQuasiIsos_localisation {A : SimplicialObject CommRingCat.{u}}
    {D : SSet.QCat.{u + 1}} {j : nerve (ModuleComplex A) ⟶ D.obj}
    (hj : IsLocalizationAt (nerveEdges (totalQuasiIsos A)) j) {L : SSet.{u + 1}}
    (hL : ∀ n, Small.{u} (L.obj n)) : HasColimitsOfShape L D.obj := by
  have : IsGrothendieckAbelian.{u} (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)) :=
    SimplicialDifferential.isGrothendieckAbelian _
  obtain ⟨q, hq⟩ := exists_isLocalizationAt_derivedInfinityCategory.{u}
    (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat))
  let D₀ : SSet.QCat.{u + 1} := ⟨derivedInfinityCategory
    (PresheafOfModules.{u} (A ⋙ forget₂ CommRingCat RingCat)), inferInstance⟩
  have h₁ := fun K => (HomologicalComplex.mem_quasiIso_iff _).2
    (quasiIso_toCotensorTotal_cotensorTotal (A := A) K)
  have h₂ := fun (K L : ModuleComplex A) (f : K ⟶ L) (hf : totalQuasiIsos A f) =>
    (HomologicalComplex.mem_quasiIso_iff _).2 (quasiIso_cotensorTotal_map hf)
  exact hasColimitsOfShape_of_replacement (W := HomologicalComplex.quasiIso _ (ComplexShape.down ℤ))
    (LA := D₀) (LB := D) (i := ObjectProperty.homMk q) (j := ObjectProperty.homMk j) hq hj
    (toCotensorTotal A) quasiIso_le_totalQuasiIsos h₂ totalQuasiIsos_toCotensorTotal h₁
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_derivedInfinityCategory.{u} _) hL)

variable (k) in
/-- **The fibres of the family of modules over simplicial algebras have small colimits.** -/
theorem hasColimitsOfShape_fibre_familyAt_simplicialModuleFamilyProj (L : SSet.{u + 1})
    (hL : ∀ n, Small.{u} (L.obj n))
    (A : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋0⦌) :
    HasColimitsOfShape L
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
  have h := hasColimitsOfShape_totalQuasiIsos_localisation (D := ⟨_, this⟩)
    (isLocalizationAt_nerveMap_fibreResolution_comp A hl) hL
  exact h.of_iso (fibreIsoOfIsPullback
    (isPullback_familyAt (simplicialModuleFamilyProj k) (NFin.pt 1)) (nerveEquiv.symm A)).symm

end DerivedGeometry
