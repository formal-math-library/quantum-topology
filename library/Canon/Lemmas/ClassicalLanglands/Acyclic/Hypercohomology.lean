import Canon.ClassicalLanglands.Hypercohomology
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Canon.Lemmas.ClassicalLanglands.Acyclic.Sections
import Mathlib.AlgebraicGeometry.StructureSheaf

/-!
# Hypercohomology on a spectrum by global sections

A bounded below complex of sheaves of modules on `Spec R` whose terms split over basic opens has
as hypercohomology the cohomology of its complex of global sections. So the hypercohomology
vanishes when that complex is exact.

## Main results

* `ClassicalLanglands.nonempty_hypercohomologyIso_of_splitsOnBasicOpens`
* `ClassicalLanglands.isZero_hypercohomology_of_splitsOnBasicOpens`
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {R : Type u} [CommRing R]

/-- A quasi-isomorphism induces an isomorphism in hypercohomology. -/
theorem isIso_hypercohomology_map_of_quasiIso {X : TopCat.{u}} (n : ℤ)
    {K L : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k) X)} (f : K ⟶ L)
    (hf : QuasiIso f.hom) : IsIso ((hypercohomology k X n).map f) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  have : IsIso (DerivedCategory.Plus.Q.map f) :=
    Localization.inverts DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso _) _
      (by
        rw [HomotopyCategory.Plus.quasiIso_iff]
        exact fun i => (NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors _ _ i) f.hom).2
          ((quasiIsoAt_iff_isIso_homologyMap f.hom i).1 (hf.quasiIsoAt i)))
  dsimp only [hypercohomology, Functor.comp_map]
  infer_instance

/-- Hypercohomology of a complex of injective sheaves is the cohomology of its global sections. -/
theorem nonempty_hypercohomologyIso_of_injective {X : TopCat.{u}} (n : ℤ)
    (L : CochainComplex.Plus (InjectiveObject (TopCat.Sheaf (ModuleCat.{u} k) X))) :
    Nonempty ((hypercohomology k X n).obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L) ≅
      (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj).homology n) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} k) X)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  exact ⟨(DerivedCategory.Plus.homologyFunctor _ n).mapIso
      (asIso ((globalSections k X).rightDerivedFunctorPlusUnit.app
        ((HomotopyCategory.Plus.quotient _).obj
          ((InjectiveObject.ι _).mapCochainComplexPlus.obj L)))).symm ≪≫
    (DerivedCategory.homologyFunctor _ n).mapIso
      ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} k)).app _) ≪≫
    (DerivedCategory.homologyFunctorFactors _ n).app _⟩

/-- Hypercohomology on a spectrum of a bounded below complex of sheaves splitting over basic
opens is the cohomology of its global sections. -/
theorem nonempty_hypercohomologyIso_of_splitsOnBasicOpens
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k)
      (AlgebraicGeometry.PrimeSpectrum.Top R)))
    (hK : ∀ i, TopCat.Sheaf.SplitsOnBasicOpens (R := R) (K.obj.X i)) (n : ℤ) :
    Nonempty ((hypercohomology k (AlgebraicGeometry.PrimeSpectrum.Top R) n).obj K ≅
      (((globalSections k (AlgebraicGeometry.PrimeSpectrum.Top R)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K.obj).homology n) := by
  let X := AlgebraicGeometry.PrimeSpectrum.Top R
  obtain ⟨a, ha⟩ := K.property
  obtain ⟨L, hL, f, hf⟩ := CochainComplex.Plus.exists_quasiIso_injective K a
  have hfi : QuasiIso f.hom := hf
  have := isIso_hypercohomology_map_of_quasiIso (k := k) n f hfi
  obtain ⟨e⟩ := nonempty_hypercohomologyIso_of_injective (k := k) n L
  have hLa : CochainComplex.IsStrictlyGE
      ((InjectiveObject.ι _).mapCochainComplexPlus.obj L).obj a :=
    (CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι _) _).2 hL
  have hq : QuasiIso (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) :=
    TopCat.Sheaf.quasiIso_globalSections_of_splitsOnBasicOpens (R := R) f.hom hfi a
      (fun i hi => @CochainComplex.isZero_of_isStrictlyGE _ _ _ _ a i hi ha)
      (fun i hi => @CochainComplex.isZero_of_isStrictlyGE _ _ _ _ a i hi hLa) hK
      fun i => @TopCat.Sheaf.splitsOnBasicOpens_of_injective k _ R _ _ (L.obj.X i).property
  have := (quasiIsoAt_iff_isIso_homologyMap _ n).1 (hq.quasiIsoAt n)
  exact ⟨asIso ((hypercohomology k X n).map f) ≪≫ e ≪≫
    (asIso (HomologicalComplex.homologyMap
      (((globalSections k X).mapHomologicalComplex (ComplexShape.up ℤ)).map f.hom) n)).symm⟩

/-- If moreover the global sections are exact in degree `n`, the hypercohomology vanishes
there. -/
theorem isZero_hypercohomology_of_splitsOnBasicOpens
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{u} k)
      (AlgebraicGeometry.PrimeSpectrum.Top R)))
    (hK : ∀ i, TopCat.Sheaf.SplitsOnBasicOpens (R := R) (K.obj.X i)) (n : ℤ)
    (hn : (((globalSections k (AlgebraicGeometry.PrimeSpectrum.Top R)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K.obj).ExactAt n) :
    IsZero ((hypercohomology k (AlgebraicGeometry.PrimeSpectrum.Top R) n).obj K) := by
  obtain ⟨e⟩ := nonempty_hypercohomologyIso_of_splitsOnBasicOpens K hK n
  exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 hn).of_iso e

end ClassicalLanglands

end
