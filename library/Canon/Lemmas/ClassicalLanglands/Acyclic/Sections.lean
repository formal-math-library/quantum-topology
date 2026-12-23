import Canon.Lemmas.ClassicalLanglands.AcyclicComplexes
import Canon.Lemmas.ClassicalLanglands.Acyclic.Splitting
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.CategoryTheory.Sites.Abelian

/-!
# Sections of quasi-isomorphisms on a spectrum

A quasi-isomorphism between bounded below complexes of sheaves which split over basic opens
stays one on sections over a basic open, in particular on global sections. Thus hypercohomology
on a spectrum can be computed by the global sections of such a complex.

## Main results

* `TopCat.Sheaf.exactAt_sections_of_splitsOnBasicOpens`
* `TopCat.Sheaf.quasiIso_sections_of_splitsOnBasicOpens`
* `TopCat.Sheaf.quasiIso_globalSections_of_splitsOnBasicOpens`
-/

noncomputable section

open CategoryTheory Opposite TopologicalSpace PrimeSpectrum Limits

universe u

namespace TopCat.Sheaf

/-- Sections of sheaves of modules over an open, as a functor. -/
def sectionsFunctor {X : TopCat.{u}} (k : Type u) [Ring k] (U : Opens X) :
    TopCat.Sheaf (ModuleCat.{u} k) X ⥤ ModuleCat.{u} k :=
  sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙ (evaluation _ _).obj (op U)

/-- Taking sections is additive. -/
instance {X : TopCat.{u}} (k : Type u) [Ring k] (U : Opens X) :
    (sectionsFunctor k U).Additive :=
  inferInstanceAs (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{u} k) ⋙
    (evaluation _ _).obj (op U)).Additive

variable {R : Type u} [CommRing R] {k : Type u} [Ring k]

/-- A bounded below exact complex of sheaves splitting over basic opens has exact sections on
basic opens, as complexes of modules. -/
theorem exactAt_sections_of_splitsOnBasicOpens
    (C : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (PrimeSpectrum R))) ℤ) (N : ℤ)
    (hN : ∀ i < N, IsZero (C.X i)) (hex : ∀ i, C.ExactAt i)
    (hsplit : ∀ i, SplitsOnBasicOpens (C.X i)) (c : R) (n : ℤ) :
    (((sectionsFunctor k (X := TopCat.of (PrimeSpectrum R)) (basicOpen c)).mapHomologicalComplex
      _).obj C).ExactAt n := by
  rw [HomologicalComplex.exactAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  exact fun s hs => exists_d_eq_of_splitsOnBasicOpens C N hN hex hsplit n c s hs

/-- A quasi-isomorphism of bounded below complexes of sheaves splitting over basic opens is one
on sections over basic opens. -/
theorem quasiIso_sections_of_splitsOnBasicOpens
    {K L : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (PrimeSpectrum R))) ℤ}
    (φ : K ⟶ L) (hφ : QuasiIso φ) (N : ℤ) (hK : ∀ i < N, IsZero (K.X i))
    (hL : ∀ i < N, IsZero (L.X i)) (hsK : ∀ i, SplitsOnBasicOpens (K.X i))
    (hsL : ∀ i, SplitsOnBasicOpens (L.X i)) (c : R) :
    QuasiIso (((sectionsFunctor k (X := TopCat.of (PrimeSpectrum R))
      (basicOpen c)).mapHomologicalComplex _).map φ) := by
  refine (CochainComplex.quasiIso_iff_acyclic_mappingCone _).2 fun n =>
    (exactAt_sections_of_splitsOnBasicOpens _ (N - 1) (fun i hi => ?_)
      ((CochainComplex.quasiIso_iff_acyclic_mappingCone φ).1 hφ) (fun i => ?_) c n).of_iso
      (CochainComplex.mappingCone.mapHomologicalComplexIso φ _)
  · exact IsZero.of_iso ((biprod_isZero_iff _ _).2 ⟨hK (i + 1) (by omega), hL i (by omega)⟩)
      (HomologicalComplex.homotopyCofiber.XIsoBiprod φ i (i + 1) rfl)
  · exact (hsK (i + 1)).of_add (hsL i) _ _ _ _
      (CochainComplex.mappingCone.id_X φ i (i + 1) rfl)

/-- A quasi-isomorphism of bounded below complexes of sheaves splitting over basic opens is one
on global sections. -/
theorem quasiIso_globalSections_of_splitsOnBasicOpens
    {K L : CochainComplex (TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of (PrimeSpectrum R))) ℤ}
    (φ : K ⟶ L) (hφ : QuasiIso φ) (N : ℤ) (hK : ∀ i < N, IsZero (K.X i))
    (hL : ∀ i < N, IsZero (L.X i)) (hsK : ∀ i, SplitsOnBasicOpens (K.X i))
    (hsL : ∀ i, SplitsOnBasicOpens (L.X i)) :
    QuasiIso (((sectionsFunctor k (X := TopCat.of (PrimeSpectrum R))
      ⊤).mapHomologicalComplex _).map φ) := by
  have := quasiIso_sections_of_splitsOnBasicOpens φ hφ N hK hL hsK hsL 1
  rwa [basicOpen_one] at this

end TopCat.Sheaf
