import Canon.Bridge.Proofs.InfinityCat.SymMonExtension
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.LocalizationEquivalence
import Canon.Lemmas.InfinityCat.Segal.UnderlyingCriterion

/-!
# Symmetric monoidal localizations are detected on the underlying infinity-category

If a category over pointed finite sets has one symmetric monoidal localization at a class `W`
that restricts on the underlying infinity-category to the localization at `W₁`, every symmetric
monoidal functor out of it that inverts `W` and restricts there to a localization at `W₁` is a
localization at `W`.

## Main results

* `InfinityCat.isLocalizationAt_of_underlying`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open CobordismGeneral.Localisation (natEquiv_symm natEquiv_trans natEquiv_of_comp
  natEquiv_of_areNaturallyEquivalent areNaturallyEquivalent_of_natEquiv isLocalizationAt_of_natEquiv)

noncomputable section

namespace InfinityCat

variable {X L L' : SSet.{u}} [Quasicategory X] {pX : X ⟶ NFin.{u}} {p : L ⟶ NFin.{u}}
  {p' : L' ⟶ NFin.{u}} {W : X _⦋1⦌ → Prop} {W₁ : (underlying pX : SSet.{u}) _⦋1⦌ → Prop}

/-- A symmetric monoidal functor that inverts a class and is a localization of underlying
infinity-categories is a localization, given one symmetric monoidal localization with that
underlying one. -/
theorem isLocalizationAt_of_underlying (hX : IsCoCartesianFibration pX)
    (hp' : IsSymmetricMonoidal p') {l' : X ⟶ L'} (hl' : IsSymMonFunctor pX p' l')
    (hloc' : IsLocalizationAt W l')
    (h₁' : IsLocalizationAt W₁ (fibreMap l' hl'.1 (NFin.pt 1)))
    (hp : IsSymmetricMonoidal p) {l : X ⟶ L} (hl : IsSymMonFunctor pX p l)
    (hW : LocalizationExistence.InvertsEdges W l)
    (h₁ : IsLocalizationAt W₁ (fibreMap l hl.1 (NFin.pt 1))) :
    IsLocalizationAt W l := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : InnerFibration pX := hX.1
  have : InnerFibration p := hp.isCoCartesianFibration.1
  have : InnerFibration p' := hp'.isCoCartesianFibration.1
  have : Quasicategory L := quasicategory_of_innerFibration p
  have : Quasicategory L' := quasicategory_of_innerFibration p'
  obtain ⟨φ, hφ, hne⟩ :=
    exists_symMonFunctor_extension hloc' hX hl' hp.isCoCartesianFibration hl hW
  have hcomp : (l' ≫ φ) ≫ p = pX := by rw [Category.assoc, hφ.1, hl'.1]
  have e : fibreMap l' hl'.1 (NFin.pt 1) ≫ fibreMap φ hφ.1 (NFin.pt 1) =
      fibreMap (l' ≫ φ) hcomp (NFin.pt 1) := by
    rw [← cancel_mono (fibre p (NFin.pt 1)).ι, Category.assoc, Straightening.fibreMap_ι,
      Straightening.fibreMap_ι, ← Category.assoc, Straightening.fibreMap_ι, Category.assoc]
  obtain ⟨T, hT, hTl⟩ := exists_isEquivalence_of_isLocalizationAt h₁' h₁
  have hE : IsEquivalence φ := hφ.isEquivalence_of_underlying hp' hp
    (hT.of_areNaturallyEquivalent (areNaturallyEquivalent_of_natEquiv
      (natEquiv_of_comp h₁' hT.2.1 (natEquiv_trans hTl (natEquiv_symm
        (natEquiv_of_areNaturallyEquivalent (e ▸ hne.fibreMap (p := pX) (hF := hcomp)
          (hG := hl.1) (NFin.pt 1))))))))
  exact isLocalizationAt_of_natEquiv inferInstance inferInstance
    (isLocalizationAt_comp_of_isEquivalence hloc' hE)
    (natEquiv_of_areNaturallyEquivalent hne.areNaturallyEquivalent)

end InfinityCat
