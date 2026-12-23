import Canon.AlgebraicTopology.Spectrum.Equivariant.Genuine
import Canon.HigherCat.InftyNCat
import Canon.Lemmas.InfinityCat.LocalizationExistence

/-!
# The quasicategory of complete n-fold Segal spaces

The nerve of the category of complete `n`-fold Segal spaces has a localisation at the levelwise
weak homotopy equivalences: localisations of simplicial sets at classes of edges exist.

## Main results

* `CobordismGeneral.Models.nonempty_nerveLocalization`
-/

universe u

open CategoryTheory Simplicial HigherCat

namespace CobordismGeneral.Models

/-- The quasicategory of complete `n`-fold Segal spaces exists. -/
theorem nonempty_nerveLocalization (n : ℕ) :
    Nonempty (SSet.NerveLocalization (InftyNCat.{u} n) (levelwiseWeakEquivalences n)) := by
  obtain ⟨L, i, hL, hi⟩ := InfinityCat.exists_isLocalizationAt (X := nerve (InftyNCat.{u} n))
    fun e => levelwiseWeakEquivalences n (e : ComposableArrows (InftyNCat.{u} n) 1).hom
  exact ⟨⟨L, hL, i, hi⟩⟩

end CobordismGeneral.Models
