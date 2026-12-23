import Canon.DerivedGeometry.IndCoherentPushforward
import Canon.Lemmas.DerivedGeometry.IndCoherent.AffineIndCategory

/-!
# Ind-extensions on affine schemes with perfect coherent sheaves

Let the quasi-coherent sheaves on an affine scheme be an Ind-completion of the coherent ones, as
they are if the scheme is smooth.  Then the inclusion of the coherent sheaves has an ind-extension,
and each one is an equivalence from the ind-coherent to the quasi-coherent sheaves.

## Main results

* `DerivedGeometry.Prestack.exists_isIndExtension_isEquivalence`: existence.
* `DerivedGeometry.Prestack.IsIndExtension.isEquivalence`: each one is an equivalence.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Z : Prestack k} {z : Z.points _⦋0⦌}
  (hZ : IsSchemeAlmostFiniteType Z) (hz : IsStronglyInitial z)
  (hI : IsIndCompletion.{u} (coherentSheavesIncl Z))
include hZ hz hI

/-- The inclusion of the coherent sheaves has an ind-extension, an equivalence. -/
theorem exists_isIndExtension_isEquivalence :
    ∃ (j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1}))
      (Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})),
      IsIndExtension j Ψ ∧ IsEquivalence Ψ :=
  exists_isFilteredExtension_isEquivalence hZ hz hI

/-- **Each ind-extension of the inclusion of the coherent sheaves is an equivalence.** -/
theorem IsIndExtension.isEquivalence
    {j : coherentSheaves Z ⟶ (indCoherentSheaves Z : SSet.{u + 1})}
    {Ψ : (indCoherentSheaves Z : SSet.{u + 1}) ⟶ (QCoh Z : SSet.{u + 1})}
    (h : IsIndExtension j Ψ) : IsEquivalence Ψ :=
  isEquivalence_of_isFilteredExtension hZ hz hI h.1 h.2

end DerivedGeometry.Prestack
