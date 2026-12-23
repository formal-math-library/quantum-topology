import Canon.Lemmas.ClassicalLanglands.AlgebraicStack.MultiplicativeGroup
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.AffineDifferentials
import Canon.Lemmas.ClassicalLanglands.LocalSystemCohomology.AffineLine

/-!
# De Rham cohomology of the affine line and of the multiplicative group

In characteristic zero the first de Rham cohomology of the trivial representation vanishes on the
affine line and is one-dimensional on the multiplicative group, for every local system over a
field.

## Main results

* `LocalSystemCohomology.subsingleton_deRhamCohomology_affineLine`.
* `LocalSystemCohomology.nonempty_deRhamCohomology_multiplicativeGroup_equiv`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct KaehlerDifferential
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)

namespace LocalSystemCohomology

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **On the affine line the first cohomology of the trivial representation vanishes.** -/
theorem subsingleton_deRhamCohomology_affineLine
    (A : LocalSystemPoint (affineLine k)
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Subsingleton (A.deRhamCohomology (FDComod.unitObj k H) 1) := by
  obtain ⟨e⟩ := nonempty_deRhamCohomology_one_equiv_modExact A hA
  have := subsingleton_modExact_polynomial k
  exact e.toEquiv.subsingleton

/-- **On the multiplicative group the first cohomology of the trivial representation is
one-dimensional.** -/
theorem nonempty_deRhamCohomology_multiplicativeGroup_equiv
    (A : LocalSystemPoint (multiplicativeGroup k)
      ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
    (hA : IsField A.toBunPoint.algebra) :
    Nonempty (A.deRhamCohomology (FDComod.unitObj k H) 1 ≃ₗ[A.toBunPoint.algebra]
      A.toBunPoint.algebra) := by
  obtain ⟨e⟩ := nonempty_deRhamCohomology_one_equiv_modExact A hA
  obtain ⟨f⟩ := nonempty_modExact_laurent k
  exact ⟨e.trans ((f.baseChange k A.toBunPoint.algebra _ _).trans
    (AlgebraTensorModule.rid k A.toBunPoint.algebra A.toBunPoint.algebra))⟩

end LocalSystemCohomology
