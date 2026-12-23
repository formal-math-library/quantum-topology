import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualForms
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualIsoTransfer
import Canon.Lemmas.ClassicalLanglands.SixOperations.ClosedDualResolution

/-!
# Duality commutes with the direct image along a closed immersion

Along a closed immersion `g : X ⟶ Y` of smooth varieties `D_{Y←X} ⊗ I_X` is quasi-isomorphic to
`Hom(D_{Y←X}, g⁻¹I_Y)`, for `I_X` and `I_Y` the resolutions behind the dualities; so duality
commutes with `g_*` on holonomic complexes.

## Main results

* `ClassicalLanglands.ProperComparison.HolonomicPreservation.nonempty_holDual_comp_holPush_iso`
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry

namespace ClassicalLanglands.ProperComparison.HolonomicPreservation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- **Duality commutes with the direct image along a closed immersion** on holonomic complexes. -/
theorem nonempty_holDual_comp_holPush_iso (P : HolonomicPreservation.{w} k)
    {X Y : SmoothVariety k} (g : X ⟶ Y) (hg : IsClosedImmersion (toSchemeHom g)) :
    Nonempty (P.holDual X ⋙ P.holPush g ≅ (P.holPush g).op ⋙ P.holDual Y) := by
  have : IsClosedImmersion g.hom.left := hg
  obtain ⟨e⟩ := nonempty_transferSecondTensor_iso_transferFirstTensor g.hom
  obtain ⟨b, hb⟩ := exists_quasiIso_transferDualityResolution g.hom e
  exact P.nonempty_holDual_holPush_of_quasiIso g b (hb := hb)

end ClassicalLanglands.ProperComparison.HolonomicPreservation

end
