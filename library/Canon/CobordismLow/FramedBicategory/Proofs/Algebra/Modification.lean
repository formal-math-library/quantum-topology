/-
Modifications out of the free bicategory on a fully dual pair.
-/
import Canon.CobordismLow.FramedBicategory.Proofs.Algebra.DualData
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationFaithful
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Generators.Modification
import Canon.Other.Proofs.TQFT.Extended.BraidedElbows

/-!
# Modifications at the positive point

A family of 2-cells compatible with the structure of two transformations which is natural at the
evaluation of fully dual data and at its right adjoint is natural at the left adjoint and at the
coevaluation: both are composites of the right adjoint, the evaluation, structure 1-morphisms and
their inverses. Hence a modification out of the free bicategory on a fully dual pair is the same
as an invertible 2-cell between the components at the positive point.

## Main results

* `CobordismLow.FullyDualData.isNaturalAt_evLeft_and_coev`: naturality at the remaining elbows.
* `CobordismLow.FreeFramed.existsUnique_modification`: extension from the positive point.
-/

universe w v u w' v' u'

namespace CobordismLow

open CategoryTheory Bicategory Canon Canon.SymmetricMonoidalBicategoryData
  Canon.SymmetricMonoidalTransformation

variable {C : Type u'} [Bicategory.{w', v'} C] [SymmetricMonoidalBicategory C]

/-- A compatible family natural at the evaluation of fully dual data and at its right adjoint is
natural at its left adjoint and at the coevaluation. -/
theorem FullyDualData.isNaturalAt_evLeft_and_coev {M : Type u} [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategory M] (D : FullyDualData M)
    {H K : SymmetricMonoidalHomomorphism M C} {θ θ' : SymmetricMonoidalTransformation H K}
    {m : ∀ a, θ.app a ⟶ θ'.app a} (hm : IsStructureCompatible θ θ' m)
    (hev : IsNaturalAt θ θ' m D.ev) (hR : IsNaturalAt θ θ' m D.evRight) :
    IsNaturalAt θ θ' m D.evLeft ∧ IsNaturalAt θ θ' m D.coev := by
  let d := D.dualData
  have hid : IsNaturalAt θ θ' m (𝟙 D.plus) := isNaturalAt_id _
  have htr : IsNaturalAt θ θ' m (d.transpose D.evRight) :=
    ((isNaturalAt_leftUnitor hm D.minus).inverse (WeakInverse.ofEquivalence _)).comp
      ((IsNaturalAt.tensor hm (hR.comp (isNaturalAt_braiding hm _ _)) (isNaturalAt_id _)).comp
        ((isNaturalAt_associator hm _ _ _).comp
          ((IsNaturalAt.tensor hm (isNaturalAt_id _) hev).comp
            ((isNaturalAt_rightUnitor hm D.minus).inverse (WeakInverse.ofEquivalence _)))))
  obtain ⟨⟨p⟩, ⟨q⟩⟩ := d.nonempty_inverse_transpose D.adjLeft D.adjRight
  obtain ⟨iL⟩ := d.nonempty_iso_turnedCoev D.evLeft
  obtain ⟨iR⟩ := d.nonempty_iso_turnedCoev D.evRight
  have hT : IsNaturalAt θ θ' m (tensorHom (𝟙 D.plus) (d.transpose D.evLeft)) :=
    IsNaturalAt.tensor hm hid (htr.inverse ⟨p.symm, q⟩)
  have e : D.evRight ≫ tensorHom (𝟙 D.plus) (d.transpose D.evLeft) ≅ d.turnedCoev :=
    whiskerRightIso iR _ ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso _ (compTensorLeft D.plus _ _ ≪≫ tensorIso (Iso.refl _) p ≪≫
        tensorId D.plus D.minus) ≪≫ ρ_ _
  have ht : IsNaturalAt θ θ' m d.turnedCoev := (hR.comp hT).of_iso e
  exact ⟨(ht.comp hT).of_iso iL.symm, ht.of_iso (Bord2.coevBraidTwice D.coev).symm⟩

namespace FreeFramed

open Canon.Bord2.Oriented (Point)
open Canon.SymmetricMonoidalPresentation.Free

variable {H K : SymmetricMonoidalHomomorphism presentation.Free C}
  {θ θ' : SymmetricMonoidalTransformation H K}

/-- A modification out of the presented bicategory is determined at the positive point. -/
theorem modification_ext_plus {m m' : SymmetricMonoidalModification θ θ'}
    (h : m.app universalData.plus = m'.app universalData.plus) : m = m' :=
  modification_ext fun
    | .plus => h
    | .minus => SymmetricMonoidalModification.app_dual_eq m m' universalData.serreData h

/-- An invertible 2-cell between components at the positive point extends to exactly one
modification. -/
theorem existsUnique_modification
    (α : θ.app universalData.plus ≅ θ'.app universalData.plus) :
    ∃! m : SymmetricMonoidalModification θ θ', m.app universalData.plus = α.hom := by
  obtain ⟨β, hβ⟩ :=
    SymmetricMonoidalModification.exists_iso_dual θ θ' universalData.serreData α
  let m₀ : ∀ x : Point, θ.app (⟨.of x⟩ : presentation.Free) ⟶ θ'.app ⟨.of x⟩
    | .plus => α.hom
    | .minus => β.hom
  have hm := isStructureCompatible_extendCell θ θ' m₀
  obtain ⟨hev, hR⟩ := hβ _ hm rfl rfl
  obtain ⟨hL, hc⟩ := universalData.isNaturalAt_evLeft_and_coev hm hev hR
  obtain ⟨m, hm₁, -⟩ := SymmetricMonoidalPresentation.Free.existsUnique_modification
      (P := presentation) (θ := θ) (θ' := θ') m₀ fun f => by
    cases f
    · exact hev
    · exact hc
    · exact hR
    · exact hL
  exact ⟨m, hm₁ Point.plus, fun m' hm' =>
    modification_ext_plus (hm'.trans (hm₁ Point.plus).symm)⟩

end FreeFramed

end CobordismLow
