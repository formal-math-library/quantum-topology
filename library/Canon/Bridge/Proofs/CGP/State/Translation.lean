/-
The translation of decorated cobordisms into the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.ToOtherReading
import Canon.Bridge.Proofs.CGP.State.Cylinder
import Canon.Bridge.Proofs.CGP.State.Functor.Degree
import Canon.Bridge.Proofs.CGP.State.Gluing.Composite
import Canon.Bridge.Proofs.CGP.State.MultidegreeTranslation
import Canon.Bridge.Proofs.CGP.State.ReadingUnique
import Canon.Bridge.Proofs.CGP.State.Thickening.Back.Reads
import Canon.Bridge.Proofs.CGP.State.UnionTranslation
import Canon.Bridge.Proofs.CGP.State.Value.Exists
import Canon.Bridge.Proofs.CGP.State.ValueToOther
import Canon.Lemmas.CGP.EmptyGluingRight
import Canon.Lemmas.CGP.GluingExists.Join

/-!
# Decorated cobordisms in the other part of the library as a translation

The map sending a decorated cobordism to its copy in the other part of the library keeps diffeomorphisms,
gluings, unions and identities, meets every cobordism of the other part of the library, and takes mapping
cylinders to relabelled identity cylinders and degree shifts to opposite degree shifts.

## Main results

* `CGP.isMonoidalTranslation_toOther`
* `CGP.isDiffeomorphic_toOther_relabel`, `CGP.isDiffeomorphic_toOther_degreeCylinder`
* `CGP.isDiffeomorphic_state_toOther_degreeShift`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.DecoratedCobordism (isDiffeomorphic_refl)

namespace CGP

variable (r : ℕ) [NeZero r] [r.AtLeastTwo]

/-- The translation: a decorated cobordism read in the other part of the library. -/
abbrev toOtherTranslation ⦃S T : DecoratedSurface r⦄ (M : DecoratedCobordism S T) :
    Canon.DecoratedCobordism S.toOther T.toOther :=
  M.toOther

variable {r}

/-- Mapping cylinders go to relabelled identity cylinders. -/
theorem isDiffeomorphic_toOther_relabel {A B : DecoratedSurface r} (M : DecoratedCobordism A B)
    (φ : A.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ B.surface.carrier) (h : M.IsMappingCylinder φ)
    (L : Canon.DecoratedSurface.Relabelling A.toOther B.toOther) (hL : L.toDiffeomorph = φ) :
    M.toOther.IsDiffeomorphic (A.toOther.identityCylinder.relabel L) :=
  M.isPlainReading_toOther.isDiffeomorphic_relabel h L hL

/-- Degree cylinders go to degree cylinders of the opposite function. -/
theorem isDiffeomorphic_toOther_degreeCylinder (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (C : DecoratedCobordism S S) (h : C.IsDegreeCylinder φ) :
    C.toOther.IsDiffeomorphic (S.toOther.degreeCylinder fun i => -φ i) :=
  C.isPlainReading_toOther.isDiffeomorphic_degreeCylinder h

/-- **The translation into the other part of the library.** -/
theorem isMonoidalTranslation_toOther (hr : ¬ 4 ∣ r) :
    IsMonoidalTranslation (toOtherTranslation r) where
  diffeomorphic h := h.toOther
  surjective W := by
    obtain ⟨W', M, J, h, hR⟩ := exists_isReading W
    exact ⟨M, h.trans (hR.isDiffeomorphic M.isReading_toOther)⟩
  composite h := h.isComposite_toOther
  exists_gluing M N :=
    let ⟨X, hX⟩ := M.exists_isGluing N
    ⟨M, X, DecoratedCobordism.IsDiffeomorphic.refl M, hX⟩
  value X := X.isValue_iff_toOther hr (X.exists_isValue hr)
  identity h := DecoratedCobordism.IsPlainReading.isIdentity
    (DecoratedCobordism.isPlainReading_toOther _) h
  union {S T S' T' M N X} h := DecoratedCobordism.IsReading.isDiffeomorphic_union
    M.isReading_toOther N.isReading_toOther X.isReading_toOther h

/-- Degree shifts of states go to opposite degree shifts. -/
theorem isDiffeomorphic_state_toOther_degreeShift
    (hF : IsMonoidalTranslation (toOtherTranslation r)) {E U : DecoratedSurface r}
    [IsEmpty E.surface.carrier] (φ : Fin U.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
    (M : DecoratedCobordism E U) :
    (Translation.state (toOtherTranslation r) (M.degreeShift φ)).IsDiffeomorphic
      ((Translation.state (toOtherTranslation r) M).degreeShift fun i => -φ i) :=
  hF.toIsTranslation.isDiffeomorphic_state_degreeShift isDiffeomorphic_toOther_degreeCylinder φ M

end CGP

end
