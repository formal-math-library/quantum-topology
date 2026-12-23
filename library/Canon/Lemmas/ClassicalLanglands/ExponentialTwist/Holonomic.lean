import Canon.ClassicalLanglands.DModule.Holonomic
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RingIso
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Order

/-!
# Twists of D-modules by the exponential of a function

The twist of a D-module by the exponential of a function is its restriction of scalars along the
conjugation of operators. It keeps the underlying `O`-module, the characteristic variety and
holonomic modules.

## Main definitions

* `ClassicalLanglands.expTwist`: the twist.

## Main results

* `ClassicalLanglands.characteristicVariety_expTwist`.
* `ClassicalLanglands.isHolonomicDModule_expTwist`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

/-- Restrictions of scalars compose. -/
def restrictScalarsCompIso {T : TopCat.{u}}
    {R S R' : Sheaf (Opens.grothendieckTopology T) RingCat.{u}} (α : R ⟶ S) (β : S ⟶ R') :
    SheafOfModules.restrictScalars.{u} β ⋙ SheafOfModules.restrictScalars.{u} α ≅
      SheafOfModules.restrictScalars.{u} (α ≫ β) :=
  Iso.refl _

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [NoetherianSpace X.left] (F : Γ(X.left, ⊤))

/-- The twist of D-modules by the exponential of a function. -/
abbrev expTwist :
    SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X) :=
  SheafOfModules.restrictScalars.{u} (expAutomorphism F).hom

variable (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- Functions act in the same way on the twist. -/
theorem structureToDifferentialOperatorSheaf_expAutomorphism :
    structureToDifferentialOperatorSheaf X ≫ (expAutomorphism F).hom =
      structureToDifferentialOperatorSheaf X :=
  Sheaf.hom_ext (NatTrans.ext (funext fun _ => RingCat.hom_ext (RingHom.ext fun a =>
    expConjugation_mulOn F a)))

/-- The twist keeps the underlying `O`-module. -/
def forgetExpTwistIso : expTwist F ⋙ forgetAction X ≅ forgetAction X :=
  restrictScalarsCompIso (structureToDifferentialOperatorSheaf X) (expAutomorphism F).hom ≪≫
    eqToIso (congrArg SheafOfModules.restrictScalars.{u}
      (structureToDifferentialOperatorSheaf_expAutomorphism F))

theorem characteristicLocus_expTwist (U : X.left.Opens) :
    characteristicLocus X U (dSections ((expTwist F).obj M) U) =
      characteristicLocus X U (dSections M U) :=
  (show _ = (letI := twistedModule F U (dSections M U); characteristicLocus X U (dSections M U))
    from rfl).trans (characteristicLocus_twistedModule F)

/-- **The twist keeps the characteristic variety.** -/
theorem characteristicVariety_expTwist :
    characteristicVariety ((expTwist F).obj M) = characteristicVariety M := by
  simp only [characteristicVariety, characteristicLocus_expTwist]

variable {M}

/-- The twist keeps finitely generated sections. -/
theorem finite_dSections_expTwist {U : X.left.Opens}
    (h : Module.Finite (differentialOperatorsOn X U) (dSections M U)) :
    Module.Finite (differentialOperatorsOn X U) (dSections ((expTwist F).obj M) U) := by
  let σ : differentialOperatorsOn X U →+* differentialOperatorsOn X U :=
    (expConjugation F U).symm.toRingEquiv.toRingHom
  have : RingHomSurjective σ := ⟨(expConjugation F U).symm.surjective⟩
  let f : dSections M U →ₛₗ[σ] dSections ((expTwist F).obj M) U :=
    { toFun := fun m => m
      map_add' := fun _ _ => rfl
      map_smul' := fun P m => congrArg (fun Q : differentialOperatorsOn X U => Q • m)
        ((expConjugation F U).apply_symm_apply P).symm }
  exact Module.Finite.of_surjective f fun m => ⟨m, rfl⟩

/-- **The twist keeps holonomic modules.** -/
theorem isHolonomicDModule_expTwist (hM : IsHolonomicDModule M) :
    IsHolonomicDModule ((expTwist F).obj M) := by
  refine ⟨⟨(SheafOfModules.isQuasicoherent X.left.ringCatSheaf).prop_of_iso
    ((forgetExpTwistIso F).app M).symm hM.1.1, fun x => ?_⟩, fun n => ?_⟩
  · obtain ⟨U, hx, hU, h⟩ := hM.1.2 x
    exact ⟨U, hx, hU, finite_dSections_expTwist F h⟩
  · refine (hM.2 n).imp id fun h => ?_
    rw [characteristicVarietyOver, characteristicVariety_expTwist]
    exact h

end ClassicalLanglands

end
