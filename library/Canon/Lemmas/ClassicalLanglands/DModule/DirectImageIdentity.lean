import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.FreeModule
import Canon.Lemmas.ClassicalLanglands.FlasqueModules

/-!
# The direct image along the identity

Along the identity the pushforward of modules is exact, so the direct image of `D_X` is
`D_{X←X} ⊗ D_X` in degree zero.

## Main results

* `ClassicalLanglands.pushforwardModules_id_preservesHomology`
* `ClassicalLanglands.nonempty_directImage_id_free`
-/

noncomputable section

universe w w' u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

section Pushforward

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}

/-- Pushforward along the identity does not change the sheaf of abelian groups. -/
def pushforwardIdToSheafIso :
    pushforwardModules (𝟙 X) ⋙ SheafOfModules.toSheaf (differentialOperatorSheaf X) ≅
      SheafOfModules.toSheaf
        (inverseImageRing (𝟙 X : X ⟶ X).left.base (differentialOperatorSheaf X).obj) :=
  NatIso.ofComponents (fun _ => (fullyFaithfulSheafToPresheaf _ _).preimageIso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl))
    fun _ => CategoryTheory.Sheaf.hom_ext (NatTrans.ext (funext fun _ => rfl))

/-- Pushforward along the identity is exact. -/
theorem pushforwardModules_id_preservesHomology :
    (pushforwardModules (𝟙 X)).PreservesHomology := by
  have hl : PreservesFiniteLimits (pushforwardModules (𝟙 X)) := by
    have : PreservesFiniteLimits (pushforwardModules (𝟙 X) ⋙
        SheafOfModules.toSheaf (differentialOperatorSheaf X)) :=
      preservesFiniteLimits_of_natIso pushforwardIdToSheafIso.symm
    exact preservesFiniteLimits_of_reflects_of_preserves (pushforwardModules (𝟙 X))
      (SheafOfModules.toSheaf (differentialOperatorSheaf X))
  have : (pushforwardModules (𝟙 X)).PreservesEpimorphisms := ⟨fun f _ => by
    refine (SheafOfModules.toSheaf (differentialOperatorSheaf X)).epi_of_epi_map ?_
    exact ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso pushforwardIdToSheafIso).app (Arrow.mk f))).2
        (AlgebraicGeometry.Scheme.Modules.epi_toSheaf_map _ f)⟩
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end Pushforward

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

section Values

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- The direct image of `D_X` along the identity is `D_{X←X} ⊗ D_X`, in degree zero. -/
theorem nonempty_directImage_id_free :
    Nonempty ((directImage (𝟙 X)).obj ((DerivedCategory.singleFunctor _ 0).obj
        (RelativeBimodule.freeModule (differentialOperatorSheaf X))) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((pushforwardModules (𝟙 X)).obj
        ((transferBimoduleLeft (𝟙 X)).sheafTensorOnSheaves.obj
          (RelativeBimodule.freeModule (differentialOperatorSheaf X))))) := by
  let R := inverseImageRing (𝟙 X : X ⟶ X).left.base (differentialOperatorSheaf X).obj
  let := HasDerivedCategory.standard (SheafOfModules.{u} R)
  have := SheafOfModules.isGrothendieckAbelian R
  have := pushforwardModules_id_preservesHomology (X := X)
  have := isLeftAdjoint_Qh_sheafOfModules R
  obtain ⟨e⟩ := RelativeBimodule.nonempty_derivedTensor_free (constantsHom X)
    (transferBimoduleLeft (𝟙 X))
  let M := (transferBimoduleLeft (𝟙 X)).sheafTensorOnSheaves.obj
    (RelativeBimodule.freeModule (differentialOperatorSheaf X))
  let K := (HomologicalComplex.single (SheafOfModules.{u} R) (ComplexShape.up ℤ) 0).obj M
  obtain ⟨I, η, h⟩ :=
    CochainComplex.exists_functorial_kInjective_resolution.{u} (SheafOfModules.{u} R)
  have := (h K).2.1
  have hη : IsIso (DerivedCategory.Q.map (η.app K)) :=
    Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ)) _
      ((HomologicalComplex.mem_quasiIso_iff _).2 (h K).2.1)
  have := (h K).2.2.1
  let a : (DerivedCategory.singleFunctor _ 0).obj M ≅ DerivedCategory.Q.obj (I.obj K) :=
    (DerivedCategory.singleFunctorIsoCompQ _ 0).app M ≪≫
      @asIso _ _ _ _ (DerivedCategory.Q.map (η.app K)) hη
  have := DerivedCategory.isIso_unit_of_isKInjective (I.obj K)
  let b : DerivedCategory.Qh.rightAdjoint.obj (DerivedCategory.Q.obj (I.obj K)) ≅
      (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj (I.obj K) :=
    DerivedCategory.Qh.rightAdjoint.mapIso
      ((DerivedCategory.quotientCompQhIso _).app (I.obj K)).symm ≪≫
    (asIso ((Adjunction.ofIsLeftAdjoint DerivedCategory.Qh).unit.app _)).symm
  refine ⟨(derivedPushforwardModules (𝟙 X)).mapIso (e ≪≫ a) ≪≫ ?_⟩
  refine DerivedCategory.Qh.mapIso (((pushforwardModules (𝟙 X)).mapHomotopyCategory
    (ComplexShape.up ℤ)).mapIso b) ≪≫ ?_
  refine DerivedCategory.Qh.mapIso
    (((pushforwardModules (𝟙 X)).mapHomotopyCategoryFactors (ComplexShape.up ℤ)).app (I.obj K)) ≪≫ ?_
  refine (DerivedCategory.quotientCompQhIso _).app
    (((pushforwardModules (𝟙 X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (I.obj K)) ≪≫ ?_
  refine (asIso (DerivedCategory.Q.map (((pushforwardModules (𝟙 X)).mapHomologicalComplex
    (ComplexShape.up ℤ)).map (η.app K)))).symm ≪≫ ?_
  exact DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
      (pushforwardModules (𝟙 X)) (ComplexShape.up ℤ) 0).app M) ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _).symm

end Values

end ClassicalLanglands

end
