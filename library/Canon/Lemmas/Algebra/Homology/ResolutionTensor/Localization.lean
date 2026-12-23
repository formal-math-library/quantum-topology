/-
Tensor products of resolutions and localisation.
-/
import Canon.Lemmas.Algebra.Homology.LocalizedHomology
import Canon.Lemmas.Algebra.Homology.ResolutionTensor
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Flat.Localization

/-!
# Tensor products of resolutions and localisation

A map of flat resolutions over a localisation of the resolved modules, tensored with a localisation
of the coefficient modules, is a localisation in cohomology.  So the derived tensor product of two
modules commutes with localisation, whatever resolutions are used on the two sides.

## Main results

* `CochainComplex.isLocalizedModule_homologyMap_tensorRight`
-/

universe u

open CategoryTheory Limits MonoidalCategory
open scoped TensorProduct

noncomputable section

variable {A : Type u} [CommRing A] (S : Submonoid A)

/-- Tensoring a localisation of modules with a third module gives a localisation. -/
theorem IsLocalizedModule.lTensor (X : Type u) [AddCommGroup X] [Module A X] {L L' : Type u}
    [AddCommGroup L] [AddCommGroup L'] [Module A L] [Module A L'] (ψ : L →ₗ[A] L')
    [IsLocalizedModule S ψ] : IsLocalizedModule S (ψ.lTensor X) := by
  rw [show ψ.lTensor X = ((TensorProduct.comm A L' X).toLinearMap ∘ₗ ψ.rTensor X) ∘ₗ
      (TensorProduct.comm A X L).toLinearMap from TensorProduct.ext' fun x l => rfl]
  have : IsLocalizedModule S (ψ.rTensor X) := IsLocalizedModule.rTensor A S ψ
  infer_instance

/-- A localised module is its own localisation. -/
theorem IsLocalizedModule.id_of_localized {M N : Type u} [AddCommGroup M] [AddCommGroup N]
    [Module A M] [Module A N] (g : M →ₗ[A] N) [IsLocalizedModule S g] :
    IsLocalizedModule S (LinearMap.id : N →ₗ[A] N) where
  map_units s := IsLocalizedModule.map_units g s
  surj y := ⟨(y, 1), one_smul _ y⟩
  exists_of_eq h := ⟨1, congrArg _ h⟩

/-- Tensoring with the localised ring inverts localisations of modules. -/
theorem IsLocalizedModule.bijective_rTensor_localization {M M' : Type u} [AddCommGroup M]
    [AddCommGroup M'] [Module A M] [Module A M'] (m : M →ₗ[A] M') [IsLocalizedModule S m] :
    Function.Bijective (m.rTensor (Localization S)) := by
  have : IsLocalizedModule S (m.rTensor (Localization S)) := IsLocalizedModule.rTensor A S m
  let g : M ⊗[A] A →ₗ[A] M ⊗[A] Localization S := (Algebra.linearMap A (Localization S)).lTensor M
  have : IsLocalizedModule S g := IsLocalizedModule.lTensor S M _
  have := IsLocalizedModule.id_of_localized S g
  let e := IsLocalizedModule.linearEquiv S (LinearMap.id : M ⊗[A] Localization S →ₗ[A] _)
    (m.rTensor (Localization S))
  have he : ⇑(m.rTensor (Localization S)) = e :=
    funext fun x => (IsLocalizedModule.linearEquiv_apply S LinearMap.id _ x).symm
  exact he ▸ e.bijective

namespace CochainComplex

variable {F F' : CochainComplex (ModuleCat.{u} A) ℤ} {M M' L L' : ModuleCat.{u} A}
  (π : F ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M)
  (π' : F' ⟶ (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj M')

/-- **Localisation.** A map of flat resolutions over a localisation `m` of modules, tensored with
a localisation `ψ` of coefficient modules, is a localisation in cohomology. -/
theorem isLocalizedModule_homologyMap_tensorRight [F.IsStrictlyLE 0] [F'.IsStrictlyLE 0]
    (hF : ∀ i, Module.Flat A (F.X i)) (hF' : ∀ i, Module.Flat A (F'.X i)) [QuasiIso π]
    [QuasiIso π'] (m : M ⟶ M') [IsLocalizedModule S m.hom] (φ : F ⟶ F')
    (comm : φ ≫ π' = π ≫ (HomologicalComplex.single _ _ 0).map m) (ψ : L ⟶ L')
    [IsLocalizedModule S ψ.hom] (n : ℤ) :
    IsLocalizedModule S (HomologicalComplex.homologyMap
      (((tensorRight L).mapHomologicalComplex _).map φ ≫
        (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} A)).flip.map ψ) _).app F')
      n).hom := by
  let B := ModuleCat.of A (Localization S)
  have : Module.Flat A B := IsLocalization.flat (Localization S) S
  -- `φ` becomes a quasi-isomorphism over the localised ring
  have hφB : QuasiIso (((tensorRight B).mapHomologicalComplex _).map φ) := by
    let Φ := (tensorRight B).mapHomologicalComplex (ComplexShape.up ℤ)
    have := quasiIso_tensorRight_of_flat_coefficient π B
    have := quasiIso_tensorRight_of_flat_coefficient π' B
    have : IsIso ((tensorRight B).map m) := (ConcreteCategory.isIso_iff_bijective _).2
      (IsLocalizedModule.bijective_rTensor_localization S m.hom)
    have : IsIso (Φ.map ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).map m)) :=
      ((NatIso.isIso_map_iff
        (HomologicalComplex.singleMapHomologicalComplex (tensorRight B) (ComplexShape.up ℤ) 0) m).2
          (inferInstanceAs (IsIso ((HomologicalComplex.single _ _ 0).map ((tensorRight B).map m)))))
    have : QuasiIso (Φ.map φ ≫ Φ.map π') := by
      rw [← Functor.map_comp, comm, Functor.map_comp]
      infer_instance
    exact quasiIso_of_comp_right (Φ.map φ) (Φ.map π')
  have hflat {K : CochainComplex (ModuleCat.{u} A) ℤ} (hK : ∀ i, Module.Flat A (K.X i)) (i : ℤ) :
      Module.Flat A ((((tensorRight B).mapHomologicalComplex _).obj K).X i) :=
    have := hK i
    inferInstanceAs (Module.Flat A (K.X i ⊗[A] B))
  -- the localised module absorbs the localised ring
  have := IsLocalizedModule.id_of_localized S ψ.hom
  let ι : L' →ₗ[A] Localization S ⊗[A] L' := (Algebra.linearMap A (Localization S)).rTensor L' ∘ₗ
    (TensorProduct.lid A L').symm.toLinearMap
  have : IsLocalizedModule S ι :=
    have : IsLocalizedModule S ((Algebra.linearMap A (Localization S)).rTensor L') :=
      IsLocalizedModule.rTensor A S (Algebra.linearMap A (Localization S))
    IsLocalizedModule.of_linearEquiv_right S _ _
  let e : tensorRight B ⋙ tensorRight L' ≅ tensorRight L' :=
    NatIso.ofComponents (fun X => α_ X B L' ≪≫ whiskerLeftIso X
      (LinearEquiv.toModuleIso (X₁ := B ⊗ L') (X₂ := L')
        (IsLocalizedModule.linearEquiv S ι LinearMap.id))) fun g => by
      simp only [Functor.comp_map]
      exact ModuleCat.MonoidalCategory.tensor_ext₃' fun x b l => rfl
  have hφ' : QuasiIso (((tensorRight L').mapHomologicalComplex _).map φ) := by
    have := quasiIso_map_tensorRight 0 (hflat hF) (hflat hF')
      (((tensorRight B).mapHomologicalComplex _).map φ) L'
    let E := NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)
    have : QuasiIso (((tensorRight B ⋙ tensorRight L').mapHomologicalComplex _).map φ) := this
    rw [← NatIso.naturality_1 E φ]
    infer_instance
  rw [(NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} A)).flip.map ψ) _).naturality φ,
    HomologicalComplex.homologyMap_comp]
  have : IsLocalizedModule S (HomologicalComplex.homologyMap
      ((NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{u} A)).flip.map ψ)
        (ComplexShape.up ℤ)).app F) n).hom :=
    HomologicalComplex.isLocalizedModule_homologyMap S _
      (fun i => IsLocalizedModule.lTensor S (F.X i) ψ.hom) n
  have := hφ'.quasiIsoAt n
  exact IsLocalizedModule.of_linearEquiv S _
    (isoOfQuasiIsoAt (((tensorRight L').mapHomologicalComplex _).map φ) n).toLinearEquiv

end CochainComplex
