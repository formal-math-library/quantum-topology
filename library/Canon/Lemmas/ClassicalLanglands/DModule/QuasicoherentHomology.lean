/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.AffineModule
import Canon.Lemmas.ClassicalLanglands.SixOperations.FreeOnTensor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Homology of complexes of quasi-coherent D-modules

The homology of a complex with quasi-coherent terms is quasi-coherent, and over an affine open its
sections are the homology of the sections, so restriction to an affine intersection is injective on
the homology if it is bijective on the terms.

## Main results

* `ClassicalLanglands.isQuasicoherentDModule_homology`
* `ClassicalLanglands.nonempty_homology_sections_iso`
* `ClassicalLanglands.injective_map_homology`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry Limits TopologicalSpace Opposite

namespace ClassicalLanglands

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- Over an affine open sections take a cokernel of quasi-coherent D-modules to a cokernel. -/
theorem preservesColimit_evaluation_cokernel {M N : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (ψ : M ⟶ N) (hM : isQuasicoherentDModule X M) (hN : isQuasicoherentDModule X N)
    {U : X.left.Opens} (hU : IsAffineOpen U) :
    PreservesColimit (parallelPair ψ 0)
      (SheafOfModules.evaluation (differentialOperatorSheaf X) (op U)) := by
  let E := SheafOfModules.evaluation (differentialOperatorSheaf X) (op U)
  have hS : ((ShortComplex.mk ψ (cokernel.π ψ) (cokernel.condition ψ)).map E).Exact :=
    (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
      (app_cokernel_π_eq_zero_iff hU ψ hM hN x).1 hx
  have : Epi ((ShortComplex.mk ψ (cokernel.π ψ) (cokernel.condition ψ)).map E).g :=
    (ModuleCat.epi_iff_surjective _).2
    (app_surjective_of_epi hU (cokernel.π ψ) hN (isQuasicoherentDModule_cokernel ψ hM hN))
  exact preservesColimit_of_preserves_colimit_cocone (cokernelIsCokernel ψ)
    ((CokernelCofork.isColimitMapCoconeEquiv _ E).symm hS.gIsCokernel)

/-- Injectivity of a restriction passes to isomorphic modules. -/
theorem injective_val_map_of_iso {M N : SheafOfModules.{u} (differentialOperatorSheaf X)} (e : M ≅ N)
    {U U' : X.left.Opens} (h : U' ≤ U) (hM : Function.Injective (M.val.map (homOfLE h).op)) :
    Function.Injective (N.val.map (homOfLE h).op) := by
  intro x y hxy
  have he : ∀ z, M.val.map (homOfLE h).op (e.inv.val.app (op U) z) =
      e.inv.val.app (op U') (N.val.map (homOfLE h).op z) :=
    fun z => (PresheafOfModules.naturality_apply e.inv.val (homOfLE h).op z).symm
  have hxy' := hM ((he x).trans ((congrArg _ hxy).trans (he y).symm))
  exact (congr(($(e.inv_hom_id)).val.app (op U) x)).symm.trans
    ((congrArg (e.hom.val.app (op U)) hxy').trans (congr(($(e.inv_hom_id)).val.app (op U) y)))

/-- Over affine opens `U' ≤ U` a cokernel has no sections on `U` vanishing on `U'` if the source
has the sections of `U'` on `U` and the target embeds into a module without such sections. -/
theorem injective_map_cokernel {A B C : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {U U' : X.left.Opens} (hU : IsAffineOpen U) (hU' : IsAffineOpen U') (h : U' ≤ U) (q : A ⟶ B)
    (hA : isQuasicoherentDModule X A) (hB : isQuasicoherentDModule X B) (ι : B ⟶ C) [Mono ι]
    (hsurj : Function.Surjective (A.val.map (homOfLE h).op))
    (hinj : Function.Injective (C.val.map (homOfLE h).op)) :
    Function.Injective ((cokernel q).val.map (homOfLE h).op) := by
  have hι : Function.Injective (ι.val.app (op U)) :=
    (ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono
      ((SheafOfModules.evaluation (differentialOperatorSheaf X) (op U)).map ι)))
  refine (injective_iff_map_eq_zero ((cokernel q).val.map (homOfLE h).op).hom).2 fun s hs => ?_
  obtain ⟨z, rfl⟩ := app_surjective_of_epi hU (cokernel.π q) hB
    (isQuasicoherentDModule_cokernel q hA hB) s
  obtain ⟨c, hc⟩ := (app_cokernel_π_eq_zero_iff hU' q hA hB (B.val.map (homOfLE h).op z)).1
    ((PresheafOfModules.naturality_apply (cokernel.π q).val (homOfLE h).op z).trans hs)
  obtain ⟨c', rfl⟩ := hsurj c
  have hz : q.val.app (op U) c' = z := by
    refine hι (hinj ?_)
    refine (PresheafOfModules.naturality_apply ι.val (homOfLE h).op _).symm.trans
      ((congrArg _ ?_).trans (PresheafOfModules.naturality_apply ι.val (homOfLE h).op z))
    exact (PresheafOfModules.naturality_apply q.val (homOfLE h).op c').symm.trans hc
  rw [← hz]
  exact congr(($(cokernel.condition q)).val.app (op U) c')

variable (K : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ)
  (hK : ∀ p, isQuasicoherentDModule X (K.X p))

include hK

/-- **The homology of a complex of quasi-coherent D-modules is quasi-coherent.** -/
theorem isQuasicoherentDModule_homology (p : ℤ) :
    isQuasicoherentDModule X (K.homology p) :=
  (isQuasicoherentDModule X).prop_of_iso
    (ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc p)).homologyIso.symm
    (isQuasicoherentDModule_cokernel _ (hK _) (isQuasicoherentDModule_kernel _ (hK _) (hK _)))

/-- **Over an affine open the sections of the homology are the homology of the sections.** -/
theorem nonempty_homology_sections_iso {U : X.left.Opens} (hU : IsAffineOpen U) (p : ℤ) :
    Nonempty ((((SheafOfModules.evaluation (differentialOperatorSheaf X) (op U)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K).homology p ≅
      (SheafOfModules.evaluation (differentialOperatorSheaf X) (op U)).obj (K.homology p)) := by
  let E := SheafOfModules.evaluation (differentialOperatorSheaf X) (op U)
  let h := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc p)
  have : h.IsPreservedBy E :=
    { g := inferInstance
      f' := preservesColimit_evaluation_cokernel h.f' (hK _)
        (isQuasicoherentDModule_kernel _ (hK _) (hK _)) hU }
  have : E.PreservesLeftHomologyOf (K.sc p) := Functor.PreservesLeftHomologyOf.mk' E h
  exact ⟨(K.sc p).mapHomologyIso E⟩

/-- **The homology of a complex determined on an open has no sections vanishing there.** -/
theorem injective_map_homology {U U' : X.left.Opens} (hU : IsAffineOpen U)
    (hU' : IsAffineOpen U') (h : U' ≤ U)
    (hbij : ∀ q, Function.Bijective ((K.X q).val.map (homOfLE h).op)) (p : ℤ) :
    Function.Injective ((K.homology p).val.map (homOfLE h).op) := by
  let d := ShortComplex.LeftHomologyData.ofHasKernelOfHasCokernel (K.sc p)
  exact injective_val_map_of_iso d.homologyIso.symm h (injective_map_cokernel hU hU' h _
    (hK ((ComplexShape.up ℤ).prev p))
    (isQuasicoherentDModule_kernel (K.sc p).g (hK p) (hK ((ComplexShape.up ℤ).next p)))
    (kernel.ι (K.sc p).g) (hbij ((ComplexShape.up ℤ).prev p)).2 (hbij p).1)

end ClassicalLanglands
