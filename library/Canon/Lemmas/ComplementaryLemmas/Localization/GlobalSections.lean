import Canon.AlgebraicGeometry.DModule.GlobalSections
import Canon.Lemmas.ComplementaryLemmas.Localization.ExtensionOfScalars
import Canon.Lemmas.ComplementaryLemmas.Localization.Quasicoherent
import Mathlib.Algebra.Category.ModuleCat.AB

/-!
# Localization of modules over a ring that acts on a sheaf of rings

Let `𝒟` be a sheaf of rings on a space `X` and `φ : U → Γ(X, 𝒟)` a map of rings.  The global
sections of a `𝒟`-module form a `U`-module.  This functor has a left adjoint, `V ↦ 𝒟 ⊗_U V`.  If `X`
is a scheme and `𝒟` is quasi-coherent over `O_X`, the values of the left adjoint are quasi-coherent,
so it is left adjoint to global sections of quasi-coherent `𝒟`-modules too.

## Main results

* `ComplementaryLemmas.Localization.localizationAlongAdjunction`: all `𝒟`-modules.
* `ComplementaryLemmas.Localization.localizationQuasicoherentAdjunction`: quasi-coherent `𝒟`-modules.
-/

universe u

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace ComplementaryLemmas.Localization

section TopologicalSpace

variable {X : TopCat.{u}} (𝒟 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) {U : Type u}
  [Ring U] (φ : U →+* 𝒟.obj.obj (op ⊤))

/-- The global sections of a `𝒟`-module, as a module over a ring that acts on `𝒟`. -/
abbrev globalSectionsAlong : SheafOfModules.{u} 𝒟 ⥤ ModuleCat.{u} U :=
  SheafOfModules.evaluation.{u} 𝒟 (op ⊤) ⋙ ModuleCat.restrictScalars φ

/-- The localization `𝒟 ⊗_U V` of a `U`-module `V`. -/
abbrev localizationAlong : ModuleCat.{u} U ⥤ SheafOfModules.{u} 𝒟 :=
  ModuleCat.tensorInduction φ ⋙ SheafOfModules.localization 𝒟

/-- Localization is left adjoint to global sections. -/
def localizationAlongAdjunction : localizationAlong 𝒟 φ ⊣ globalSectionsAlong 𝒟 φ :=
  (tensorInductionAdjunction φ).comp (SheafOfModules.localizationAdjunction 𝒟)

/-- The localization of the ring of global sections is the sheaf of rings: both represent global
sections. -/
def localizationRingIso : (SheafOfModules.localization 𝒟).obj (.of _ (𝒟.obj.obj (op ⊤))) ≅
    .unit 𝒟 :=
  let e (M : SheafOfModules.{u} 𝒟) : M.val.obj (op ⊤) ≃ M.sections :=
    Types.isLimitEquivSections (limitOfDiagramInitial (initialOpOfTerminal isTerminalTop)
      (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat))
  let h : (SheafOfModules.sectionsFunctor 𝒟).CorepresentableBy
      ((SheafOfModules.localization 𝒟).obj (.of _ (𝒟.obj.obj (op ⊤)))) :=
    { homEquiv {M} := ((SheafOfModules.localizationAdjunction 𝒟).homEquiv _ M).trans <|
        (ModuleCat.homEquiv.trans (LinearMap.ringLmapEquivSelf _ ℕ _).toEquiv).trans (e M)
      homEquiv_comp {M N} g f := by
        apply (e N).symm.injective
        refine ((e N).symm_apply_apply _).trans ?_
        change ((SheafOfModules.localizationAdjunction 𝒟).homEquiv _ N (f ≫ g)).hom 1 =
          g.val.app (op ⊤) ((e M).symm (e M _))
        rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_right]
        rfl }
  h.uniqueUpToIso ⟨SheafOfModules.unitHomEquiv _, fun _ _ ↦ rfl⟩

end TopologicalSpace

section Scheme

variable {X : Scheme.{u}} {𝒟 : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {ι : X.ringCatSheaf ⟶ 𝒟}

/-- If `𝒟` is quasi-coherent over `O_X`, localizations of modules over `Γ(X, 𝒟)` are quasi-coherent:
a module is the cokernel of a map of free modules, and localization preserves colimits. -/
theorem isQuasicoherentDModule_localization
    (h : Scheme.isQuasicoherentDModule ι (SheafOfModules.unit 𝒟))
    (V : ModuleCat.{u} (𝒟.obj.obj (op ⊤))) :
    Scheme.isQuasicoherentDModule ι ((SheafOfModules.localization 𝒟).obj V) := by
  let A := 𝒟.obj.obj (op ⊤)
  let Δ := SheafOfModules.localization 𝒟
  have : PreservesColimitsOfSize.{u, u} Δ :=
    (SheafOfModules.localizationAdjunction 𝒟).leftAdjoint_preservesColimits
  let G : ModuleCat.{u} A := .of A (Shrink.{u} A)
  have hG : Scheme.isQuasicoherentDModule ι (Δ.obj G) :=
    (Scheme.isQuasicoherentDModule ι).prop_of_iso
      (Δ.mapIso (Shrink.linearEquiv A A).toModuleIso ≪≫ localizationRingIso 𝒟).symm h
  have hsum (J : Type u) : Scheme.isQuasicoherentDModule ι (Δ.obj (∐ fun _ : J ↦ G)) :=
    (Scheme.isQuasicoherentDModule ι).prop_of_iso (PreservesCoproduct.iso Δ _).symm
      ((Scheme.isQuasicoherentDModule ι).prop_colimit _ fun _ ↦ hG)
  have hepi := (isSeparator_iff_epi G).mp (ModuleCat.isSeparator A)
  let p : ∐ (fun _ : G ⟶ V ↦ G) ⟶ V := Sigma.desc fun f ↦ f
  let q : ∐ (fun _ : G ⟶ kernel p ↦ G) ⟶ kernel p := Sigma.desc fun f ↦ f
  have : Epi p := hepi V
  have : Epi q := hepi (kernel p)
  let e : cokernel (q ≫ kernel.ι p) ≅ V := cokernelEpiComp q (kernel.ι p) ≪≫
    (cokernelIsCokernel (kernel.ι p)).coconePointUniqueUpToIso
      (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι p) (kernel.condition p))
        (kernelIsKernel p))
  exact (Scheme.isQuasicoherentDModule ι).prop_of_iso
    ((PreservesCokernel.iso Δ _).symm ≪≫ Δ.mapIso e)
    ((Scheme.isQuasicoherentDModule ι).prop_cokernel _ (hsum _) (hsum _))

variable {U : Type u} [Ring U] (φ : U →+* 𝒟.obj.obj (op ⊤))
  (h : Scheme.isQuasicoherentDModule ι (SheafOfModules.unit 𝒟))

/-- The localization `𝒟 ⊗_U V`, as a functor to quasi-coherent `𝒟`-modules. -/
abbrev localizationQuasicoherent : ModuleCat.{u} U ⥤ Scheme.QCohDMod ι :=
  (Scheme.isQuasicoherentDModule ι).lift (localizationAlong 𝒟 φ) fun _ ↦
    isQuasicoherentDModule_localization h _

/-- Localization is left adjoint to global sections of quasi-coherent `𝒟`-modules. -/
def localizationQuasicoherentAdjunction : localizationQuasicoherent φ h ⊣
    (Scheme.isQuasicoherentDModule ι).ι ⋙ globalSectionsAlong 𝒟 φ :=
  (localizationAlongAdjunction 𝒟 φ).restrictFullyFaithful (.id _)
    (Scheme.isQuasicoherentDModule ι).fullyFaithfulι (Iso.refl _) (Iso.refl _)

end Scheme

end ComplementaryLemmas.Localization
