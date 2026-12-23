import Canon.Lemmas.Algebra.Homology.TensorBaseChange
import Canon.Lemmas.ComplementaryLemmas.KernelConvolution.ModuleBaseChange
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedCoherence
import Canon.Lemmas.ComplementaryLemmas.TensorComplexes.DerivedPush

/-!
# Base change of K-flat complexes

A map `S ⊗ K ⟶ N` exhibits the complex `K` over `R` as the restriction of the complex `N` over `S`
if its adjoint `K ⟶ N` is a quasi-isomorphism.  This property is stable under base change along flat
maps.
-/

universe u

open CategoryTheory Limits ModuleCat
open scoped TensorProduct ChangeOfRings

noncomputable section

namespace ComplementaryLemmas.KernelConvolution

open TensorComplexes

variable {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
  {α : R →+* S} {β : R →+* R'} {α' : R' →+* S'} {β' : S →+* S'}

/-- Base change of complexes of modules. -/
def complexBaseChange (h : β'.comp α = α'.comp β) (N : CochainComplex (ModuleCat.{u} S) ℤ) :
    ((extendScalars β).mapHomologicalComplex _).obj
        (((restrictScalars α).mapHomologicalComplex _).obj N) ⟶
      ((restrictScalars α').mapHomologicalComplex _).obj
        (((extendScalars β').mapHomologicalComplex _).obj N) where
  f n := moduleBaseChange h (N.X n)
  comm' i j _ := (moduleBaseChange_naturality h (N.d i j)).symm

/-- Base change of complexes along a cocartesian square of rings. -/
lemma isIso_complexBaseChange (h : β'.comp α = α'.comp β)
    (hp : IsPushout (CommRingCat.ofHom β) (CommRingCat.ofHom α) (CommRingCat.ofHom α')
      (CommRingCat.ofHom β')) (N : CochainComplex (ModuleCat.{u} S) ℤ) :
    IsIso (complexBaseChange h N) := by
  have (n : ℤ) : IsIso ((complexBaseChange h N).f n) := isIso_moduleBaseChange h hp (N.X n)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The adjoint of a map of complexes. -/
abbrev adjunct (α : R →+* S) {K : (kFlat R).FullSubcategory} {N : (kFlat S).FullSubcategory}
    (k : (kFlatExtend α).obj K ⟶ N) :
    K.obj ⟶ ((restrictScalars α).mapHomologicalComplex _).obj N.obj :=
  (extendRestrictScalarsAdj α).untransposeComplexHom k.hom

/-- Extension of scalars in two steps. -/
def extendTwice {γ : R →+* S'} (h : β'.comp α = γ) (K : (kFlat R).FullSubcategory) :
    (kFlatExtend γ).obj K ⟶ (kFlatExtend β').obj ((kFlatExtend α).obj K) :=
  h ▸ (kFlatExtendComp α β').hom.app K

/-- Extension of scalars in two steps on `1 ⊗ x`. -/
lemma extendTwice_one_tmul {γ : R →+* S'} (h : β'.comp α = γ) (K : (kFlat R).FullSubcategory)
    (n : ℤ) (x : K.obj.X n) : (extendTwice h K).hom.f n ((1 : S') ⊗ₜ[R,γ] x) =
      ((1 : S') ⊗ₜ[S,β'] ((1 : S) ⊗ₜ[R,α] x : (extendScalars α).obj (K.obj.X n)) :
        (extendScalars β').obj ((extendScalars α).obj (K.obj.X n))) := by
  subst h
  exact extendScalarsComp_hom_app_one_tmul α β' (K.obj.X n) x

/-- The base change of a map of complexes. -/
def baseChangeHom (h : β'.comp α = α'.comp β) {K : (kFlat R).FullSubcategory}
    {N : (kFlat S).FullSubcategory} (k : (kFlatExtend α).obj K ⟶ N) :
    (kFlatExtend α').obj ((kFlatExtend β).obj K) ⟶ (kFlatExtend β').obj N :=
  (kFlatExtendComp β α').inv.app K ≫ extendTwice h K ≫ (kFlatExtend β').map k

/-- The adjoint of the base change of a map of complexes. -/
lemma adjunct_baseChangeHom (h : β'.comp α = α'.comp β) {K : (kFlat R).FullSubcategory}
    {N : (kFlat S).FullSubcategory} (k : (kFlatExtend α).obj K ⟶ N) :
    adjunct α' (baseChangeHom h k) =
      ((extendScalars β).mapHomologicalComplex _).map (adjunct α k) ≫
        complexBaseChange h N.obj := by
  refine HomologicalComplex.hom_ext _ _ fun n => ExtendScalars.hom_ext fun x => ?_
  let y : (extendScalars α).obj (K.obj.X n) := (1 : S) ⊗ₜ[R,α] x
  let z : (extendScalars β).obj (K.obj.X n) := (1 : R') ⊗ₜ[R,β] x
  have e₁ : ((kFlatExtendComp β α').inv.app K).hom.f n ((1 : S') ⊗ₜ[R',α'] z) =
      ((1 : S') ⊗ₜ[R,α'.comp β] x : (extendScalars (α'.comp β)).obj (K.obj.X n)) := by
    have e := extendScalarsComp_hom_app_one_tmul β α' (K.obj.X n) x
    refine (congrArg ((extendScalarsComp β α').inv.app (K.obj.X n)).hom e.symm).trans ?_
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
      ((extendScalarsComp β α').hom_inv_id_app (K.obj.X n))) _
  have e₂ : (baseChangeHom h k).hom.f n ((1 : S') ⊗ₜ[R',α'] z) =
      ((1 : S') ⊗ₜ[S,β'] (k.hom.f n y) : (extendScalars β').obj (N.obj.X n)) := by
    refine (congrArg ((extendTwice h K ≫ (kFlatExtend β').map k).hom.f n).hom e₁).trans ?_
    exact congrArg (((kFlatExtend β').map k).hom.f n).hom (extendTwice_one_tmul h K n x)
  exact e₂.trans (moduleBaseChange_one_tmul h (N.obj.X n) (k.hom.f n y)).symm

/-- Along flat maps base change preserves universal maps. -/
lemma quasiIso_baseChangeHom (h : β'.comp α = α'.comp β)
    (hp : IsPushout (CommRingCat.ofHom β) (CommRingCat.ofHom α) (CommRingCat.ofHom α')
      (CommRingCat.ofHom β')) (hf : α.Flat ∨ β.Flat) {K : (kFlat R).FullSubcategory}
    {N : (kFlat S).FullSubcategory} (k : (kFlatExtend α).obj K ⟶ N) (hk : QuasiIso (adjunct α k)) :
    QuasiIso (adjunct α' (baseChangeHom h k)) := by
  have h₁ : QuasiIso (((extendScalars β).mapHomologicalComplex _).map (adjunct α k)) := by
    obtain hα | hβ := hf
    · exact CochainComplex.IsKFlat.quasiIso_extendScalars β K.property
        (CochainComplex.IsKFlat.restrictScalars hα N.property) _
    · have := preservesFiniteLimits_extendScalars_of_flat hβ
      infer_instance
  have h₂ := isIso_complexBaseChange h hp N.obj
  have h₃ : QuasiIso (complexBaseChange h N.obj) := inferInstance
  rw [adjunct_baseChangeHom]
  exact quasiIso_comp (hφ := h₁) (hφ' := h₃) _ _

end ComplementaryLemmas.KernelConvolution
