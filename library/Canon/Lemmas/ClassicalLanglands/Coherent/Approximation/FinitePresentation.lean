/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/AlgebraicGeometry/Modules/Tilde.lean
  Copyright (c) 2024 Weihong Xu. Authors: Kevin Buzzard, Johan Commelin, Amelia Livingston, Sophie Morel, Jujian Zhang, Weihong Xu, Andrew Yang, Brian Nugent
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.CoherentExtension
import Mathlib.Algebra.Module.FinitePresentation

/-!
# Sections of finitely presented sheaves of modules

A finitely presented sheaf of modules has finitely presented modules of sections on the members of
some affine cover. Hence it has finitely generated sections over every affine open, and so has
the kernel of an epimorphism onto it from a quasi-coherent module with that property.

## Main results

* `AlgebraicGeometry.Scheme.Modules.exists_affine_cover_finitePresentation`.
* `AlgebraicGeometry.Scheme.Modules.hasFiniteSections_kernel_of_epi`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

/-- The image of a finite presentation is finite. -/
lemma SheafOfModules.Presentation.isFinite_map {C C' : Type*} [Category* C] [Category* C']
    {J : GrothendieckTopology C} {J' : GrothendieckTopology C'} {R : Sheaf J RingCat.{u}}
    {S : Sheaf J' RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasSheafify J' AddCommGrpCat.{u}]
    [J'.WEqualsLocallyBijective AddCommGrpCat.{u}] {M : SheafOfModules.{u} R} (P : M.Presentation)
    [P.IsFinite] (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    [PreservesColimitsOfSize.{u, u} F] (η : SheafOfModules.unit S ≅ F.obj (SheafOfModules.unit R)) :
    (P.map F η).IsFinite where
  isFiniteType_generators :=
    ⟨(SheafOfModules.Presentation.IsFinite.isFiniteType_generators (p := P)).finite⟩
  isFiniteType_relations :=
    ⟨(SheafOfModules.Presentation.IsFinite.isFiniteType_relations (p := P)).finite⟩

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The cokernel of a map of finite free modules is finitely presented. -/
lemma finitePresentation_cokernel {R : CommRingCat.{u}} {I J : Type u} [Finite I] [Finite J]
    (g : ModuleCat.of R (J →₀ R) ⟶ ModuleCat.of R (I →₀ R)) :
    Module.FinitePresentation R (cokernel g : ModuleCat.{u} R) := by
  have : Module.FinitePresentation R ((I →₀ R) ⧸ LinearMap.range g.hom) := by
    refine Module.finitePresentation_of_surjective (LinearMap.range g.hom).mkQ
      (LinearMap.range g.hom).mkQ_surjective ?_
    rw [Submodule.ker_mkQ, LinearMap.range_eq_map]
    exact Module.Finite.fg_top.map _
  exact Module.FinitePresentation.of_equiv (ModuleCat.cokernelIsoRangeQuotient g).symm.toLinearEquiv

set_option backward.isDefEq.respectTransparency false in
/-- A module with a presentation is the cokernel of a map between objects with free images. -/
lemma exists_cokernel_iso_of_presentation {N : X.Modules} (P : N.Presentation) {A : Type*}
    [Category* A] [Preadditive A] [HasCokernels A] (F : A ⥤ X.Modules) [F.Full] [F.Additive]
    [PreservesColimitsOfShape WalkingParallelPair F] (a : Type u → A)
    (e : ∀ ι, F.obj (a ι) ≅ SheafOfModules.free.{u} ι) :
    ∃ g : a P.relations.I ⟶ a P.generators.I, Nonempty (F.obj (cokernel g) ≅ N) := by
  let g := F.preimage ((e _).hom ≫ P.relations.π ≫ kernel.ι _ ≫ (e _).inv)
  let iso : cokernel (F.map g) ≅ cokernel (P.relations.π ≫ kernel.ι _) :=
    cokernel.mapIso _ _ (e _) (e _) (by simp [g])
  exact ⟨g, ⟨PreservesCokernel.iso F g ≪≫ iso ≪≫
    IsColimit.coconePointUniqueUpToIso (colimit.isColimit _) P.isColimit⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A finitely presented module has finitely presented global sections on an affine scheme. -/
theorem finitePresentation_moduleSpecΓ {R : CommRingCat.{u}} (N : (Spec R).Modules)
    (P : N.Presentation) [P.IsFinite] :
    Module.FinitePresentation R (moduleSpecΓFunctor.obj N) := by
  obtain ⟨g, ⟨e⟩⟩ := exists_cokernel_iso_of_presentation (X := Spec (.of R)) P (tilde.functor R)
    (fun ι ↦ ModuleCat.of R (ι →₀ R)) tildeFinsupp
  let e' : cokernel g ≅ moduleSpecΓFunctor.obj N :=
    tilde.toTildeΓNatIso.app (cokernel g) ≪≫ moduleSpecΓFunctor.mapIso e
  have := finitePresentation_cokernel g
  exact Module.FinitePresentation.of_equiv e'.toLinearEquiv

/-- Restricting a finite presentation along an open immersion gives a finite presentation. -/
theorem isFinite_presentationRestrict {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {M : X.Modules} (P : M.Presentation) [P.IsFinite] : (presentationRestrict f P).IsFinite where
  isFiniteType_generators :=
    ⟨(SheafOfModules.Presentation.IsFinite.isFiniteType_generators (p := P)).finite⟩
  isFiniteType_relations :=
    ⟨(SheafOfModules.Presentation.IsFinite.isFiniteType_relations (p := P)).finite⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A module isomorphic to one with a finite presentation has a finite presentation. -/
lemma exists_finite_presentation_of_isIso {M N : X.Modules} (f : M ⟶ N) [IsIso f]
    (h : ∃ P : M.Presentation, P.IsFinite) : ∃ Q : N.Presentation, Q.IsFinite :=
  let ⟨P, _⟩ := h
  ⟨P.ofIsIso.{u, u, u} f, inferInstance⟩

variable (F : X.Modules)

set_option backward.isDefEq.respectTransparency false in
/-- A finite presentation on the site of open sets of an open set gives one on the open set. -/
lemma exists_finite_presentation_restrict_of_over (W : X.Opens)
    (P : SheafOfModules.Presentation (SheafOfModules.over F W)) [P.IsFinite] :
    ∃ Q : (F.restrict W.ι).Presentation, Q.IsFinite :=
  exists_finite_presentation_of_isIso ((overFunctorEquiv W).app F).hom
    ⟨_, P.isFinite_map (overEquiv W).functor
      ((overFunctorEquiv W).app _ ≪≫ restrictUnitIso W.ι).symm⟩

variable {F} in
/-- Finite presentations of restrictions restrict further. -/
lemma exists_finite_presentation_restrict_comp {Y Z : Scheme.{u}} (v : Z ⟶ Y) (w : Y ⟶ X)
    [IsOpenImmersion v] [IsOpenImmersion w] {j : Z ⟶ X} [IsOpenImmersion j] (h : v ≫ w = j)
    (hF : ∃ P : (F.restrict w).Presentation, P.IsFinite) :
    ∃ Q : (F.restrict j).Presentation, Q.IsFinite := by
  subst h
  obtain ⟨P, _⟩ := hF
  exact exists_finite_presentation_of_isIso ((restrictFunctorComp v w).app F).inv
    ⟨presentationRestrict v P, isFinite_presentationRestrict v P⟩

variable {U : X.Opens} (hU : IsAffineOpen U)

/-- A finite presentation over an open set gives one on the spectrum of a smaller affine open. -/
lemma exists_finite_presentation_fromSpec {W : X.Opens} (h : U ≤ W)
    (hF : ∃ P : (F.restrict W.ι).Presentation, P.IsFinite) :
    ∃ Q : (F.restrict hU.fromSpec).Presentation, Q.IsFinite :=
  exists_finite_presentation_restrict_comp (hU.isoSpec.inv ≫ X.homOfLE h) W.ι
    (by rw [Category.assoc, X.homOfLE_ι, hU.isoSpec_inv_ι]) hF

/-- Near every point a finitely presented module has a finite presentation on the spectrum of an
affine open. -/
theorem exists_affine_presentation_isFinite [SheafOfModules.IsFinitePresentation.{u}
    (R := X.ringCatSheaf) F] (x : X) :
    ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
      ∃ P : (F.restrict hU.fromSpec).Presentation, P.IsFinite := by
  obtain ⟨⟨I, W, cov, pres⟩, hσ⟩ :=
    SheafOfModules.IsFinitePresentation.exists_quasicoherentData (M := F)
  rw [Opens.coversTop_iff] at cov
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (cov.ge (Set.mem_univ x))
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hi (W i).2
  have : (pres i).IsFinite := hσ.isFinite_presentation i
  exact ⟨U, hU, hxU, exists_finite_presentation_fromSpec F hU hUW
    (exists_finite_presentation_restrict_of_over F (W i) (pres i))⟩

/-- Global sections on the spectrum of a ring, as a module over the ring. -/
def sectionsTopEquiv {R : CommRingCat.{u}} (N : (Spec R).Modules) :
    moduleSpecΓFunctor.obj N ≃ₗ[R] Γ(N, (⊤ : (Spec R).Opens)) :=
  LinearEquiv.refl _ _

lemma fromSpec_image_top : hU.fromSpec ''ᵁ (⊤ : (Spec Γ(X, U)).Opens) = U := by
  simp

/-- Global sections on the spectrum of an affine open, as sections over it. -/
def sectionsFromSpecHom : Γ(F.restrict hU.fromSpec, (⊤ : (Spec Γ(X, U)).Opens)) →+ Γ(F, U) :=
  (F.presheaf.map (homOfLE (fromSpec_image_top hU).ge).op).hom.comp
    (F.restrictAppIso hU.fromSpec ⊤).hom.hom

lemma sectionsFromSpecHom_apply (y : Γ(F.restrict hU.fromSpec, (⊤ : (Spec Γ(X, U)).Opens))) :
    sectionsFromSpecHom F hU y =
      F.res (fromSpec_image_top hU).ge ((F.restrictAppIso hU.fromSpec ⊤).hom y) :=
  rfl

lemma bijective_sectionsFromSpecHom : Function.Bijective (sectionsFromSpecHom F hU) := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(F.restrictAppIso hU.fromSpec ⊤).inv
    (F.res (fromSpec_image_top hU).le y), ?_⟩⟩
  · rw [sectionsFromSpecHom_apply, sectionsFromSpecHom_apply] at h
    exact (ConcreteCategory.bijective_of_isIso (F.restrictAppIso hU.fromSpec ⊤).hom).injective
      (res_injective_of_le _ (fromSpec_image_top hU).le h)
  · rw [sectionsFromSpecHom_apply, Iso.inv_hom_id_apply, res_res, res_self]

lemma sectionsFromSpecHom_smul (r : Γ(X, U))
    (y : Γ(F.restrict hU.fromSpec, (⊤ : (Spec Γ(X, U)).Opens))) :
    sectionsFromSpecHom F hU (r • y) = r • sectionsFromSpecHom F hU y := by
  rw [sectionsFromSpecHom_apply, sectionsFromSpecHom_apply,
    restrictAppIso_hom_smul_fromSpec hU ⊤ r (fromSpec_image_top hU).le y, res_smul,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, homOfLE_comp]
  congr 1
  exact ConcreteCategory.congr_hom (X.presheaf.map_id (op U)) r

/-- The sections over an affine open are the global sections on its spectrum. -/
def sectionsFromSpecEquiv :
    Γ(F.restrict hU.fromSpec, (⊤ : (Spec Γ(X, U)).Opens)) ≃ₗ[Γ(X, U)] Γ(F, U) :=
  (AddEquiv.ofBijective (sectionsFromSpecHom F hU)
    (bijective_sectionsFromSpecHom F hU)).toLinearEquiv (sectionsFromSpecHom_smul F hU)

/-- The sections over an affine open are the global sections on its spectrum. -/
theorem finitePresentation_sections_of_fromSpec
    [h : Module.FinitePresentation Γ(X, U) (moduleSpecΓFunctor.obj (F.restrict hU.fromSpec))] :
    Module.FinitePresentation Γ(X, U) Γ(F, U) :=
  Module.FinitePresentation.of_equiv
    ((sectionsTopEquiv (F.restrict hU.fromSpec)).trans (sectionsFromSpecEquiv F hU))

/-- Near every point a finitely presented module has finitely presented sections over an affine
open. -/
lemma exists_affine_finitePresentation [SheafOfModules.IsFinitePresentation.{u}
    (R := X.ringCatSheaf) F] (x : X) :
    ∃ U : X.Opens, IsAffineOpen U ∧ x ∈ U ∧ Module.FinitePresentation Γ(X, U) Γ(F, U) := by
  obtain ⟨U, hU, hx, P, hP⟩ := exists_affine_presentation_isFinite F x
  have := finitePresentation_moduleSpecΓ (F.restrict hU.fromSpec) P
  exact ⟨U, hU, hx, finitePresentation_sections_of_fromSpec F hU⟩

/-- A finitely presented module has finitely presented sections on the members of an affine
cover. -/
theorem exists_affine_cover_finitePresentation [SheafOfModules.IsFinitePresentation.{u}
    (R := X.ringCatSheaf) F] :
    ∃ U : X → X.Opens, (∀ x, IsAffineOpen (U x)) ∧ ⨆ x, U x = ⊤ ∧
      ∀ x, Module.FinitePresentation Γ(X, U x) Γ(F, U x) := by
  choose U hU hx h using exists_affine_finitePresentation F
  exact ⟨U, hU, top_le_iff.mp fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩, h⟩

/-- A finitely presented module is quasi-coherent. -/
theorem isQuasicoherent_of_isFinitePresentation [SheafOfModules.IsFinitePresentation.{u}
    (R := X.ringCatSheaf) F] : F.IsQuasicoherent := by
  obtain ⟨σ, -⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData.{u}
    (R := X.ringCatSheaf) F
  exact SheafOfModules.QuasicoherentData.isQuasicoherent.{u, u, u} σ

/-- A finitely presented module has finitely generated sections over affine opens. -/
theorem hasFiniteSections_of_isFinitePresentation [SheafOfModules.IsFinitePresentation.{u}
    (R := X.ringCatSheaf) F] : F.HasFiniteSections := by
  have := isQuasicoherent_of_isFinitePresentation F
  obtain ⟨U, hU, hcov, h⟩ := exists_affine_cover_finitePresentation F
  refine hasFiniteSections_of_iSup_eq_top U hU hcov fun x => ?_
  have := h x
  infer_instance

variable {F}

/-- The kernel of an epimorphism onto a finitely presented module from a module with finitely
generated sections has finitely generated sections. -/
theorem hasFiniteSections_kernel_of_epi [SheafOfModules.IsFinitePresentation.{u}
    (R := X.ringCatSheaf) F] {M : X.Modules} [M.IsQuasicoherent] (hM : M.HasFiniteSections)
    (φ : M ⟶ F) [Epi φ] : (kernel φ).HasFiniteSections := by
  have := isQuasicoherent_of_isFinitePresentation F
  have := isQuasicoherent_kernel φ
  obtain ⟨U, hU, hcov, h⟩ := exists_affine_cover_finitePresentation F
  refine hasFiniteSections_of_iSup_eq_top U hU hcov fun x => ?_
  have := h x
  have := hM (U x) (hU x)
  have : Module.Finite Γ(X, U x) (LinearMap.ker (φ.appLinearMap (U x))) :=
    Module.Finite.iff_fg.mpr (Module.FinitePresentation.fg_ker (φ.appLinearMap (U x))
      (app_surjective_of_epi (hU x) φ))
  let k : Γ(kernel φ, U x) →ₗ[Γ(X, U x)] LinearMap.ker (φ.appLinearMap (U x)) :=
    ((kernel.ι φ).appLinearMap (U x)).codRestrict _ fun y => by
      rw [LinearMap.mem_ker, Hom.appLinearMap_apply, Hom.appLinearMap_apply,
        ← ConcreteCategory.comp_apply, ← Hom.comp_app, kernel.condition]
      rfl
  have hk : Function.Bijective k := by
    refine ⟨fun y z e => app_injective_of_mono (kernel.ι φ) _ (congrArg Subtype.val e),
      fun z => ?_⟩
    obtain ⟨y, hy⟩ := exists_app_eq_of_exact (ShortComplex.exact_of_f_is_kernel
      (ShortComplex.mk _ _ (kernel.condition φ)) (kernelIsKernel φ)) (U x) z.1 z.2
    exact ⟨y, Subtype.ext hy⟩
  exact Module.Finite.equiv (LinearEquiv.ofBijective k hk).symm

end AlgebraicGeometry.Scheme.Modules
