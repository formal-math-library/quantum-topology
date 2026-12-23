import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.OpenSections
import Mathlib.Algebra.Category.ModuleCat.Kernels
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Extending modules over the operators from an affine open

On a smooth separated scheme over a field of characteristic zero sections over an affine open `W`
of quasi-coherent D-modules have a right adjoint: a module goes to the D-module, supported in `W`,
with those sections. It is exact and the counit is invertible.

## Main definitions and results

* `DerivedGeometry.SmoothCrystals.extendSections`, `openSectionsAdjunction`;
* `DerivedGeometry.SmoothCrystals.isIso_openSectionsAdjunction_counit`;
* `DerivedGeometry.SmoothCrystals.isSupported_extendSections`;
* `DerivedGeometry.SmoothCrystals.acyclic_openSections_extendSections`.
-/

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace ClassicalLanglands

noncomputable section

namespace DerivedGeometry.SmoothCrystals

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : X.left.Opens}

variable (W) in
/-- The sections of a D-module extend uniquely from the intersections with `W`. -/
def HasSectionsOn (B : SheafOfModules.{u} (differentialOperatorSheaf X)) : Prop :=
  ∀ V : X.left.Opens, Function.Bijective (B.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op)

/-- An extension from `W` has its sections on `W`. -/
theorem hasSectionsOn_extendFromOpen (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    HasSectionsOn W ((extendFromOpen W (differentialOperatorSheaf X)).obj M) := fun V =>
  Function.bijective_iff_has_inverse.2
    ⟨fun x ↦ resHom M (le_inf inf_le_left (le_inf inf_le_right inf_le_left) :
        W ⊓ V ≤ W ⊓ (V ⊓ W)) x,
      fun x ↦ (resHom_resHom M (le_inf inf_le_left (le_inf inf_le_right inf_le_left) :
        W ⊓ V ≤ W ⊓ (V ⊓ W)) (inf_le_inf_left W inf_le_left) x).trans
          (resHom_self M (le_rfl : W ⊓ V ≤ W ⊓ V) x),
      fun y ↦ (resHom_resHom M (inf_le_inf_left W inf_le_left)
        (le_inf inf_le_left (le_inf inf_le_right inf_le_left) : W ⊓ V ≤ W ⊓ (V ⊓ W)) y).trans
          (resHom_self M (le_rfl : W ⊓ (V ⊓ W) ≤ W ⊓ (V ⊓ W)) y)⟩

/-- A D-module with sections on `W` is supported in it. -/
theorem HasSectionsOn.isSupported {B : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hB : HasSectionsOn W B) : IsAffineOpen.IsSupported W ((forgetAction X).obj B) :=
  fun V _ => by
    suffices key : ∀ (A : X.left.Opens) (_ : A = V ⊓ W) (h : A ≤ V),
        Function.Bijective (B.val.map (homOfLE h).op) from key _ (inf_comm W V) inf_le_right
    rintro A rfl h
    exact hB V

variable [CharZero k] [Smooth X.hom] (hW : IsAffineOpen W)

include hW in
/-- Maps into a D-module with sections on `W` are the linear maps of the sections over `W`. -/
theorem bijective_operatorSections_map {M B : DModule X} (hB : HasSectionsOn W B.obj) :
    Function.Bijective ((operatorSections W).map : (M ⟶ B) → _) := by
  refine ⟨fun f g h => ?_, fun φ => ?_⟩
  · refine InducedCategory.hom_ext ((SheafOfModules.bijective_overFunctor_map hB).1 ?_)
    exact hom_over_ext hW M.property fun m => congr(($h) m)
  · obtain ⟨s, hs⟩ := exists_overApp_eq (N := B.obj) hW M.property φ.hom
    obtain ⟨f, hf⟩ := SheafOfModules.exists_over_map_eq hB s
    subst hf
    exact ⟨InducedCategory.homMk f, ModuleCat.hom_ext (LinearMap.ext hs)⟩

/-- Maps into a D-module with sections on `W` are the linear maps of the sections over `W`, over
the differential operators of the functions. -/
theorem bijective_openSections_map {M B : DModule X} (hB : HasSectionsOn W B.obj) :
    Function.Bijective ((openSections hW).map : (M ⟶ B) → _) :=
  ((operatorsModulesEquiv hW).fullyFaithfulFunctor.map_bijective _ _).comp
    (bijective_operatorSections_map hW hB)

variable [X.left.IsSeparated]

variable (W) in
/-- The extension from `W` of a quasi-coherent D-module. -/
abbrev extendDModule (hW : IsAffineOpen W) (M : DModule X) : DModule X :=
  ⟨(extendFromOpen W (differentialOperatorSheaf X)).obj M.obj,
    isQuasicoherentDModule_extendFromOpen hW M.property⟩

omit [CharZero k] [Smooth X.hom] in
/-- The map to the extension from `W` is an isomorphism on sections over `W`. -/
private theorem exists_isIso_operatorSections_map (M : DModule X) :
    ∃ η : M ⟶ extendDModule W hW M, IsIso ((operatorSections W).map η) :=
  ⟨InducedCategory.homMk ((extendFromOpenUnit W (differentialOperatorSheaf X)).app M.obj),
    (ConcreteCategory.isIso_iff_bijective _).2 (bijective_unit_sections W M.obj)⟩

/-- Every module has a presentation by free modules. -/
private theorem exists_cokernel_iso {R : Type u} [Ring R] {F : Type u → ModuleCat.{u} R}
    (hF : ∀ S, Nonempty ((S →₀ R) ≃ₗ[R] F S)) (N : ModuleCat.{u} R) :
    ∃ (S T : Type u) (θ : F S ⟶ F T), Nonempty (cokernel θ ≅ N) := by
  let p := Finsupp.linearCombination R (id : N → N)
  have hp : Function.Surjective p := fun n => ⟨Finsupp.single n 1,
    (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)⟩
  obtain ⟨e⟩ := hF N
  obtain ⟨e'⟩ := hF (LinearMap.ker p)
  let q := (LinearMap.ker p).subtype ∘ₗ Finsupp.linearCombination R id
  have hr : LinearMap.range (e.toLinearMap ∘ₗ q ∘ₗ e'.symm.toLinearMap) =
      LinearMap.ker (p ∘ₗ e.symm.toLinearMap) := by
    rw [LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ e'.symm.range,
      LinearMap.range_comp, Finsupp.range_linearCombination, Set.range_id, Submodule.span_univ,
      Submodule.map_top, Submodule.range_subtype, LinearMap.ker_comp]
    exact Submodule.map_equiv_eq_comap_symm e _
  exact ⟨LinearMap.ker p, N, ModuleCat.ofHom (X := F _) (Y := F _) _,
    ⟨ModuleCat.cokernelIsoRangeQuotient _ ≪≫ ((Submodule.quotEquivOfEq _ _ hr).trans
      ((p ∘ₗ e.symm.toLinearMap).quotKerEquivOfSurjective
        (hp.comp e.symm.surjective))).toModuleIso⟩⟩

include hW in
/-- Every module over the operators on `W` is the module of sections of a D-module with sections
on `W`. -/
theorem exists_hasSectionsOn (N : ModuleCat.{u} ((differentialOperatorSheaf X).obj.obj (op W))) :
    ∃ B : DModule X, HasSectionsOn W B.obj ∧ Nonempty ((operatorSections W).obj B ≅ N) := by
  let F (S : Type u) : DModule X := ⟨SheafOfModules.free S, isQuasicoherentDModule_free S⟩
  obtain ⟨S, T, θ, ⟨e⟩⟩ := exists_cokernel_iso (F := fun S => (operatorSections W).obj (F S))
    (fun S => ⟨.ofBijective (toFreeSections W S) (bijective_toFreeSections hW S)⟩) N
  have := (preservesFiniteLimits_and_colimits_operatorSections (X := X) hW).2
  obtain ⟨η, _⟩ := exists_isIso_operatorSections_map hW (F T)
  obtain ⟨ψ, hψ⟩ := (bijective_operatorSections_map hW (M := F S) (B := extendDModule W hW (F T))
    (hasSectionsOn_extendFromOpen _)).2 (θ ≫ (operatorSections W).map η)
  obtain ⟨η', _⟩ := exists_isIso_operatorSections_map hW (cokernel ψ)
  exact ⟨extendDModule W hW (cokernel ψ), hasSectionsOn_extendFromOpen _,
    ⟨(asIso ((operatorSections W).map η')).symm ≪≫ PreservesCokernel.iso (operatorSections W) ψ ≪≫
      cokernelIsoOfEq hψ ≪≫ cokernelCompIsIso θ ((operatorSections W).map η) ≪≫ e⟩⟩

/-- A D-module with sections on `W` with given sections over the differential operators. -/
def extendObj (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) : DModule X :=
  (exists_hasSectionsOn hW ((operatorsModulesEquiv hW).inverse.obj N)).choose

theorem hasSectionsOn_extendObj (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    HasSectionsOn W (extendObj hW N).obj :=
  (exists_hasSectionsOn hW ((operatorsModulesEquiv hW).inverse.obj N)).choose_spec.1

/-- The sections over `W` of the extension of a module. -/
def openSectionsExtendIso (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    (openSections hW).obj (extendObj hW N) ≅ N :=
  (operatorsModulesEquiv hW).functor.mapIso
      (exists_hasSectionsOn hW ((operatorsModulesEquiv hW).inverse.obj N)).choose_spec.2.some ≪≫
    (operatorsModulesEquiv hW).counitIso.app N

/-- Maps to the extension of a module are the linear maps from the sections over `W`. -/
def openSectionsHomEquiv (M : DModule X)
    (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    ((openSections hW).obj M ⟶ N) ≃ (M ⟶ extendObj hW N) :=
  ((Equiv.ofBijective _ (bijective_openSections_map hW (M := M)
    (hasSectionsOn_extendObj hW N))).trans ((openSectionsExtendIso hW N).homToEquiv)).symm

theorem openSectionsHomEquiv_naturality (M' M : DModule X)
    (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) (f : M' ⟶ M)
    (g : (openSections hW).obj M ⟶ N) :
    openSectionsHomEquiv hW M' N ((openSections hW).map f ≫ g) =
      f ≫ openSectionsHomEquiv hW M N g := by
  refine (openSectionsHomEquiv hW M' N).symm.injective ?_
  rw [Equiv.symm_apply_apply]
  change _ = (openSections hW).map (f ≫ openSectionsHomEquiv hW M N g) ≫ _
  rw [Functor.map_comp, Category.assoc]
  exact congrArg (_ ≫ ·) ((openSectionsHomEquiv hW M N).symm_apply_apply g).symm

/-- Extension from `W` of modules over the differential operators of its functions. -/
def extendSections : ModuleCat.{u} (differentialOperators k Γ(X.left, W)) ⥤ DModule X :=
  Adjunction.rightAdjointOfEquiv (openSectionsHomEquiv hW) (openSectionsHomEquiv_naturality hW)

/-- Sections over `W` are left adjoint to extension from `W`. -/
def openSectionsAdjunction : openSections hW ⊣ extendSections hW :=
  Adjunction.adjunctionOfEquivRight (openSectionsHomEquiv hW) (openSectionsHomEquiv_naturality hW)

theorem openSectionsAdjunction_counit_app
    (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    (openSectionsAdjunction hW).counit.app N = (openSectionsExtendIso hW N).hom := by
  refine (?_ : _ = (openSections hW).map (𝟙 _) ≫ (openSectionsExtendIso hW N).hom).trans
    (by simp only [CategoryTheory.Functor.map_id, Category.id_comp])
  rfl

/-- The sections over `W` of an extension give the module back. -/
instance isIso_openSectionsAdjunction_counit : IsIso (openSectionsAdjunction hW).counit :=
  haveI : ∀ N, IsIso ((openSectionsAdjunction hW).counit.app N) := fun N => by
    rw [openSectionsAdjunction_counit_app]
    infer_instance
  NatIso.isIso_of_isIso_app _

instance : (extendSections hW).Additive :=
  (openSectionsAdjunction hW).right_adjoint_additive

instance : PreservesFiniteLimits (extendSections hW) :=
  haveI := (openSectionsAdjunction hW).rightAdjoint_preservesLimits
  inferInstance

include hW in
omit [CharZero k] [Smooth X.hom] in
/-- A map between D-modules with sections on `W` is an epimorphism if it is one on the sections
over `W`. -/
theorem epi_of_epi_openSections {B B' : DModule X} (hB : HasSectionsOn W B.obj)
    (hB' : HasSectionsOn W B'.obj) (ψ : B ⟶ B') [Epi ((openSections hW).map ψ)] : Epi ψ := by
  refine Preadditive.epi_of_isZero_cokernel ψ ?_
  have h0 : IsZero ((openSections hW).obj (cokernel ψ)) :=
    (isZero_cokernel_of_epi ((openSections hW).map ψ)).of_iso
      (PreservesCokernel.iso (openSections hW) ψ)
  refine IsZero.of_full_of_faithful_of_isZero (isQuasicoherentDModule X).ι _
    (isZero_of_sections_eq_zero fun x U hx => ?_)
  obtain ⟨V, hV, hxV, hVU⟩ := exists_isAffineOpen_mem_and_subset hx
  refine ⟨V, hxV, hVU, fun c => ?_⟩
  have : Epi (cokernel.π ψ).hom :=
    inferInstanceAs (Epi ((isQuasicoherentDModule X).ι.map (cokernel.π ψ)))
  obtain ⟨s, rfl⟩ := app_surjective_of_epi hV (cokernel.π ψ).hom B'.property
    (cokernel ψ).property c
  obtain ⟨t, ht⟩ := (ShortComplex.moduleCat_exact_iff _).1
    (exact_operatorSections (hV.inf hW) (ShortComplex.exact_cokernel ψ))
    (B'.obj.val.map (homOfLE (inf_le_left : V ⊓ W ≤ V)).op s)
    (sections_eq_zero_of_le hW h0 inf_le_right _)
  obtain ⟨t', rfl⟩ := (hB V).2 t
  have hs : ψ.hom.val.app (op V) t' = s := (hB' V).1
    ((PresheafOfModules.naturality_apply ψ.hom.val
      (homOfLE (inf_le_left : V ⊓ W ≤ V)).op t').symm.trans ht)
  rw [← hs]
  exact congr((($(cokernel.condition ψ)).hom.val.app (op V)) t')

include hW in
omit [CharZero k] [Smooth X.hom] [X.left.IsSeparated] in
/-- An epimorphism on the sections over `W` is one on the sections over the affine opens inside
`W`. -/
theorem epi_openSections_map_of_le {M M' : DModule X} (ψ : M ⟶ M')
    [Epi ((openSections hW).map ψ)] {U : X.left.Opens} (hUW : U ≤ W) (hU : IsAffineOpen U) :
    Epi ((openSections hU).map ψ) := by
  have h0 : IsZero ((openSections hW).obj (cokernel ψ)) :=
    (isZero_cokernel_of_epi ((openSections hW).map ψ)).of_iso
      (PreservesCokernel.iso (openSections hW) ψ)
  have : Subsingleton ((openSections hU).obj (cokernel ψ)) :=
    subsingleton_of_forall_eq 0 fun s => sections_eq_zero_of_le hW h0 hUW s
  exact Preadditive.epi_of_isZero_cokernel _ ((ModuleCat.isZero_of_subsingleton
    ((openSections hU).obj (cokernel ψ))).of_iso (PreservesCokernel.iso (openSections hU) ψ).symm)

/-- Extension from `W` keeps epimorphisms. -/
instance preservesEpimorphisms_extendSections : (extendSections hW).PreservesEpimorphisms where
  preserves {N N'} f _ :=
    haveI : Epi ((openSections hW).map ((extendSections hW).map f)) :=
      ((MorphismProperty.epimorphisms _).arrow_mk_iso_iff (Arrow.isoMk
        (asIso ((openSectionsAdjunction hW).counit.app N))
        (asIso ((openSectionsAdjunction hW).counit.app N'))
        ((openSectionsAdjunction hW).counit.naturality f).symm)).2
        (MorphismProperty.epimorphisms.infer_property f)
    epi_of_epi_openSections hW (hasSectionsOn_extendObj hW N) (hasSectionsOn_extendObj hW N')
      ((extendSections hW).map f)

instance : PreservesFiniteColimits (extendSections hW) :=
  haveI : (extendSections hW).PreservesHomology :=
    Functor.preservesHomology_of_preservesEpis_and_kernels _
  Functor.preservesFiniteColimits_of_preservesHomology _

/-- An extension from `W` is supported in `W`. -/
theorem isSupported_extendSections (N : ModuleCat.{u} (differentialOperators k Γ(X.left, W))) :
    IsAffineOpen.IsSupported W ((forgetAction X).obj ((extendSections hW).obj N).obj) :=
  (hasSectionsOn_extendObj hW N).isSupported

/-- If a quasi-coherent D-module vanishes on an affine open, so does the extension of its sections
over another one. -/
theorem isZero_openSections_extendSections {W' : X.left.Opens} (hW' : IsAffineOpen W')
    {M : DModule X} (h : IsZero ((openSections hW').obj M)) :
    IsZero ((openSections hW').obj ((extendSections hW).obj ((openSections hW).obj M))) := by
  let E := (extendSections hW).obj ((openSections hW).obj M)
  let η : M ⟶ E := (openSectionsAdjunction hW).unit.app M
  have : IsIso ((openSections hW).map η) :=
    IsIso.of_isIso_fac_right ((openSectionsAdjunction hW).left_triangle_components M)
  have hsub : Subsingleton ((openSections hW').obj E) := subsingleton_of_forall_eq 0 fun s => by
    obtain ⟨t, ht⟩ := (ModuleCat.epi_iff_surjective ((openSections (hW'.inf hW)).map η)).1
      (epi_openSections_map_of_le hW η inf_le_right (hW'.inf hW))
      (E.obj.val.map (homOfLE (inf_le_left : W' ⊓ W ≤ W')).op s)
    have : E.obj.val.map (homOfLE (inf_le_left : W' ⊓ W ≤ W')).op s = 0 :=
      ht.symm.trans ((congrArg _ (sections_eq_zero_of_le hW' h inf_le_left t)).trans (map_zero _))
    exact (hasSectionsOn_extendObj hW _ W').1 (this.trans (map_zero _).symm)
  exact ModuleCat.isZero_of_subsingleton _

/-- If a complex of quasi-coherent D-modules is acyclic on an affine open, so is the extension of
its sections over another one. -/
theorem acyclic_openSections_extendSections {W' : X.left.Opens} (hW' : IsAffineOpen W')
    {K : CochainComplex (DModule X) ℤ}
    (h : (((openSections hW').mapHomologicalComplex _).obj K).Acyclic) :
    (((openSections hW ⋙ extendSections hW ⋙ openSections hW').mapHomologicalComplex _).obj
      K).Acyclic := fun n => by
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  refine (isZero_openSections_extendSections hW hW' ?_).of_iso
    ((K.sc n).mapHomologyIso (openSections hW ⋙ extendSections hW ⋙ openSections hW'))
  exact (h n).isZero_homology.of_iso ((K.sc n).mapHomologyIso (openSections hW')).symm

omit [CharZero k] [Smooth X.hom] in
/-- A D-module with sections on `W` vanishes on an affine open exactly when it vanishes on its
intersection with `W`. -/
theorem isZero_openSections_iff_inf {W' : X.left.Opens} (hW' : IsAffineOpen W') {B : DModule X}
    (hB : HasSectionsOn W B.obj) :
    IsZero ((openSections hW').obj B) ↔ IsZero ((openSections (hW'.inf hW)).obj B) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : Subsingleton ((openSections (hW'.inf hW)).obj B) :=
      subsingleton_of_forall_eq 0 fun s => sections_eq_zero_of_le hW' h inf_le_left s
    exact ModuleCat.isZero_of_subsingleton _
  · have := ModuleCat.subsingleton_of_isZero h
    have : Subsingleton ((openSections hW').obj B) := subsingleton_of_forall_eq 0 fun s =>
      (hB W').1 (this.elim (α := (openSections (hW'.inf hW)).obj B) _ _)
    exact ModuleCat.isZero_of_subsingleton _

/-- An extension from `W` of a complex is acyclic on an affine open exactly when it is acyclic on
its intersection with `W`. -/
theorem acyclic_openSections_iff_inf {W' : X.left.Opens} (hW' : IsAffineOpen W')
    (N : CochainComplex (ModuleCat.{u} (differentialOperators k Γ(X.left, W))) ℤ) :
    (((extendSections hW ⋙ openSections hW').mapHomologicalComplex _).obj N).Acyclic ↔
      (((extendSections hW ⋙ openSections (hW'.inf hW)).mapHomologicalComplex _).obj
        N).Acyclic := by
  refine forall_congr' fun n => ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology,
    HomologicalComplex.exactAt_iff_isZero_homology]
  refine ((N.sc n).mapHomologyIso (extendSections hW ⋙ openSections hW')).isZero_iff.trans ?_
  refine Iff.trans ?_
    ((N.sc n).mapHomologyIso (extendSections hW ⋙ openSections (hW'.inf hW))).isZero_iff.symm
  exact isZero_openSections_iff_inf hW hW' (hasSectionsOn_extendObj hW _)

end DerivedGeometry.SmoothCrystals

end
