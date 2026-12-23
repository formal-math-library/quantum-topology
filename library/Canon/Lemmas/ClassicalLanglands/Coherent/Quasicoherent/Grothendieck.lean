import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Coproduct
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.CountableSubmodule
import Canon.Lemmas.ClassicalLanglands.SchemeModules

/-!
# Quasi-coherent modules form a Grothendieck abelian category

Quasi-coherent modules are closed under small colimits in all modules, so their category has exact
filtered colimits.  On a quasi-compact quasi-separated scheme every section over a member of a
finite affine cover of a quasi-coherent module lies in a countably generated quasi-coherent
submodule, a quotient of one fixed sum of free modules on the members of the cover; so there is a
small separating family.

## Main results

* `AlgebraicGeometry.Scheme.Modules.epi_of_span_range_eq_top`: sections generating the sections
  over an affine cover generate a quasi-coherent module.
* `AlgebraicGeometry.Scheme.Modules.isGrothendieckAbelian_qc`: the category of quasi-coherent
  modules of a quasi-compact quasi-separated scheme is Grothendieck abelian.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

instance isClosedUnderColimitsOfShape_discrete_qcProp (J : Type u) :
    (qcProp X).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro M ⟨p⟩
    have (j : J) : (p.diag.obj ⟨j⟩).IsQuasicoherent := p.prop_diag_obj ⟨j⟩
    exact (qcProp X).prop_of_iso
      (HasColimit.isoOfNatIso Discrete.natIsoFunctor.symm ≪≫
        (colimit.isColimit p.diag).coconePointUniqueUpToIso p.isColimit)
      (isQuasicoherent_sigma fun j ↦ p.diag.obj ⟨j⟩)

instance hasColimits_qc : HasColimitsOfSize.{u, u} (qcProp X).FullSubcategory :=
  have : HasCoproducts.{u} (qcProp X).FullSubcategory := fun _ ↦ inferInstance
  has_colimits_of_hasCoequalizers_and_coproducts

instance preservesColimits_ι_qc : PreservesColimitsOfSize.{u, u} (qcProp X).ι :=
  have : HasCoproducts.{u} (qcProp X).FullSubcategory := fun _ ↦ inferInstance
  preservesColimits_of_preservesCoequalizers_and_coproducts _

instance ab5OfSize_qc : AB5OfSize.{u, u} (qcProp X).FullSubcategory where
  ofShape J _ _ := HasExactColimitsOfShape.domain_of_functor J (qcProp X).ι

/-- A map to a quasi-coherent module whose sections over the members of an affine cover generate
the sections of the module there is an epimorphism. -/
theorem epi_of_span_range_eq_top {P E : X.Modules} [E.IsQuasicoherent] (π : P ⟶ E) {ι : Type*}
    (W : ι → X.Opens) (hW : ∀ i, IsAffineOpen (W i)) (hcov : ⨆ i, W i = ⊤)
    (h : ∀ i, Submodule.span Γ(X, W i) (Set.range (π.app (W i))) = ⊤) : Epi π := by
  refine Preadditive.epi_of_cancel_zero _ fun {T} ψ hψ ↦ hom_ext _ _ fun U ↦ ?_
  ext s
  have h₀ (i : ι) (y : Γ(E, W i)) : ψ.app (W i) y = 0 := by
    have : Submodule.span Γ(X, W i) (Set.range (π.app (W i))) ≤
        LinearMap.ker (ψ.appLinearMap (W i)) := Submodule.span_le.2 <| by
      rintro _ ⟨p, rfl⟩
      exact congr(($hψ).app (W i) p)
    exact this ((h i).ge Submodule.mem_top)
  have hloc : ∀ x : U, ∃ D : X.Opens, ∃ hD : D ≤ U, x.1 ∈ D ∧ ψ.app D (E.res hD s) = 0 := by
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hcov.ge (Opens.mem_top x.1))
    obtain ⟨f, hfU, hxf⟩ := (hW i).exists_basicOpen_le (V := U) ⟨x.1, x.2⟩ hi
    obtain ⟨n, t, ht⟩ :=
      (isLocalizingOn_of_isAffineOpen (M := E) (hW i)).exists_lift f (E.res hfU s)
    refine ⟨_, hfU, hxf, eq_zero_of_map_pow_smul_eq_zero f n ?_⟩
    rw [← Hom.app_smul, ← ht, ← res_app, h₀]
    exact map_zero _
  choose D hD hxD hzero using hloc
  let F : TopCat.Sheaf Ab X := ⟨_, T.isSheaf⟩
  refine F.eq_of_locally_eq' D U (fun x ↦ homOfLE (hD x))
    (fun x hx ↦ Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxD ⟨x, hx⟩⟩) _ _ fun x ↦ ?_
  change T.res (hD x) (ψ.app U s) = T.res (hD x) ((0 : E ⟶ T).app U s)
  rw [res_app, res_app, hzero]
  rfl

/-- **On a quasi-compact quasi-separated scheme the category of quasi-coherent modules has a
separator.** -/
instance hasSeparator_qc [CompactSpace X] [QuasiSeparatedSpace X] :
    HasSeparator (qcProp X).FullSubcategory := by
  obtain ⟨S, hSfin, hS⟩ := isCompact_and_isOpen_iff_finite_and_eq_biUnion_affineOpens.mp
    ⟨(isCompact_univ : IsCompact (Set.univ : Set X)), isOpen_univ⟩
  have := hSfin.to_subtype
  let W : S → X.Opens := fun i ↦ i.1.1
  have hcov : ⨆ i, W i = ⊤ := by
    refine top_le_iff.mp fun x _ ↦ ?_
    obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hS.le (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨⟨w, hw⟩, hxw⟩
  let P : X.Modules := ∐ fun p : S × ULift.{u} ℕ ↦ freeOpen (W p.1)
  let Q (K : Shrink.{u} (Subobject P)) : X.Modules := cokernel ((equivShrink _).symm K).arrow
  let G (i : {K // (Q K).IsQuasicoherent}) : (qcProp X).FullSubcategory := ⟨Q i.1, i.2⟩
  have hG : (ObjectProperty.ofObj G).IsSeparating := by
    intro M N f g hfg
    have key (i : S) (x : Γ(M.obj, W i)) : (f.hom - g.hom).app (W i) x = 0 := by
      obtain ⟨E, ι, e, -, hE, he, y, rfl⟩ :=
        exists_countable_subobject_of_section M.obj W (fun i ↦ i.1.2) i x
      let π : P ⟶ E := Sigma.desc fun p ↦ (freeOpenEquiv (W p.1) E).symm (e p.1 p.2.down)
      have : Epi π := epi_of_span_range_eq_top π W (fun i ↦ i.1.2) hcov fun i ↦
        top_le_iff.1 ((he i).ge.trans (Submodule.span_mono (by
          rintro _ ⟨j, rfl⟩
          refine ⟨freeOpenEquiv (W i) _
            (Sigma.ι (fun p : S × ULift.{u} ℕ ↦ freeOpen (W p.1)) (i, ⟨j⟩)), ?_⟩
          rw [← freeOpenEquiv_comp, Sigma.ι_desc, AddEquiv.apply_symm_apply])))
      let K : Shrink.{u} (Subobject P) := equivShrink _ (Subobject.mk (kernel.ι π))
      let e' : Q K ≅ E :=
        eqToIso (congrArg (fun L : Subobject P ↦ cokernel L.arrow)
            ((equivShrink _).symm_apply_apply (Subobject.mk (kernel.ι π)))) ≪≫
          cokernelIsoOfEq (g := (Subobject.underlyingIso (kernel.ι π)).hom ≫ kernel.ι π)
            (by simp) ≪≫ cokernelEpiComp _ (kernel.ι π) ≪≫
          IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel (kernel.ι π))
            (Abelian.epiIsCokernelOfKernel (KernelFork.ofι (kernel.ι π) (kernel.condition π))
              (kernelIsKernel π))
      have hQ : (Q K).IsQuasicoherent := (qcProp X).prop_of_iso e'.symm hE
      have h := congr(($(hfg (G ⟨K, hQ⟩) (ObjectProperty.ofObj_apply G _)
        (ObjectProperty.homMk (e'.hom ≫ ι)))).hom)
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
        Category.assoc, cancel_epi] at h
      rw [← ConcreteCategory.comp_apply, ← Hom.comp_app, Preadditive.comp_sub, h, sub_self]
      rfl
    have : Epi (kernel.ι (f.hom - g.hom)) :=
      epi_of_span_range_eq_top _ W (fun i ↦ i.1.2) hcov fun i ↦ top_le_iff.1 fun x _ ↦
        Submodule.subset_span (exists_app_eq_of_exact (ShortComplex.exact_of_f_is_kernel
          (ShortComplex.mk _ _ (kernel.condition _)) (kernelIsKernel _)) (W i) x (key i x))
    exact ObjectProperty.hom_ext _ (sub_eq_zero.1 ((cancel_epi (kernel.ι (f.hom - g.hom))).1
      ((kernel.condition _).trans comp_zero.symm)))
  exact ⟨_, hG.isSeparator_coproduct⟩

/-- **The category of quasi-coherent modules of a quasi-compact quasi-separated scheme is
Grothendieck abelian.** -/
instance isGrothendieckAbelian_qc [CompactSpace X] [QuasiSeparatedSpace X] :
    IsGrothendieckAbelian.{u} (qcProp X).FullSubcategory where

end AlgebraicGeometry.Scheme.Modules
