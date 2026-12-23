/-
The classes of sections over the intersection of two open sets.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffineClass

/-!
# The classes of sections over the intersection of two open sets

Let two open sets `U₀` and `U₁` cover a scheme `X` over `Spec A`.  They need not be affine.  A
section of a module `M` over `U₀ ⊓ U₁` has a class in `H¹(X, M)`.  Maps of modules and pull backs
act on the classes as they do on the sections, and smaller open sets that cover `X` give the same
classes.  The class of a section that extends to one of the two open sets is zero.

## Main definition

* `AlgebraicGeometry.Scheme.Modules.twoOpenClass`: the class of a section.

## Main results

* `AlgebraicGeometry.Scheme.Modules.twoOpenClass_eq_cohomologyOneEquivTwoCech`: for affine open sets
  it is the class of the section as a cocycle.
* `AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map_twoOpenClass`
* `AlgebraicGeometry.Scheme.Modules.cohomologyPullback_twoOpenClass`
-/

universe w w' w₁ w₂ u

open CategoryTheory TopologicalSpace Opposite Limits ComparisonTheorems.GeometricCanonicalBasis

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)

section Complexes

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The map on cohomology of a map from a complex to `RΓ(X, M)`. -/
def cohomologyOfHom {M : X.Modules} {K : CochainComplex (ModuleCat.{u} A) ℤ}
    (e : DerivedCategory.Q.obj K ⟶ derivedSectionsObj f M) (i : ℤ) :
    K.homology i ⟶ cohomologyModule f M i :=
  (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).inv.app K ≫
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map e

theorem cohomologyOfHom_comp_map {M M' : X.Modules} (u : M ⟶ M')
    {K K' : CochainComplex (ModuleCat.{u} A) ℤ}
    (e : DerivedCategory.Q.obj K ⟶ derivedSectionsObj f M)
    (e' : DerivedCategory.Q.obj K' ⟶ derivedSectionsObj f M') (ψ : K ⟶ K')
    (h : e ≫ derivedSectionsObjMap u f = DerivedCategory.Q.map ψ ≫ e') (i : ℤ) :
    cohomologyOfHom f e i ≫ (cohomologyFunctor f i).map u =
      HomologicalComplex.homologyMap ψ i ≫ cohomologyOfHom f e' i := by
  have h1 := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map h
  rw [Functor.map_comp, Functor.map_comp] at h1
  have h2 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).inv.naturality ψ
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans ?_)
  exact (reassoc_of% h2) _ |>.symm

variable {ι : Type} [LinearOrder ι] [Fintype ι] {U U' : ι → X.Opens}

/-- The map from the Čech complex of any open cover to `RΓ(X, M)`. -/
def cechToDerivedSections (M : X.Modules) (hU : ⨆ i, U i = ⊤) :
    DerivedCategory.Q.obj (cechModuleComplex f U M) ⟶ derivedSectionsObj f M :=
  have := isIso_Qh_cechResolutionPlus M hU
  DerivedCategory.Q.map (sectionsCechIso f U M).inv ≫
    complexToDerivedSections f (cechComplexPlus U M) (cechResolutionPlus U M)

theorem cechToDerivedSections_comp_map {M M' : X.Modules} (u : M ⟶ M') (h : ∀ i, U' i ≤ U i)
    (hU : ⨆ i, U i = ⊤) (hU' : ⨆ i, U' i = ⊤) :
    cechToDerivedSections f M hU ≫ derivedSectionsObjMap u f =
      DerivedCategory.Q.map (cechModuleRefine u h f) ≫ cechToDerivedSections f M' hU' := by
  have := isIso_Qh_cechResolutionPlus M hU
  have := isIso_Qh_cechResolutionPlus M' hU'
  rw [cechToDerivedSections, cechToDerivedSections, Category.assoc,
    complexToDerivedSections_comp_map u f (cechResolutionPlus U M) (cechResolutionPlus U' M')
      (ObjectProperty.homMk (cechRefine u h))
      (ObjectProperty.hom_ext _ (cechResolution_comp_cechRefine u h)), ← Category.assoc,
    ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  congr 2
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact cechRefine_comp_sectionsCechIso u h f

end Complexes

section Cycles

variable (M : X.Modules) (U : Fin 2 → X.Opens)

theorem cechModuleComplex_two_d : (cechModuleComplex f U M).d 1 2 = 0 := by
  rw [cechModuleComplex, HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
    (i' := 1) (j' := 2) (i := 1) (j := 2) rfl rfl, cechModuleSystem_two_d, zero_comp, comp_zero]

/-- The component of degree one of the Čech complex of two open sets as a part of the complex. -/
def twoCechInclusion :
    (cechModuleSystem f U M).obj Finset.univ ⟶ (cechModuleComplex f U M).X 1 :=
  let G := cechModuleSystem f U M
  let l : G.obj Finset.univ ⟶ (FinsetComplex.complex G).X 1 :=
    Pi.lift fun s ↦ FinsetComplex.trans G (Finset.eq_univ_of_card s.1 s.2).ge
  l ≫ ((FinsetComplex.complex G).extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).inv

/-- There is only one component of degree one. -/
theorem proj_comp_twoCechInclusion :
    ((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso ComplexShape.embeddingUpNat
      (i := 1) (i' := 1) rfl).hom ≫ FinsetComplex.proj (cechModuleSystem f U M) 1 Finset.univ ≫
        twoCechInclusion f M U = 𝟙 ((cechModuleComplex f U M).X 1) := by
  let G := cechModuleSystem f U M
  let l : G.obj Finset.univ ⟶ (FinsetComplex.complex G).X 1 :=
    Pi.lift fun s ↦ FinsetComplex.trans G (Finset.eq_univ_of_card s.1 s.2).ge
  have h1 : FinsetComplex.proj G 1 Finset.univ ≫ l = 𝟙 ((FinsetComplex.complex G).X 1) := by
    refine FinsetComplex.hom_ext G fun s hs ↦ ?_
    obtain rfl := Finset.eq_univ_of_card s hs
    refine (Category.assoc _ _ _).trans ?_
    have h2 : l ≫ FinsetComplex.proj G 1 Finset.univ = 𝟙 _ := by
      rw [FinsetComplex.proj, dif_pos (by simp), Pi.lift_π]
      exact G.map_id _
    exact (congrArg (_ ≫ ·) h2).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h1).trans (Category.id_comp _)))).trans ?_
  exact Iso.hom_inv_id _

/-- The sections over the intersection of two open sets as cycles of their Čech complex. -/
def twoCechCycle :
    (cechModuleSystem f U M).obj Finset.univ ⟶ (cechModuleComplex f U M).cycles 1 :=
  (cechModuleComplex f U M).liftCycles (twoCechInclusion f M U) 2 (by simp)
    (by rw [cechModuleComplex_two_d, comp_zero])

/-- A cycle comes from its component. -/
theorem twoCechCycle_proj (z : (cechModuleComplex f U M).cycles 1) :
    twoCechCycle f M U (FinsetComplex.proj (cechModuleSystem f U M) 1 Finset.univ
      (((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso ComplexShape.embeddingUpNat
        (i := 1) (i' := 1) rfl).hom ((cechModuleComplex f U M).iCycles 1 z))) = z := by
  refine (ModuleCat.mono_iff_injective ((cechModuleComplex f U M).iCycles 1)).1 inferInstance ?_
  exact (ConcreteCategory.congr_hom ((cechModuleComplex f U M).liftCycles_i
    (twoCechInclusion f M U) 2 (by simp) (by rw [cechModuleComplex_two_d, comp_zero])) _).trans
      (ConcreteCategory.congr_hom (proj_comp_twoCechInclusion f M U) _)

end Cycles

variable [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  (M : X.Modules) {U₀ U₁ V₀ V₁ : X.Opens}

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem iSup_twoOpens (hcov : U₀ ⊔ U₁ = ⊤) : ⨆ i, (![U₀, U₁] : Fin 2 → X.Opens) i = ⊤ :=
  eq_top_iff.2 (hcov ▸ sup_le (le_iSup ![U₀, U₁] 0) (le_iSup ![U₀, U₁] 1))

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
theorem inf_twoOpens : Finset.univ.inf (![U₀, U₁] : Fin 2 → X.Opens) = U₀ ⊓ U₁ := by
  simp [Fin.univ_succ]

/-- **The class in `H¹(X, M)` of a section** over the intersection of two open sets that cover `X`.
-/
def twoOpenClass (hcov : U₀ ⊔ U₁ = ⊤) :
    letI := sectionsModuleOver f M
    Γ(M, U₀ ⊓ U₁) →ₗ[A] cohomologyModule f M 1 :=
  letI := sectionsModuleOver f M
  (twoCechCycle f M ![U₀, U₁] ≫ (cechModuleComplex f ![U₀, U₁] M).homologyπ 1 ≫
    cohomologyOfHom f (cechToDerivedSections f M (iSup_twoOpens hcov)) 1).hom ∘ₗ
      (cechTermLinearEquiv f M ![U₀, U₁] Finset.univ inf_twoOpens).symm.toLinearMap

/-- The class of a section is that of its cycle. -/
theorem twoOpenClass_twoCechSection (hcov : U₀ ⊔ U₁ = ⊤) {U : Fin 2 → X.Opens}
    (hU' : U = ![U₀, U₁]) (hU : ⨆ i, U i = ⊤) (hW : Finset.univ.inf U = U₀ ⊓ U₁)
    (z : (cechModuleComplex f U M).cycles 1) :
    twoOpenClass f M hcov
        (M.res hW.ge (twoCechSection f M U ((cechModuleComplex f U M).iCycles 1 z))) =
      cohomologyOfHom f (cechToDerivedSections f M hU) 1
        ((cechModuleComplex f U M).homologyπ 1 z) := by
  subst hU'
  let := sectionsModuleOver f M
  have h1 := (cechTermLinearEquiv f M ![U₀, U₁] Finset.univ inf_twoOpens).symm_apply_apply
    (FinsetComplex.proj (cechModuleSystem f ![U₀, U₁] M) 1 Finset.univ
      (((FinsetComplex.complex (cechModuleSystem f ![U₀, U₁] M)).extendXIso
        ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).hom
          ((cechModuleComplex f ![U₀, U₁] M).iCycles 1 z)))
  refine (congrArg (fun y => cohomologyOfHom f (cechToDerivedSections f M hU) 1
    ((cechModuleComplex f ![U₀, U₁] M).homologyπ 1 (twoCechCycle f M ![U₀, U₁] y))) h1).trans ?_
  exact congrArg (fun y => cohomologyOfHom f (cechToDerivedSections f M hU) 1
    ((cechModuleComplex f ![U₀, U₁] M).homologyπ 1 y)) (twoCechCycle_proj f M _ z)

/-- **For affine open sets** the class is that of the section as a Čech cocycle. -/
theorem twoOpenClass_eq_cohomologyOneEquivTwoCech [X.IsSeparated] [M.IsQuasicoherent]
    (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤) (s : Γ(M, U₀ ⊓ U₁)) :
    letI := sectionsModuleOver f M
    twoOpenClass f M hcov s =
      cohomologyOneEquivTwoCech f M h₀ h₁ hcov (Submodule.Quotient.mk s) := by
  let _ := sectionsModuleOver f M
  obtain ⟨z, hz⟩ := exists_twoCechSection_eq f M ![U₀, U₁] (M.res inf_twoOpens.le s)
  have h1 := twoOpenClass_twoCechSection f M hcov rfl (iSup_twoOpens hcov) inf_twoOpens z
  have h2 := cohomologyOneEquivTwoCech_mk f M h₀ h₁ hcov rfl (iSup_twoOpens hcov)
    (Fin.forall_fin_two.2 ⟨h₀, h₁⟩) inf_twoOpens z
  rw [hz, res_res, res_self] at h1 h2
  exact h1.trans h2.symm

variable {M}

/-- **The map `H¹(X, M) ⟶ H¹(X, M')` on classes of sections**: the open sets for the second may be
smaller. -/
theorem cohomologyFunctor_map_twoOpenClass {M' : X.Modules} (u : M ⟶ M') (hcov : U₀ ⊔ U₁ = ⊤)
    (hcov' : V₀ ⊔ V₁ = ⊤) (hV₀ : V₀ ≤ U₀) (hV₁ : V₁ ≤ U₁) (s : Γ(M, U₀ ⊓ U₁)) :
    (cohomologyFunctor f 1).map u (twoOpenClass f M hcov s) =
      twoOpenClass f M' hcov' (u.app _ (M.res (inf_le_inf hV₀ hV₁) s)) := by
  have h : ∀ i, (![V₀, V₁] : Fin 2 → X.Opens) i ≤ (![U₀, U₁] : Fin 2 → X.Opens) i :=
    Fin.forall_fin_two.2 ⟨hV₀, hV₁⟩
  obtain ⟨z, hz⟩ := exists_twoCechSection_eq f M ![U₀, U₁] (M.res inf_twoOpens.le s)
  let ψ := cechModuleRefine u h f
  have h1 := twoOpenClass_twoCechSection f M hcov rfl (iSup_twoOpens hcov) inf_twoOpens z
  have h2 := twoOpenClass_twoCechSection f M' hcov' rfl (iSup_twoOpens hcov') inf_twoOpens
    (HomologicalComplex.cyclesMap ψ 1 z)
  have h3 := cohomologyOfHom_comp_map f u _ _ ψ
    (cechToDerivedSections_comp_map f u h (iSup_twoOpens hcov) (iSup_twoOpens hcov')) 1
  have h4 : (cechModuleComplex f ![V₀, V₁] M').iCycles 1 (HomologicalComplex.cyclesMap ψ 1 z) =
      ψ.f 1 ((cechModuleComplex f ![U₀, U₁] M).iCycles 1 z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ 1) z
  rw [h4, twoCechSection_cechModuleRefine, hz, res_app, res_res, res_res] at h2
  rw [hz, res_res, res_self] at h1
  refine (congrArg ((cohomologyFunctor f 1).map u) h1).trans (Eq.trans ?_ h2.symm)
  exact (ConcreteCategory.congr_hom h3 _).trans (congrArg
    (cohomologyOfHom f (cechToDerivedSections f M' (iSup_twoOpens hcov')) 1)
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ 1) z))

/-- **Smaller open sets** give the same classes. -/
theorem twoOpenClass_res (hcov : U₀ ⊔ U₁ = ⊤) (hcov' : V₀ ⊔ V₁ = ⊤) (hV₀ : V₀ ≤ U₀) (hV₁ : V₁ ≤ U₁)
    (s : Γ(M, U₀ ⊓ U₁)) :
    twoOpenClass f M hcov' (M.res (inf_le_inf hV₀ hV₁) s) = twoOpenClass f M hcov s := by
  refine (cohomologyFunctor_map_twoOpenClass f (𝟙 M) hcov hcov' hV₀ hV₁ s).symm.trans ?_
  rw [CategoryTheory.Functor.map_id]
  rfl

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)] in
/-- There is only the section zero over the empty set. -/
theorem eq_zero_of_le_bot {W : X.Opens} (hW : W ≤ ⊥) (s : Γ(M, W)) : s = 0 :=
  TopCat.Sheaf.eq_of_locally_eq' ⟨_, M.isSheaf⟩ (fun i : PEmpty.{1} => i.elim) W (fun i => i.elim)
    (hW.trans bot_le) s 0 fun i => i.elim

/-- The class of a section that extends to the first open set is zero. -/
theorem twoOpenClass_res_left (hcov : U₀ ⊔ U₁ = ⊤) (s : Γ(M, U₀)) :
    twoOpenClass f M hcov (M.res inf_le_left s) = 0 := by
  have h1 := twoOpenClass_res f (U₀ := U₀) (U₁ := ⊤) (sup_top_eq _) hcov le_rfl le_top
    (M.res inf_le_left s)
  have h2 := twoOpenClass_res f (U₀ := U₀) (U₁ := ⊤) (V₀ := ⊥) (V₁ := ⊤) (sup_top_eq _)
    (sup_top_eq _) bot_le le_rfl (M.res inf_le_left s)
  rw [res_res] at h1
  rw [h1, ← h2, eq_zero_of_le_bot inf_le_left (M.res _ _)]
  exact map_zero (twoOpenClass f M _)

/-- The class of a section that extends to the second open set is zero. -/
theorem twoOpenClass_res_right (hcov : U₀ ⊔ U₁ = ⊤) (s : Γ(M, U₁)) :
    twoOpenClass f M hcov (M.res inf_le_right s) = 0 := by
  have h1 := twoOpenClass_res f (U₀ := ⊤) (U₁ := U₁) (top_sup_eq _) hcov le_top le_rfl
    (M.res inf_le_right s)
  have h2 := twoOpenClass_res f (U₀ := ⊤) (U₁ := U₁) (V₀ := ⊤) (V₁ := ⊥) (top_sup_eq _)
    (top_sup_eq _) le_rfl bot_le (M.res inf_le_right s)
  rw [res_res] at h1
  rw [h1, ← h2, eq_zero_of_le_bot inf_le_right (M.res _ _)]
  exact map_zero (twoOpenClass f M _)

section Pullback

variable {A' : CommRingCat.{u}} {φ : A ⟶ A'} {X' : Scheme.{u}} (f' : X' ⟶ Spec A') (g : X' ⟶ X)
  (hg : g ≫ f = f' ≫ Spec.map φ) [HasDerivedCategory.{w₁} X'.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} A')]

theorem cohomologyOfHom_comp_cohomologyPullback {K : CochainComplex (ModuleCat.{u} A) ℤ}
    {K' : CochainComplex (ModuleCat.{u} A') ℤ}
    (e : DerivedCategory.Q.obj K ⟶ derivedSectionsObj f M)
    (e' : DerivedCategory.Q.obj K' ⟶ derivedSectionsObj f' ((pullback g).obj M))
    (ψ : K ⟶ ((ModuleCat.restrictScalars.{u} φ.hom).mapHomologicalComplex _).obj K')
    (hψ : e ≫ pullbackSectionsHom f f' g hg M =
      DerivedCategory.Q.map ψ ≫
        (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app K' ≫
          (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.map e') (i : ℤ) :
    cohomologyOfHom f e i ≫ cohomologyPullback f f' g hg M i =
      HomologicalComplex.homologyMap ψ i ≫
        ((K'.sc i).mapHomologyIso (ModuleCat.restrictScalars.{u} φ.hom)).hom ≫
          (ModuleCat.restrictScalars.{u} φ.hom).map (cohomologyOfHom f' e' i) := by
  let R := ModuleCat.restrictScalars.{u} φ.hom
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} A) i
  have h1 := congrArg H.map hψ
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h1
  have h2 := (mapDerivedCategoryHomologyIso R i).hom.naturality e'
  have h3 := mapDerivedCategoryHomologyIso_hom_app R i K'
  have h4 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).inv.naturality ψ
  have h5 : H.map (R.mapDerivedCategoryFactors.inv.app K') ≫
      H.map (R.mapDerivedCategoryFactors.hom.app K') = 𝟙 _ := by
    rw [← H.map_comp, Iso.inv_hom_id_app, H.map_id]
  dsimp only [Functor.comp_obj, Functor.comp_map] at h2 h4
  rw [cohomologyPullback, cohomologyOfHom, cohomologyOfHom]
  simp only [Category.assoc, Functor.map_comp]
  rw [reassoc_of% h1]
  erw [h2]
  rw [reassoc_of% h3, reassoc_of% h5]
  refine (reassoc_of% h4.symm) _ |>.trans (congrArg (HomologicalComplex.homologyMap ψ i ≫ ·) ?_)
  exact Iso.inv_hom_id_app_assoc _ _ _

/-- The map `RΓ(X, M) ⟶ RΓ(X', g^* M)` on the Čech complexes of open covers. -/
theorem cechToDerivedSections_comp_pullbackSectionsHom {ι : Type} [LinearOrder ι] [Fintype ι]
    {U : ι → X.Opens} (hU : ⨆ i, U i = ⊤) (hU' : ⨆ i, preimageCover g U i = ⊤) :
    cechToDerivedSections f M hU ≫ pullbackSectionsHom f f' g hg M =
      DerivedCategory.Q.map (cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)) ≫
        (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.app _ ≫
          (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategory.map
            (cechToDerivedSections f' ((pullback g).obj M) hU') := by
  have := isIso_Qh_cechResolutionPlus M hU
  have := isIso_Qh_cechResolutionPlus ((pullback g).obj M) hU'
  rw [cechToDerivedSections, Category.assoc,
    complexToDerivedSections_comp_pullbackSectionsHom f f' g hg (cechResolutionPlus U M)
      (cechResolutionPlus (preimageCover g U) ((pullback g).obj M))
      (ObjectProperty.homMk (cechPullbackComplex g M U)) (cechResolution_pullback g M U),
    cechToDerivedSections, Functor.map_comp]
  have hnat := (ModuleCat.restrictScalars.{u} φ.hom).mapDerivedCategoryFactors.inv.naturality
    (sectionsCechIso f' (preimageCover g U) ((pullback g).obj M)).inv
  dsimp only [Functor.comp_obj, Functor.comp_map] at hnat
  simp only [cechModuleComplexMap, Functor.map_comp, Category.assoc]
  erw [← reassoc_of% hnat]
  rw [← DerivedCategory.Q.map_comp_assoc (((ModuleCat.restrictScalars.{u}
      φ.hom).mapHomologicalComplex _).map (sectionsCechIso f' (preimageCover g U)
        ((pullback g).obj M)).hom),
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- **The pull back of the class of a section** is the class of its pull back, over any map of the
bases. -/
theorem cohomologyPullback_twoOpenClass (hcov : U₀ ⊔ U₁ = ⊤) (hcov' : g ⁻¹ᵁ U₀ ⊔ g ⁻¹ᵁ U₁ = ⊤)
    (s : Γ(M, U₀ ⊓ U₁)) :
    cohomologyPullback f f' g hg M 1 (twoOpenClass f M hcov s) =
      twoOpenClass f' ((pullback g).obj M) hcov' (pullbackSectionHom g M le_rfl s) := by
  let U : Fin 2 → X.Opens := ![U₀, U₁]
  have hUW : Finset.univ.inf U = U₀ ⊓ U₁ := inf_twoOpens
  let V : Fin 2 → X'.Opens := preimageCover g U
  have hV : V = ![g ⁻¹ᵁ U₀, g ⁻¹ᵁ U₁] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hV' : ⨆ i, V i = ⊤ := hV ▸ iSup_twoOpens hcov'
  have hVW : Finset.univ.inf V = g ⁻¹ᵁ U₀ ⊓ g ⁻¹ᵁ U₁ :=
    (inf_preimageCover g U Finset.univ).trans (congrArg (g ⁻¹ᵁ ·) hUW)
  obtain ⟨z, hz⟩ := exists_twoCechSection_eq f M U (M.res hUW.le s)
  let ψ := cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)
  obtain ⟨w, hw⟩ := exists_iCycles_eq f' ((pullback g).obj M) V
    (ψ.f 1 ((cechModuleComplex f U M).iCycles 1 z))
  have h1 := twoOpenClass_twoCechSection f M hcov rfl (iSup_twoOpens hcov) hUW z
  have h2 := twoOpenClass_twoCechSection f' ((pullback g).obj M) hcov' hV hV' hVW w
  have h3 := cohomologyOfHom_comp_cohomologyPullback f f' g hg _ _ ψ
    (cechToDerivedSections_comp_pullbackSectionsHom f f' g hg (M := M) (iSup_twoOpens hcov) hV') 1
  rw [hw, twoCechSection_cechPullbackComplex, hz, res_pullbackSection, pullbackSection_res] at h2
  rw [hz, res_res, res_self] at h1
  refine (congrArg (cohomologyPullback f f' g hg M 1) h1).trans (Eq.trans ?_ h2.symm)
  refine (ConcreteCategory.congr_hom h3 ((cechModuleComplex f U M).homologyπ 1 z)).trans ?_
  exact HomologicalComplex.homologyMap_comp_restrictScalars_homologyπ φ.hom ψ 1 z w hw _

end Pullback

end AlgebraicGeometry.Scheme.Modules
