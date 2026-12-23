/-
The classes of sections over the intersection of two affine open sets.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.BaseChange.CohomologyPullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.Refinement
import Canon.Lemmas.Links3.TwistedHomology.MapHomology

/-!
# The classes of sections over the intersection of two affine open sets

Let two affine open sets `U₀` and `U₁` cover a scheme `X`.  A section of a quasi-coherent module `M`
over `U₀ ⊓ U₁` has a class in `H¹(X, M)`.  Maps of modules and pull backs act on the classes as they
do on the sections.  Smaller affine open sets that cover `X` give the same classes.

## Main results

* `AlgebraicGeometry.Scheme.Modules.cohomologyFunctor_map_cohomologyOneEquivTwoCech`
* `AlgebraicGeometry.Scheme.Modules.cohomologyPullback_cohomologyOneEquivTwoCech`
-/

universe w w' w₁ w₂ u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

theorem HomologicalComplex.homologyMap_comp_restrictScalars_homologyπ {k k' : Type u} [CommRing k]
    [CommRing k'] (σ : k →+* k') {ι : Type*} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} k) c} {K' : HomologicalComplex (ModuleCat.{u} k') c}
    (f : K ⟶ ((ModuleCat.restrictScalars.{u} σ).mapHomologicalComplex c).obj K') (n : ι)
    (z : K.cycles n) (w : K'.cycles n) (h : K'.iCycles n w = f.f n (K.iCycles n z))
    {N : ModuleCat.{u} k'} (p : K'.homology n ⟶ N) :
    (homologyMap f n ≫ ((K'.sc n).mapHomologyIso (ModuleCat.restrictScalars.{u} σ)).hom ≫
      (ModuleCat.restrictScalars.{u} σ).map p) (K.homologyπ n z) = p (K'.homologyπ n w) :=
  congrArg p (homologyMap_restrictScalars_homologyπ σ f n z w h)

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (M : X.Modules)

/-- The section over the intersection of two open sets in degree one of their Čech complex. -/
def twoCechSection (U : Fin 2 → X.Opens) (x : (cechModuleComplex f U M).X 1) :
    Γ(M, Finset.univ.inf U) :=
  cechTermEquiv f U M Finset.univ (FinsetComplex.proj (cechModuleSystem f U M) 1 Finset.univ
    (((FinsetComplex.complex (cechModuleSystem f U M)).extendXIso ComplexShape.embeddingUpNat
      (i := 1) (i' := 1) rfl).hom x))

/-- The Čech complex of two open sets ends in degree one. -/
theorem cechModuleSystem_two_d (U : Fin 2 → X.Opens) :
    (FinsetComplex.complex (cechModuleSystem f U M)).d 1 2 = 0 := by
  have : IsEmpty (FinsetComplex.Simplex (Fin 2) 2) := ⟨fun s ↦ by
    have := s.1.card_le_univ
    have := s.2
    simp at *
    omega⟩
  exact (((IsZero.iff_id_eq_zero _).2
    (Pi.hom_ext _ _ fun s ↦ isEmptyElim s)) : IsZero _).eq_of_tgt _ _

/-- Every element of degree one of the Čech complex of two open sets is a cycle. -/
theorem exists_iCycles_eq (U : Fin 2 → X.Opens) (x : (cechModuleComplex f U M).X 1) :
    ∃ z : (cechModuleComplex f U M).cycles 1, (cechModuleComplex f U M).iCycles 1 z = x := by
  have h : (cechModuleComplex f U M).d 1 2 = 0 := by
    rw [cechModuleComplex, HomologicalComplex.extend_d_eq _ ComplexShape.embeddingUpNat
      (i' := 1) (j' := 2) (i := 1) (j := 2) rfl rfl, cechModuleSystem_two_d, zero_comp, comp_zero]
  exact ⟨(cechModuleComplex f U M).liftCycles (𝟙 _) 2 (by simp) (by rw [h, comp_zero]) x,
    ConcreteCategory.congr_hom (HomologicalComplex.liftCycles_i _ _ _ _ _) x⟩

/-- Every section over the intersection is that of a cycle. -/
theorem exists_twoCechSection_eq (U : Fin 2 → X.Opens) (s : Γ(M, Finset.univ.inf U)) :
    ∃ z : (cechModuleComplex f U M).cycles 1,
      twoCechSection f M U ((cechModuleComplex f U M).iCycles 1 z) = s := by
  let G := cechModuleSystem f U M
  let ξ := (FinsetComplex.complex G).extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl
  let l : G.obj Finset.univ ⟶ (FinsetComplex.complex G).X 1 :=
    Pi.lift fun s ↦ FinsetComplex.trans G (Finset.eq_univ_of_card s.1 s.2).ge
  have hl : (l ≫ ξ.inv) ≫ ξ.hom ≫ FinsetComplex.proj G 1 Finset.univ = 𝟙 _ := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, FinsetComplex.proj, dif_pos (by simp), Pi.lift_π]
    exact G.map_id _
  obtain ⟨z, hz⟩ := exists_iCycles_eq f M U
    ((l ≫ ξ.inv) ((cechTermEquiv f U M Finset.univ).symm s))
  refine ⟨z, (congrArg (twoCechSection f M U) hz).trans ?_⟩
  exact (congrArg (cechTermEquiv f U M Finset.univ) (ConcreteCategory.congr_hom hl _)).trans
    (AddEquiv.apply_symm_apply _ _)

variable {U₀ U₁ : X.Opens} [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} A)] [X.IsSeparated] [M.IsQuasicoherent]

omit [X.IsSeparated] [M.IsQuasicoherent] in
variable {M} in
/-- The map on cohomology, on complexes that compute `RΓ(X, M)` and `RΓ(X, M')`. -/
theorem cohomologyIsoOfIso_hom_comp_map {M' : X.Modules} (u : M ⟶ M')
    {K K' : CochainComplex (ModuleCat.{u} A) ℤ}
    (e : DerivedCategory.Q.obj K ≅ derivedSectionsObj f M)
    (e' : DerivedCategory.Q.obj K' ≅ derivedSectionsObj f M') (ψ : K ⟶ K')
    (h : e.hom ≫ derivedSectionsObjMap u f = DerivedCategory.Q.map ψ ≫ e'.hom) (i : ℤ) :
    (cohomologyIsoOfIso f e i).hom ≫ (cohomologyFunctor f i).map u =
      HomologicalComplex.homologyMap ψ i ≫ (cohomologyIsoOfIso f e' i).hom := by
  have h1 := congrArg (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).map h
  rw [Functor.map_comp, Functor.map_comp] at h1
  have h2 := (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} A) i).inv.naturality ψ
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h1).trans ?_)
  exact (reassoc_of% h2) _ |>.symm

/-- The class of a section is that of its cycle. -/
theorem cohomologyOneEquivTwoCech_mk (h₀ : IsAffineOpen U₀) (h₁ : IsAffineOpen U₁)
    (hcov : U₀ ⊔ U₁ = ⊤) {U : Fin 2 → X.Opens} (hU' : U = ![U₀, U₁]) (hU : ⨆ i, U i = ⊤)
    (haff : ∀ i, IsAffineOpen (U i)) (hW : Finset.univ.inf U = U₀ ⊓ U₁)
    (z : (cechModuleComplex f U M).cycles 1) :
    letI := sectionsModuleOver f M
    cohomologyOneEquivTwoCech f M h₀ h₁ hcov (Submodule.Quotient.mk
      (M.res hW.ge (twoCechSection f M U ((cechModuleComplex f U M).iCycles 1 z)))) =
      (cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) 1).hom
        ((cechModuleComplex f U M).homologyπ 1 z) := by
  subst hU'
  let := sectionsModuleOver f M
  let K := FinsetComplex.complex (cechModuleSystem f ![U₀, U₁] M)
  let S := K.sc' 0 1 2
  have hg : S.g = 0 := cechModuleSystem_two_d f M _
  let ξ := K.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl
  let y := ξ.hom ((cechModuleComplex f ![U₀, U₁] M).iCycles 1 z)
  have key : (cechModuleComplex f ![U₀, U₁] M).iCycles 1 ≫ ξ.hom ≫ S.pOpcycles ≫
      (S.asIsoHomologyι hg).inv ≫ (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv ≫
        (cechModuleComplexHomologyIso f M 1).inv =
      (cechModuleComplex f ![U₀, U₁] M).homologyπ 1 := by
    rw [← cancel_mono (cechModuleComplexHomologyIso f M 1).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    refine Eq.trans ?_ (K.homologyπ_extendHomologyIso_hom ComplexShape.embeddingUpNat rfl).symm
    rw [← cancel_mono (K.homologyι 1)]
    have h1 : S.pOpcycles ≫ (S.asIsoHomologyι hg).inv ≫
        (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv ≫ K.homologyι 1 = K.pOpcycles 1 := by
      rw [HomologicalComplex.homologyIsoSc'_inv_ι]
      simp [S]
    have h2 := K.extendCyclesIso_hom_iCycles ComplexShape.embeddingUpNat (j := 1) (j' := 1) rfl
    simp only [Category.assoc]
    rw [h1, HomologicalComplex.homology_π_ι]
    exact (reassoc_of% h2.symm) _
  let τ := (S.asIsoHomologyι hg).inv ≫ (K.homologyIsoSc' 0 1 2 (by simp) (by simp)).inv ≫
    (cechModuleComplexHomologyIso f M 1).inv
  have h1 : S.moduleCatOpcyclesIso.inv (Submodule.Quotient.mk y) = S.pOpcycles y :=
    (congrArg S.moduleCatOpcyclesIso.inv
      (ConcreteCategory.congr_hom S.pOpcycles_comp_moduleCatOpcyclesIso_hom y).symm).trans
        (ConcreteCategory.congr_hom S.moduleCatOpcyclesIso.hom_inv_id _)
  refine Eq.trans ?_ (congrArg (cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) 1).hom
    ((congrArg τ h1).trans (ConcreteCategory.congr_hom key z)))
  refine congrArg (fun w => (cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) 1).hom
    (τ (S.moduleCatOpcyclesIso.inv w))) (?_ : (Submodule.Quotient.equiv _ _ _ _).symm _ = _)
  rw [LinearEquiv.symm_apply_eq]
  refine congrArg (Submodule.Quotient.mk (p := LinearMap.range (twoCechDiff f M U₀ U₁))) ?_
  have hπ := ConcreteCategory.congr_hom (ModuleCat.piIsoPi_hom_ker_subtype
    (fun s : FinsetComplex.Simplex (Fin 2) 1 ↦ (cechModuleSystem f ![U₀, U₁] M).obj s.1)
      ⟨Finset.univ, rfl⟩) y
  simp only [twoCechSection, FinsetComplex.proj, Finset.card_univ, Fintype.card_fin, ↓reduceDIte]
  exact congr(M.res _ (cechTermEquiv f _ M _ $hπ)).symm

variable {M}

section Map

variable {M' : X.Modules} [M'.IsQuasicoherent] (u : M ⟶ M')

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [X.IsSeparated] [M.IsQuasicoherent] [M'.IsQuasicoherent] in
theorem twoCechSection_cechModuleRefine {U V : Fin 2 → X.Opens} (h : ∀ i, V i ≤ U i)
    (x : (cechModuleComplex f U M).X 1) :
    twoCechSection f M' V ((cechModuleRefine u h f).f 1 x) =
      u.app _ (M.res (Finset.inf_mono_fun fun i _ ↦ h i) (twoCechSection f M U x)) := by
  let α := Functor.whiskerRight (cechRefineSystem u h) (sectionsFunctor f)
  let K := FinsetComplex.complex (cechModuleSystem f U M)
  let L := FinsetComplex.complex (cechModuleSystem f V M')
  have h1 : (cechModuleRefine u h f).f 1 ≫
      (L.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).hom ≫
        FinsetComplex.proj _ 1 Finset.univ =
      (K.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).hom ≫
        FinsetComplex.proj _ 1 Finset.univ ≫ α.app Finset.univ := by
    rw [← FinsetComplex.mapObj_proj]
    refine (congrArg (· ≫ _) (HomologicalComplex.extendMap_f (FinsetComplex.map α)
      ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl)).trans ?_
    simp only [Category.assoc]
    exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))
  exact (congrArg (cechTermEquiv f V M' Finset.univ) (ConcreteCategory.congr_hom h1 x)).trans
    (cechTermEquiv_cechRefineSystem u h f Finset.univ _)

/-- **The map `H¹(X, M) ⟶ H¹(X, M')` on Čech classes**: the affine open sets for the second may be
smaller. -/
theorem cohomologyFunctor_map_cohomologyOneEquivTwoCech {V₀ V₁ : X.Opens} (h₀ : IsAffineOpen U₀)
    (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤) (h₀' : IsAffineOpen V₀) (h₁' : IsAffineOpen V₁)
    (hcov' : V₀ ⊔ V₁ = ⊤) (hV₀ : V₀ ≤ U₀) (hV₁ : V₁ ≤ U₁) (s : Γ(M, U₀ ⊓ U₁)) :
    letI := sectionsModuleOver f M
    letI := sectionsModuleOver f M'
    (cohomologyFunctor f 1).map u
        (cohomologyOneEquivTwoCech f M h₀ h₁ hcov (Submodule.Quotient.mk s)) =
      cohomologyOneEquivTwoCech f M' h₀' h₁' hcov'
        (Submodule.Quotient.mk (u.app _ (M.res (inf_le_inf hV₀ hV₁) s))) := by
  let _ := sectionsModuleOver f M
  let _ := sectionsModuleOver f M'
  let U : Fin 2 → X.Opens := ![U₀, U₁]
  let V : Fin 2 → X.Opens := ![V₀, V₁]
  have hU : ⨆ i, U i = ⊤ := eq_top_iff.2 (hcov ▸ sup_le (le_iSup U 0) (le_iSup U 1))
  have hV : ⨆ i, V i = ⊤ := eq_top_iff.2 (hcov' ▸ sup_le (le_iSup V 0) (le_iSup V 1))
  have haff : ∀ i, IsAffineOpen (U i) := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  have haff' : ∀ i, IsAffineOpen (V i) := Fin.forall_fin_two.2 ⟨h₀', h₁'⟩
  have hUW : Finset.univ.inf U = U₀ ⊓ U₁ := by simp [Fin.univ_succ, U]
  have hVW : Finset.univ.inf V = V₀ ⊓ V₁ := by simp [Fin.univ_succ, V]
  have h : ∀ i, V i ≤ U i := Fin.forall_fin_two.2 ⟨hV₀, hV₁⟩
  obtain ⟨z, hz⟩ := exists_twoCechSection_eq f M U (M.res hUW.le s)
  let ψ := cechModuleRefine u h f
  have h1 := cohomologyOneEquivTwoCech_mk f M h₀ h₁ hcov rfl hU haff hUW z
  have h2 := cohomologyOneEquivTwoCech_mk f M' h₀' h₁' hcov' rfl hV haff' hVW
    (HomologicalComplex.cyclesMap ψ 1 z)
  have h3 := cohomologyIsoOfIso_hom_comp_map f u (derivedSectionsObjCechIso f M hU haff)
    (derivedSectionsObjCechIso f M' hV haff') ψ
    (derivedSectionsObjCechIso_hom_comp_map u h f hU haff hV haff') 1
  have h4 : (cechModuleComplex f V M').iCycles 1 (HomologicalComplex.cyclesMap ψ 1 z) =
      ψ.f 1 ((cechModuleComplex f U M).iCycles 1 z) :=
    ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i ψ 1) z
  rw [h4, twoCechSection_cechModuleRefine, hz, res_app, res_res, res_res] at h2
  rw [hz, res_res, res_self] at h1
  refine (congrArg ((cohomologyFunctor f 1).map u) h1).trans (Eq.trans ?_ h2.symm)
  exact (ConcreteCategory.congr_hom h3 _).trans (congrArg
    (cohomologyIsoOfIso f (derivedSectionsObjCechIso f M' hV haff') 1).hom
      (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality ψ 1) z))

end Map

section Pullback

variable {A' : CommRingCat.{u}} {φ : A ⟶ A'} {X' : Scheme.{u}} (f' : X' ⟶ Spec A') (g : X' ⟶ X)
  (hg : g ≫ f = f' ≫ Spec.map φ)

omit [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]
  [X.IsSeparated] [M.IsQuasicoherent] in
theorem twoCechSection_cechPullbackComplex (U : Fin 2 → X.Opens)
    (x : (cechModuleComplex f U M).X 1) :
    twoCechSection f' ((pullback g).obj M) (preimageCover g U)
        ((cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)).f 1 x) =
      pullbackSectionHom g M (inf_preimageCover g U Finset.univ).le (twoCechSection f M U x) := by
  let R := ModuleCat.restrictScalars.{u} φ.hom
  let K := FinsetComplex.complex (cechModuleSystem f U M)
  let L := FinsetComplex.complex (cechModuleSystem f' (preimageCover g U) ((pullback g).obj M))
  have h1 : (cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)).f 1 ≫
      R.map ((L.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).hom ≫
        FinsetComplex.proj _ 1 Finset.univ) =
      (K.extendXIso ComplexShape.embeddingUpNat (i := 1) (i' := 1) rfl).hom ≫
        FinsetComplex.proj _ 1 Finset.univ ≫
          (cechModulePullbackSystem g M U f f' hg).app Finset.univ := by
    rw [← cechModulePullback_f_proj, cechModuleComplexMap_cechPullbackComplex_f g M U f f' hg
      (n := 1) (k := 1) rfl, R.map_comp]
    simp only [Category.assoc]
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    rw [← R.map_comp_assoc, Iso.inv_hom_id, R.map_id, Category.id_comp]
  exact (congrArg (cechTermEquiv f' (preimageCover g U) ((pullback g).obj M) Finset.univ)
    (ConcreteCategory.congr_hom h1 x)).trans (cechTermEquiv_pullback g M U f f' hg Finset.univ _)

variable [HasDerivedCategory.{w₁} X'.Modules]
  [HasDerivedCategory.{w₂} (ModuleCat.{u} A')] [X'.IsSeparated]
  [((pullback g).obj M).IsQuasicoherent]

/-- **The pull back of Čech classes** is that of the sections. -/
theorem cohomologyPullback_cohomologyOneEquivTwoCech (h₀ : IsAffineOpen U₀)
    (h₁ : IsAffineOpen U₁) (hcov : U₀ ⊔ U₁ = ⊤) (h₀' : IsAffineOpen (g ⁻¹ᵁ U₀))
    (h₁' : IsAffineOpen (g ⁻¹ᵁ U₁)) (hcov' : g ⁻¹ᵁ U₀ ⊔ g ⁻¹ᵁ U₁ = ⊤) (s : Γ(M, U₀ ⊓ U₁)) :
    letI := sectionsModuleOver f M
    letI := sectionsModuleOver f' ((pullback g).obj M)
    cohomologyPullback f f' g hg M 1
        (cohomologyOneEquivTwoCech f M h₀ h₁ hcov (Submodule.Quotient.mk s)) =
      cohomologyOneEquivTwoCech f' ((pullback g).obj M) h₀' h₁' hcov'
        (Submodule.Quotient.mk (pullbackSectionHom g M le_rfl s)) := by
  let _ := sectionsModuleOver f M
  let _ := sectionsModuleOver f' ((pullback g).obj M)
  let U : Fin 2 → X.Opens := ![U₀, U₁]
  have hU : ⨆ i, U i = ⊤ := eq_top_iff.2 (hcov ▸ sup_le (le_iSup U 0) (le_iSup U 1))
  have haff : ∀ i, IsAffineOpen (U i) := Fin.forall_fin_two.2 ⟨h₀, h₁⟩
  have hUW : Finset.univ.inf U = U₀ ⊓ U₁ := by simp [Fin.univ_succ, U]
  let V : Fin 2 → X'.Opens := preimageCover g U
  have hV : V = ![g ⁻¹ᵁ U₀, g ⁻¹ᵁ U₁] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  have hV' : ⨆ i, V i = ⊤ := eq_top_iff.2 (hcov' ▸ sup_le (le_iSup V 0) (le_iSup V 1))
  have haff' : ∀ i, IsAffineOpen (V i) := Fin.forall_fin_two.2 ⟨h₀', h₁'⟩
  have hVW : Finset.univ.inf V = g ⁻¹ᵁ U₀ ⊓ g ⁻¹ᵁ U₁ :=
    (inf_preimageCover g U Finset.univ).trans (congrArg (g ⁻¹ᵁ ·) hUW)
  obtain ⟨z, hz⟩ := exists_twoCechSection_eq f M U (M.res hUW.le s)
  let ψ := cechModuleComplexMap f f' g hg (cechPullbackComplex g M U)
  let K' := cechModuleComplex f' V ((pullback g).obj M)
  obtain ⟨w, hw⟩ := exists_iCycles_eq f' ((pullback g).obj M) V
    (ψ.f 1 ((cechModuleComplex f U M).iCycles 1 z))
  have h1 := cohomologyOneEquivTwoCech_mk f M h₀ h₁ hcov rfl hU haff hUW z
  have h2 := cohomologyOneEquivTwoCech_mk f' ((pullback g).obj M) h₀' h₁' hcov' hV hV' haff' hVW w
  have h3 := cohomologyIsoOfIso_hom_comp_cohomologyPullback f f' g hg
    (derivedSectionsObjCechIso f M hU haff) (derivedSectionsObjCechIso f' _ hV' haff') ψ
    (derivedSectionsObjCechIso_hom_comp_pullbackSectionsHom f f' g hg hU haff hV' haff') 1
  rw [hw, twoCechSection_cechPullbackComplex, hz, res_pullbackSection, pullbackSection_res] at h2
  rw [hz, res_res, res_self] at h1
  have h5 : (cohomologyPullback f f' g hg M 1)
      ((cohomologyIsoOfIso f (derivedSectionsObjCechIso f M hU haff) 1).hom
        ((cechModuleComplex f U M).homologyπ 1 z)) =
      (cohomologyIsoOfIso f' (derivedSectionsObjCechIso f' _ hV' haff') 1).hom
        (K'.homologyπ 1 w) := by
    refine (ConcreteCategory.congr_hom h3 ((cechModuleComplex f U M).homologyπ 1 z)).trans ?_
    exact HomologicalComplex.homologyMap_comp_restrictScalars_homologyπ φ.hom ψ 1 z w hw _
  rw [h1]
  exact h5.trans h2.symm

end Pullback

end AlgebraicGeometry.Scheme.Modules
