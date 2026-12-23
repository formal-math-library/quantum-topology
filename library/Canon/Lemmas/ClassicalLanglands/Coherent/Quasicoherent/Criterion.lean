import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Localization

/-!
# A sectionwise criterion for quasi-coherence

A module is quasi-coherent once it is localizing on the members of an affine open cover, or once
its restrictions to the members of an affine open cover are quasi-coherent.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (M : X.Modules)

/-- A module on a spectrum is quasi-coherent if, up to powers of `f`, sections over the basic open
set `D` of `f` extend to the whole set `T` and sections over `T` that vanish on `D` are zero. -/
theorem isQuasicoherent_of_pow_smul {R : CommRingCat.{u}} (N : (Spec R).Modules)
    (h : ∀ (f : R) (D T : (Spec R).Opens) (i : D ≤ T), D = PrimeSpectrum.basicOpen f → T = ⊤ →
      (∀ x : Γ(N, D), ∃ (n : ℕ) (y : Γ(N, T)), f ^ n • x = N.res i y) ∧
        ∀ x : Γ(N, T), N.res i x = 0 → ∃ n : ℕ, f ^ n • x = 0) :
    N.IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ, isIso_fromTildeΓ_iff_isLocalizing]
  exact fun f ↦ IsLocalizedModule.Away.mk_of_addCommGroup
    (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen f le_rfl)
    (h f _ ⊤ le_top rfl rfl).1 (h f _ ⊤ le_top rfl rfl).2

variable {M} in
/-- A module localizing on an affine open `U` is quasi-coherent on `Spec Γ(X, U)`. -/
theorem IsLocalizingOn.isQuasicoherent_restrict_fromSpec {U : X.Opens} (hU : IsAffineOpen U)
    (h : M.IsLocalizingOn U) : (M.restrict hU.fromSpec).IsQuasicoherent := by
  refine isQuasicoherent_of_pow_smul _ fun f D T i hf hT ↦ ?_
  let N := M.restrict hU.fromSpec
  let e (V : (Spec Γ(X, U)).Opens) := M.restrictAppIso hU.fromSpec V
  have hD : hU.fromSpec ''ᵁ D = X.basicOpen f := hf ▸ hU.fromSpec_image_basicOpen f
  have htop : hU.fromSpec ''ᵁ T = U := by simp [hT]
  have hsmul (V : (Spec Γ(X, U)).Opens) (r : Γ(X, U)) (h : hU.fromSpec ''ᵁ V ≤ U) (x : Γ(N, V)) :
      (e V).hom (r • x) = X.presheaf.map (homOfLE h).op r • (e V).hom x :=
    restrictAppIso_hom_smul_fromSpec hU V r h x
  have hρ (x : Γ(N, T)) : (e D).hom (N.res i x) =
      M.res (Scheme.Hom.image_mono _ i) ((e T).hom x) :=
    map_restrictAppIso_hom_apply _ _ _ _
  refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨n, t, ht⟩ := h.exists_lift f (M.res hD.ge ((e D).hom x))
    refine ⟨n, (e T).inv (M.res htop.le t), ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (e D).hom).injective
    have h₁ := congr(M.res hD.le $ht)
    rw [res_res, res_smul, res_res, res_self] at h₁
    rw [hsmul D _ (hD.le.trans (X.basicOpen_le f)), hρ, Iso.inv_hom_id_apply, res_res, h₁]
    simp only [← map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      homOfLE_comp]
  · have h₀ := congr((e D).hom $hx)
    rw [hρ, map_zero] at h₀
    obtain ⟨n, hn⟩ := h.exists_torsion f (M.res htop.ge ((e T).hom x)) <| by
      apply res_injective_of_le hD.le hD.ge
      rw [res_res, res_res, h₀]
      simp [res]
    refine ⟨n, (ConcreteCategory.bijective_of_isIso (e T).hom).injective ?_⟩
    have h₁ := congr(M.res htop.le $hn)
    rw [res_smul, res_res, res_self] at h₁
    rw [map_zero, hsmul T _ htop.le, h₁]
    simp [res]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A presentation on the spectrum of an affine open gives one on the open, finite if it is. -/
theorem exists_presentation_over {U : X.Opens} (hU : IsAffineOpen U)
    (P₀ : (M.restrict hU.fromSpec).Presentation) :
    ∃ P : SheafOfModules.Presentation (SheafOfModules.over M U), P₀.IsFinite → P.IsFinite := by
  let i : (restrictFunctor hU.isoSpec.hom).obj (M.restrict hU.fromSpec) ≅ M.restrict U.ι :=
    ((restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app M).symm ≪≫
      (restrictFunctorCongr hU.isoSpec_hom_fromSpec).app M
  let P : (M.restrict U.ι).Presentation :=
    (presentationRestrict hU.isoSpec.hom P₀).ofIsIso.{u, u, u} i.hom
  let e := overEquiv U
  have : PreservesColimitsOfSize.{u, u} e.inverse := inferInstance
  let η : SheafOfModules.unit (X.ringCatSheaf.over U) ≅
      e.inverse.obj (SheafOfModules.unit U.toScheme.ringCatSheaf) :=
    e.unitIso.app ((SheafOfModules.unit X.ringCatSheaf).over U) ≪≫ e.inverse.mapIso
      ((overFunctorEquiv U).app _ ≪≫ restrictUnitIso U.ι)
  refine ⟨(P.map e.inverse η).ofIsIso.{u, u, u}
    (e.inverse.map ((overFunctorEquiv U).app M).inv ≫ (e.unitIso.app _).inv), fun h ↦ ?_⟩
  have : (P.map e.inverse η).IsFinite :=
    { isFiniteType_generators := ⟨inferInstanceAs (Finite P₀.generators.I)⟩
      isFiniteType_relations := ⟨inferInstanceAs (Finite P₀.relations.I)⟩ }
  infer_instance

/-- An isomorphism of modules on a scheme is one of sheaves of modules. -/
theorem isIso_sheafOfModules {N : X.Modules} (f : M ⟶ N) [IsIso f] :
    IsIso (C := SheafOfModules X.ringCatSheaf) f :=
  inferInstanceAs (IsIso f)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A quasi-coherent module on an affine scheme has a presentation. -/
theorem nonempty_presentation_spec {R : CommRingCat.{u}} (G : (Spec R).Modules)
    [G.IsQuasicoherent] : Nonempty G.Presentation := by
  have : IsIso G.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent G
  have := isIso_sheafOfModules _ G.fromTildeΓ
  exact ⟨(presentationTilde ((modulesSpecToSheaf.obj G).presheaf.obj (.op ⊤)) .univ (by simp) _
    (Submodule.span_eq _)).ofIsIso.{u, u, u} G.fromTildeΓ⟩

/-- A module whose restriction to an affine open has a presentation on it. -/
theorem nonempty_presentation_over {U : X.Opens} (hU : IsAffineOpen U)
    [(M.restrict hU.fromSpec).IsQuasicoherent] :
    Nonempty (SheafOfModules.Presentation (SheafOfModules.over M U)) := by
  obtain ⟨P⟩ := nonempty_presentation_spec (M.restrict hU.fromSpec)
  exact ⟨(exists_presentation_over M hU P).choose⟩

/-- Quasi-coherence is local on affine opens. -/
theorem isQuasicoherent_of_affineOpens {ι : Type u} (U : ι → X.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (hcov : ⨆ i, U i = ⊤) [∀ i, (M.restrict (hU i).fromSpec).IsQuasicoherent] :
    M.IsQuasicoherent :=
  SheafOfModules.QuasicoherentData.isQuasicoherent (M := M)
    { I := ι
      X := U
      coversTop := (Opens.coversTop_iff X U).mpr hcov
      presentation := fun i ↦ (nonempty_presentation_over M (hU i)).some }

/-- A module localizing on the members of an affine open cover is quasi-coherent. -/
theorem isQuasicoherent_of_isLocalizingOn {ι : Type u} (U : ι → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (hcov : ⨆ i, U i = ⊤) (h : ∀ i, M.IsLocalizingOn (U i)) :
    M.IsQuasicoherent :=
  have (i : ι) := (h i).isQuasicoherent_restrict_fromSpec (hU i)
  isQuasicoherent_of_affineOpens M U hU hcov

/-- Quasi-coherent modules are those localizing on all affine open sets. -/
theorem isQuasicoherent_iff_forall_isLocalizingOn :
    M.IsQuasicoherent ↔ ∀ U : X.Opens, IsAffineOpen U → M.IsLocalizingOn U :=
  ⟨fun _ _ hU ↦ isLocalizingOn_of_isAffineOpen hU, fun h ↦
    isQuasicoherent_of_isLocalizingOn M (fun U : X.affineOpens ↦ U.1) (fun U ↦ U.2)
      (iSup_affineOpens_eq_top X) fun U ↦ h U U.2⟩

end AlgebraicGeometry.Scheme.Modules
