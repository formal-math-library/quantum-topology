import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackTilde

/-!
# Pullback of quasi-coherent modules on affine opens

For `g : X ⟶ Y`, a quasi-coherent `M` on `Y` and affine opens `V ≤ g⁻¹ U`, the sections of
`g^* M` over `V` are the base change of the sections of `M` over `U`, along pullback of sections.
In particular `g^* M` is quasi-coherent.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- A module isomorphic to a quasi-coherent one is quasi-coherent. -/
lemma isQuasicoherent_of_iso {M N : X.Modules} (e : M ≅ N) [M.IsQuasicoherent] :
    N.IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso e ‹_›

/-- Pullback along an open immersion preserves quasi-coherence. -/
lemma isQuasicoherent_pullback_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)
    [M.IsQuasicoherent] : ((pullback f).obj M).IsQuasicoherent :=
  isQuasicoherent_of_iso ((restrictFunctorIsoPullback f).app M)

/-- Pulled back global sections along a map of affine schemes are a base change. -/
lemma isBaseChangeMap_pullbackSection_specMap {R S : CommRingCat.{u}} (φ : R ⟶ S)
    (M : (Spec R).Modules) [M.IsQuasicoherent] :
    φ.hom.IsBaseChangeMap (pullbackSectionHom (Spec.map φ) M (U := ⊤) (V := ⊤) le_rfl) := by
  let M₁ := (modulesSpecToSheaf.obj M).presheaf.obj (op ⊤)
  let L := (pullback (Spec.map φ)).map M.fromTildeΓ
  have : IsIso M.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent M
  have : IsIso L := Functor.map_isIso _ _
  have hbij := ConcreteCategory.bijective_of_isIso (L.app ⊤)
  refine (isBaseChangeMap_pullbackTildeUnit φ M₁).of_addEquiv (RingEquiv.refl R) (RingEquiv.refl S)
    (fun _ ↦ rfl) (AddEquiv.refl _) (AddEquiv.ofBijective (L.app ⊤).hom hbij) (fun _ _ ↦ rfl)
    (fun s y ↦ Hom.app_smul L _ y) (fun x ↦ ?_)
  have hx : M.fromTildeΓ.app ⊤ ((tilde.toOpen M₁ ⊤) x) = x :=
    (congr($(M.toOpen_fromTildeΓ_app ⊤) x)).trans
      (ConcreteCategory.congr_hom ((modulesSpecToSheaf.obj M).obj.map_id (op ⊤)) x)
  refine Eq.trans (congrArg (pullbackSectionHom (Spec.map φ) M (U := ⊤) (V := ⊤) le_rfl) hx.symm) ?_
  exact (pullbackSection_naturality M.fromTildeΓ (f := Spec.map φ) (U := ⊤) (V := ⊤) le_rfl _).symm

/-- Pullback of sections along the affine chart of an open, with its action of functions. -/
lemma pullbackSection_fromSpec_smul {U : Y.Opens} (hU : IsAffineOpen U) (M : Y.Modules)
    (h : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U) (r : Γ(Y, U)) (x : Γ(M, U)) :
    pullbackSectionHom hU.fromSpec M h (r • x) = r • pullbackSectionHom hU.fromSpec M h x := by
  have e : hU.fromSpec.appLE U ⊤ h =
      (Scheme.ΓSpecIso Γ(Y, U)).inv ≫ (Spec Γ(Y, U)).presheaf.map (⊤ : (Spec Γ(Y, U)).Opens).leTop.op := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self]
    simp only [Category.assoc, ← Functor.map_comp]
    rfl
  rw [pullbackSection_smul, smul_Spec_def]
  exact congrArg (· • pullbackSectionHom hU.fromSpec M h x) (ConcreteCategory.congr_hom e r)

/-- Pulling back twice is pulling back along the composite, for modules and for sections. -/
lemma exists_pullback_iso_of_comp {S T : Scheme.{u}} {f : S ⟶ T} {j : T ⟶ Y} {l : S ⟶ Y}
    (h : f ≫ j = l) (M : Y.Modules) :
    ∃ α : (pullback f).obj ((pullback j).obj M) ≅ (pullback l).obj M,
      ∀ {U : Y.Opens} {U₁ : T.Opens} {V : S.Opens} (h₁ : U₁ ≤ j ⁻¹ᵁ U) (h₂ : V ≤ f ⁻¹ᵁ U₁)
        (h₃ : V ≤ l ⁻¹ᵁ U) (x : Γ(M, U)),
        α.hom.app V (pullbackSectionHom f _ h₂ (pullbackSectionHom j M h₁ x)) =
          pullbackSectionHom l M h₃ x := by
  subst h
  exact ⟨(pullbackComp f j).app M, fun h₁ h₂ _ x => pullbackComp_hom_pullbackSection f j M h₁ h₂ x⟩

/-- Pullbacks along the two ways round a commutative square agree, for modules and for sections. -/
lemma exists_pullback_iso_of_square {S T : Scheme.{u}} {f : S ⟶ T} {j : T ⟶ Y} {i : S ⟶ X}
    {g : X ⟶ Y} (h : f ≫ j = i ≫ g) (M : Y.Modules) :
    ∃ α : (pullback f).obj ((pullback j).obj M) ≅ (pullback i).obj ((pullback g).obj M),
      ∀ {U : Y.Opens} {U₁ : T.Opens} {V₁ : X.Opens} {V : S.Opens} (h₁ : U₁ ≤ j ⁻¹ᵁ U)
        (h₂ : V ≤ f ⁻¹ᵁ U₁) (h₃ : V₁ ≤ g ⁻¹ᵁ U) (h₄ : V ≤ i ⁻¹ᵁ V₁) (x : Γ(M, U)),
        α.hom.app V (pullbackSectionHom f _ h₂ (pullbackSectionHom j M h₁ x)) =
          pullbackSectionHom i _ h₄ (pullbackSectionHom g M h₃ x) := by
  obtain ⟨P, hP⟩ := exists_pullback_iso_of_comp h M
  obtain ⟨Q, hQ⟩ := exists_pullback_iso_of_comp (rfl : i ≫ g = i ≫ g) M
  refine ⟨P ≪≫ Q.symm, fun {U U₁ V₁ V} h₁ h₂ h₃ h₄ x => ?_⟩
  have hl : V ≤ (i ≫ g) ⁻¹ᵁ U := h₄.trans (i.preimage_mono h₃)
  rw [Iso.trans_hom, Hom.comp_app, CategoryTheory.comp_apply, hP h₁ h₂ hl, ← hQ h₃ h₄ hl,
    ← CategoryTheory.comp_apply, ← Hom.comp_app, Iso.symm_hom, Iso.hom_inv_id]
  rfl

/-- The sections of a pullback over affine opens are the base change of the sections. -/
theorem isBaseChangeMap_pullbackSection (g : X ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent]
    {U : Y.Opens} {V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ g ⁻¹ᵁ U) :
    (g.appLE U V h).hom.IsBaseChangeMap (pullbackSectionHom g M h) := by
  have hjU : hU.fromSpec ''ᵁ ⊤ = U := by simp
  have hjV : hV.fromSpec ''ᵁ ⊤ = V := by simp
  have hU₁ : ⊤ ≤ hU.fromSpec ⁻¹ᵁ U := hU.fromSpec_preimage_self.ge
  have hV₁ : ⊤ ≤ hV.fromSpec ⁻¹ᵁ V := hV.fromSpec_preimage_self.ge
  have hsq : Spec.map (g.appLE U V h) ≫ hU.fromSpec = hV.fromSpec ≫ g :=
    hU.SpecMap_appLE_fromSpec g hV h
  let M₀ := (pullback hU.fromSpec).obj M
  have : M₀.IsQuasicoherent := isQuasicoherent_pullback_of_isOpenImmersion hU.fromSpec M
  let e₁ : Γ(M, U) ≃+ Γ(M₀, ⊤) := AddEquiv.ofBijective _
    (bijective_pullbackSection_of_isOpenImmersion hU.fromSpec M hU₁ hjU)
  let e₂ : Γ((pullback g).obj M, V) ≃+
      Γ((pullback hV.fromSpec).obj ((pullback g).obj M), ⊤) := AddEquiv.ofBijective _
    (bijective_pullbackSection_of_isOpenImmersion hV.fromSpec _ hV₁ hjV)
  obtain ⟨α, hα⟩ := exists_pullback_iso_of_square hsq M
  let e₃ : Γ((pullback (Spec.map (g.appLE U V h))).obj M₀, ⊤) ≃+
      Γ((pullback hV.fromSpec).obj ((pullback g).obj M), ⊤) :=
    AddEquiv.ofBijective (α.hom.app ⊤).hom (ConcreteCategory.bijective_of_isIso (α.hom.app ⊤))
  refine (isBaseChangeMap_pullbackSection_specMap (g.appLE U V h) M₀).of_addEquiv
    (RingEquiv.refl _) (RingEquiv.refl _) (fun _ ↦ rfl) e₁.symm (e₃.trans e₂.symm)
    (fun r x ↦ e₁.injective ?_) (fun s y ↦ e₂.injective ?_) (fun x ↦ e₂.injective ?_)
  · rw [e₁.apply_symm_apply]
    exact (pullbackSection_fromSpec_smul hU M hU₁ r (e₁.symm x)).trans
      (congrArg (r • ·) (e₁.apply_symm_apply x)) |>.symm
  · rw [AddEquiv.trans_apply, AddEquiv.trans_apply, e₂.apply_symm_apply]
    exact (Hom.app_smul α.hom _ y).trans ((pullbackSection_fromSpec_smul hV _ hV₁ s
      (e₂.symm (e₃ y))).trans (congrArg (s • ·) (e₂.apply_symm_apply (e₃ y)))).symm
  · rw [AddEquiv.trans_apply, e₂.apply_symm_apply]
    obtain ⟨y, rfl⟩ := e₁.surjective x
    rw [e₁.symm_apply_apply]
    exact (hα hU₁ le_rfl h hV₁ y).symm

/-- Pullback preserves quasi-coherence. -/
theorem isQuasicoherent_pullback_obj (g : X ⟶ Y) (M : Y.Modules) [M.IsQuasicoherent] :
    ((pullback g).obj M).IsQuasicoherent := by
  have hW (x : X) : ∃ W : X.Opens, x ∈ W ∧ IsAffineOpen W ∧
      ∃ U : Y.Opens, IsAffineOpen U ∧ W ≤ g ⁻¹ᵁ U := by
    obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g x)) isOpen_univ
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hle⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (g ⁻¹ᵁ U : Set X) from hxU)
        (g ⁻¹ᵁ U).isOpen
    exact ⟨W, hxW, hW, U, hU, hle⟩
  choose W hxW hW U hU hWU using hW
  suffices h : ∀ x, (((pullback g).obj M).restrict (hW x).fromSpec).IsQuasicoherent from
    @isQuasicoherent_of_affineOpens X ((pullback g).obj M) _ W hW
      (top_le_iff.1 fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxW x⟩) h
  intro x
  have hsq : Spec.map (g.appLE (U x) (W x) (hWU x)) ≫ (hU x).fromSpec = (hW x).fromSpec ≫ g :=
    (hU x).SpecMap_appLE_fromSpec g (hW x) (hWU x)
  let M₀ := (pullback (hU x).fromSpec).obj M
  have : M₀.IsQuasicoherent := isQuasicoherent_pullback_of_isOpenImmersion (hU x).fromSpec M
  have : IsIso M₀.fromTildeΓ := isIso_fromTildeΓ_of_isQuasicoherent M₀
  let φ := g.appLE (U x) (W x) (hWU x)
  let adjA := (tilde.adjunction (R := Γ(Y, U x))).comp (pullbackPushforwardAdjunction (Spec.map φ))
  let adjB := (ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := Γ(X, W x)))
  let L := (conjugateIsoEquiv adjA adjB).symm (pushforwardCompΓIso φ)
  have : ((ModuleCat.extendScalars φ.hom ⋙ tilde.functor _).obj
      ((modulesSpecToSheaf.obj M₀).presheaf.obj (op ⊤))).IsQuasicoherent :=
    inferInstanceAs ((tilde.functor _).obj ((ModuleCat.extendScalars φ.hom).obj
      ((modulesSpecToSheaf.obj M₀).presheaf.obj (op ⊤)))).IsQuasicoherent
  exact isQuasicoherent_of_iso (L.app ((modulesSpecToSheaf.obj M₀).presheaf.obj (op ⊤)) ≪≫
    (pullback (Spec.map φ)).mapIso (asIso M₀.fromTildeΓ) ≪≫
    (pullbackComp _ _).app M ≪≫ (pullbackCongr hsq).app M ≪≫ ((pullbackComp _ _).app M).symm ≪≫
    ((restrictFunctorIsoPullback (hW x).fromSpec).app _).symm)

end AlgebraicGeometry.Scheme.Modules
