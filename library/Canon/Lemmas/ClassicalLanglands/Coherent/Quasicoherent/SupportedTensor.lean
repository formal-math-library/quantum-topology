import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Coproduct
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ProjectionFormula
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.SupportedBaseChange

/-!
# Tensor products, coproducts and the projection formula for supported modules

For an open `D` with affine inclusion, a quasi-coherent module is supported in `D` if its sections
do not change by intersection with `D`. Such modules are stable under tensor products with
quasi-coherent modules and under coproducts. If `D` is moreover affine over the base of `f`, the
direct image commutes with their coproducts and the projection formula holds for them.

## Main results

* `Scheme.Modules.bijective_res_tensorObj_of_supported`, `bijective_res_sigma_of_supported`
* `Scheme.Modules.isIso_projectionFormulaHom_of_supported`
* `Scheme.Modules.preservesColimit_pushforward_of_supported`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} {D : X.Opens}

/-- A supported module is the extension of its restriction. -/
lemma isIso_extendUnit_of_restrict_bijective {M : X.Modules}
    (hM : ∀ W : X.Opens, Function.Bijective (M.res (inf_le_left : W ⊓ D ≤ W))) :
    IsIso (extendUnit D M) := by
  have hb (W : X.Opens) : Function.Bijective ((extendUnit D M).app W) := by
    have he : M.res (le_of_eq (inf_comm D W)) ∘ M.res (inf_le_left : W ⊓ D ≤ W) =
        extendEquiv D M W ∘ (extendUnit D M).app W :=
      funext fun x ↦ (res_res _ _ _).trans (extendEquiv_unit x).symm
    have hb : Function.Bijective (M.res (le_of_eq (inf_comm D W))) :=
      ⟨res_injective_of_le (le_of_eq (inf_comm D W)) (le_of_eq (inf_comm W D)),
        fun y ↦ ⟨M.res (le_of_eq (inf_comm W D)) y, (res_res _ _ _).trans (res_self y)⟩⟩
    have := hb.comp (hM W)
    rw [he] at this
    exact (Function.Bijective.of_comp_iff' (extendEquiv D M W).bijective _).1 this
  exact isIso_of_bijective_app_affine _ (fun _ ↦ True)
    (fun _ U hx ↦ ⟨U, trivial, hx, le_rfl⟩) fun U _ ↦ hb U

/-- A module whose unit to the extension from `D` is invertible is supported in `D`. -/
lemma bijective_res_of_isIso_extendUnit {M : X.Modules} [IsIso (extendUnit D M)] (W : X.Opens) :
    Function.Bijective (M.res (inf_le_left : W ⊓ D ≤ W)) :=
  bijective_res_of_iso_pushforward (asIso (extendUnit D M)) W

/-- A tensor product with a supported module is supported. -/
theorem bijective_res_tensorObj_of_supported [IsAffineHom D.ι] (T M : X.Modules)
    [T.IsQuasicoherent] [M.IsQuasicoherent]
    (hM : ∀ W : X.Opens, Function.Bijective (M.res (inf_le_left : W ⊓ D ≤ W))) (W : X.Opens) :
    Function.Bijective ((tensorObj T M).res (inf_le_left : W ⊓ D ≤ W)) :=
  have := isIso_extendUnit_of_restrict_bijective hM
  have := isQuasicoherent_pullback_obj D.ι M
  have : (M.restrict D.ι).IsQuasicoherent :=
    isQuasicoherent_of_iso ((restrictFunctorIsoPullback D.ι).app M).symm
  have := isIso_projectionFormulaHom D.ι T (M.restrict D.ι)
  bijective_res_of_iso_pushforward (((tensorFunctor X).obj T).mapIso (asIso (extendUnit D M)) ≪≫
    asIso (projectionFormulaHom D.ι T (M.restrict D.ι))) W

/-- The inclusion of an open with affine inclusion meets affine opens in affine opens. -/
lemma isAffineOpen_inf_of_isAffineHom_ι [IsAffineHom D.ι] {W : X.Opens} (hW : IsAffineOpen W) :
    IsAffineOpen (W ⊓ D) := by
  have h := hW.preimage D.ι
  rwa [← Scheme.Hom.isAffineOpen_iff_of_isOpenImmersion D.ι, image_preimage_ι, inf_comm] at h

variable {J : Type} {M : J → X.Modules} [∀ j, (M j).IsQuasicoherent]

/-- Over affine opens restriction of a coproduct is bijective if it is on each summand. -/
lemma bijective_res_sigma {V W : X.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : V ≤ W)
    (hM : ∀ j, Function.Bijective ((M j).res h)) : Function.Bijective ((∐ M).res h) := by
  have := preservesColimit_moduleSections M hW
  have := preservesColimit_moduleSections M hV
  let F₁ := openModuleSections W ⋙ forget₂ (ModuleCat.{u} Γ(X, W)) Ab
  let F₂ := openModuleSections V ⋙ forget₂ (ModuleCat.{u} Γ(X, V)) Ab
  let τ : F₁ ⟶ F₂ :=
    { app := fun N ↦ N.presheaf.map (homOfLE h).op
      naturality := fun _ _ φ ↦ (φ.mapPresheaf.naturality (homOfLE h).op).symm }
  have : ∀ j, IsIso (τ.app (M j)) := fun j ↦ (ConcreteCategory.isIso_iff_bijective _).2 (hM j)
  let h₁ := isColimitOfHasCoproductOfPreservesColimit F₁ M
  let h₂ := isColimitOfHasCoproductOfPreservesColimit F₂ M
  have : IsIso (τ.app (∐ M)) := by
    refine ⟨Cofan.IsColimit.desc h₂ (fun j ↦ inv (τ.app (M j)) ≫ F₁.map (Sigma.ι M j)),
      Cofan.IsColimit.hom_ext h₁ _ _ fun j ↦ ?_, Cofan.IsColimit.hom_ext h₂ _ _ fun j ↦ ?_⟩
    · change F₁.map (Sigma.ι M j) ≫ τ.app (∐ M) ≫ _ = F₁.map (Sigma.ι M j) ≫ 𝟙 _
      rw [reassoc_of% (τ.naturality (Sigma.ι M j))]
      erw [Cofan.IsColimit.fac h₂]
      rw [IsIso.hom_inv_id_assoc, Category.comp_id]
    · erw [Cofan.IsColimit.fac_assoc h₂, Category.comp_id]
      rw [Category.assoc, τ.naturality, IsIso.inv_hom_id_assoc]
      rfl
  exact (ConcreteCategory.isIso_iff_bijective _).1 this

/-- A coproduct of supported modules is supported. -/
theorem bijective_res_sigma_of_supported [IsAffineHom D.ι]
    (hM : ∀ j, ∀ W : X.Opens, Function.Bijective ((M j).res (inf_le_left : W ⊓ D ≤ W)))
    (W : X.Opens) : Function.Bijective ((∐ M).res (inf_le_left : W ⊓ D ≤ W)) := by
  have : IsIso (extendUnit D (∐ M)) := by
    refine isIso_of_bijective_app_affine _ IsAffineOpen
      (fun x U hx ↦ exists_isAffineOpen_mem_and_subset hx |>.imp fun V ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩)
      fun V hV ↦ ?_
    have hb := bijective_res_sigma (isAffineOpen_inf_of_isAffineHom_ι hV) hV inf_le_left
      fun j ↦ hM j V
    have hc : Function.Bijective ((∐ M).res (le_of_eq (inf_comm D V))) :=
      ⟨res_injective_of_le (le_of_eq (inf_comm D V)) (le_of_eq (inf_comm V D)),
        fun y ↦ ⟨(∐ M).res (le_of_eq (inf_comm V D)) y, (res_res _ _ _).trans (res_self y)⟩⟩
    have he : (∐ M).res (le_of_eq (inf_comm D V)) ∘ (∐ M).res (inf_le_left : V ⊓ D ≤ V) =
        extendEquiv D (∐ M) V ∘ (extendUnit D (∐ M)).app V :=
      funext fun x ↦ (res_res _ _ _).trans (extendEquiv_unit x).symm
    have := hc.comp hb
    rw [he] at this
    exact (Function.Bijective.of_comp_iff' (extendEquiv D (∐ M) V).bijective _).1 this
  exact bijective_res_of_isIso_extendUnit W

variable (f : X ⟶ Y)

/-- Direct image commutes with coproducts of modules supported in an open affine over the base. -/
theorem preservesColimit_pushforward_of_supported [IsAffineHom D.ι] [QuasiCompact f]
    [QuasiSeparated f] (hD : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ f ⁻¹ᵁ W))
    (hM : ∀ j, ∀ W : X.Opens, Function.Bijective ((M j).res (inf_le_left : W ⊓ D ≤ W))) :
    PreservesColimit (Discrete.functor M) (pushforward f) := by
  have hq : ∀ j, ((pushforward f).obj (M j)).IsQuasicoherent := fun j ↦
    isQuasicoherent_pushforward_obj f
  have : IsIso (sigmaComparison (pushforward f) M) := by
    refine isIso_of_bijective_app_affine _ IsAffineOpen
      (fun x U hx ↦ exists_isAffineOpen_mem_and_subset hx |>.imp fun V ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩)
      fun W hW ↦ ?_
    let E : Y.Modules ⥤ Ab := openModuleSections W ⋙ forget₂ (ModuleCat.{u} Γ(Y, W)) Ab
    let V : X.Opens := f ⁻¹ᵁ W ⊓ D
    have hV : IsAffineOpen V := by
      simpa [V, inf_comm] using hD W hW
    let F : X.Modules ⥤ Ab := openModuleSections V ⋙ forget₂ (ModuleCat.{u} Γ(X, V)) Ab
    let τ : pushforward f ⋙ E ⟶ F :=
      { app := fun N ↦ N.presheaf.map (homOfLE (inf_le_left : V ≤ f ⁻¹ᵁ W)).op
        naturality := fun _ _ φ ↦
          (φ.mapPresheaf.naturality (homOfLE (inf_le_left : V ≤ f ⁻¹ᵁ W)).op).symm }
    have := preservesColimit_moduleSections (fun j ↦ (pushforward f).obj (M j)) hW
    have := preservesColimit_moduleSections M hV
    have : ∀ j, IsIso (τ.app (M j)) := fun j ↦
      (ConcreteCategory.isIso_iff_bijective _).2 (hM j _)
    have : IsIso (τ.app (∐ M)) :=
      (ConcreteCategory.isIso_iff_bijective _).2 (bijective_res_sigma_of_supported hM _)
    let h₁ := isColimitOfHasCoproductOfPreservesColimit E fun j ↦ (pushforward f).obj (M j)
    let h₂ := isColimitOfHasCoproductOfPreservesColimit F M
    let g : F.obj (∐ M) ⟶ E.obj (∐ fun j ↦ (pushforward f).obj (M j)) :=
      Cofan.IsColimit.desc h₂ fun j ↦ inv (τ.app (M j)) ≫ E.map (Sigma.ι (fun j ↦ (pushforward f).obj (M j)) j)
    have hg₁ : E.map (sigmaComparison (pushforward f) M) ≫ τ.app (∐ M) ≫ g = 𝟙 _ := by
      refine Cofan.IsColimit.hom_ext h₁ _ _ fun j ↦ ?_
      change E.map (Sigma.ι _ j) ≫ _ = E.map (Sigma.ι _ j) ≫ 𝟙 _
      rw [Category.comp_id, ← E.map_comp_assoc, ι_comp_sigmaComparison]
      erw [reassoc_of% (τ.naturality (Sigma.ι M j))]
      erw [Cofan.IsColimit.fac h₂]
      rw [IsIso.hom_inv_id_assoc]
    have hg₂ : g ≫ E.map (sigmaComparison (pushforward f) M) ≫ τ.app (∐ M) = 𝟙 _ := by
      refine Cofan.IsColimit.hom_ext h₂ _ _ fun j ↦ ?_
      erw [Cofan.IsColimit.fac_assoc h₂, Category.comp_id]
      rw [Category.assoc, ← E.map_comp_assoc, ι_comp_sigmaComparison]
      erw [τ.naturality (Sigma.ι M j)]
      rw [IsIso.inv_hom_id_assoc]
      rfl
    have : IsIso (E.map (sigmaComparison (pushforward f) M) ≫ τ.app (∐ M)) :=
      ⟨g, (Category.assoc _ _ _).trans hg₁, hg₂⟩
    have := IsIso.of_isIso_comp_right (E.map (sigmaComparison (pushforward f) M)) (τ.app (∐ M))
    exact (ConcreteCategory.isIso_iff_bijective
      (E.map (sigmaComparison (pushforward f) M))).1 this
  exact PreservesCoproduct.of_iso_comparison _ _

variable (G : Y.Modules) (N : X.Modules)

/-- The projection formula holds for a module supported in an open affine over the base. -/
theorem isIso_projectionFormulaHom_of_supported [IsAffineHom D.ι] [QuasiCompact f]
    [QuasiSeparated f] [G.IsQuasicoherent] [N.IsQuasicoherent]
    (hD : ∀ W : Y.Opens, IsAffineOpen W → IsAffineOpen (D ⊓ f ⁻¹ᵁ W))
    (hN : ∀ W : X.Opens, Function.Bijective (N.res (inf_le_left : W ⊓ D ≤ W))) :
    IsIso (projectionFormulaHom f G N) := by
  refine isIso_of_bijective_app_affine _ IsAffineOpen
    (fun x U hx ↦ exists_isAffineOpen_mem_and_subset hx |>.imp fun V ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩)
    fun U hU ↦ ?_
  have : ((pushforward f).obj N).IsQuasicoherent := isQuasicoherent_pushforward_obj f
  have : ((pullback f).obj G).IsQuasicoherent := isQuasicoherent_pullback_obj f G
  let V : X.Opens := f ⁻¹ᵁ U ⊓ D
  have hV : IsAffineOpen V := by
    simpa [V, inf_comm] using hD U hU
  let T := (pullback f).obj G
  let : Module Γ(Y, U) Γ(N, V) := Module.compHom _ (f.appLE U V inf_le_left).hom
  let e : Γ((pushforward f).obj N, U) ≃ₗ[Γ(Y, U)] Γ(N, V) :=
    { AddEquiv.ofBijective (N.presheaf.map (homOfLE (inf_le_left : V ≤ f ⁻¹ᵁ U)).op).hom (hN _) with
      map_smul' := fun r x ↦ (res_smul _ (f.app U r) _).trans
        (congrArg (fun a : Γ(X, V) ↦ a • _) (ConcreteCategory.congr_hom
          (show f.app U ≫ X.presheaf.map (homOfLE (inf_le_left : V ≤ f ⁻¹ᵁ U)).op =
            f.appLE U V inf_le_left by rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]) r)) }
  let w : Γ(G, U) ⊗[Γ(Y, U)] Γ(N, V) →+ Γ(T, V) ⊗[Γ(X, V)] Γ(N, V) :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk' (fun n ↦
          pullbackSectionHom f G inf_le_left m ⊗ₜ n)
        (TensorProduct.tmul_add _)) fun a b ↦ by ext n; simp [add_tmul])
      fun r m n ↦ by
        change pullbackSectionHom f G inf_le_left (r • m) ⊗ₜ n =
          pullbackSectionHom f G inf_le_left m ⊗ₜ (f.appLE U V inf_le_left r • n)
        rw [pullbackSection_smul, smul_tmul]
  have hw : Function.Bijective w :=
    (isBaseChangeMap_pullbackSection f G hU hV inf_le_left).bijective_of_tensor
      (fun _ _ ↦ rfl) w fun _ _ ↦ rfl
  let ρ : Γ((pushforward f).obj (tensorObj T N), U) →+ Γ(tensorObj T N, V) :=
    ((tensorObj T N).presheaf.map (homOfLE (inf_le_left : V ≤ f ⁻¹ᵁ U)).op).hom
  have hρ : Function.Bijective ρ := bijective_res_tensorObj_of_supported T N hN _
  have key : ∀ x, ρ ((projectionFormulaHom f G N).app U
      (tensorProductSection G ((pushforward f).obj N) U x)) =
      tensorProductSection T N V (w (TensorProduct.congr (.refl _ _) e x)) := fun x ↦ by
    induction x with
    | zero => simp only [map_zero]
    | tmul m n =>
      refine (congrArg ρ (projectionFormulaHom_tensorProductSection f G N U m n)).trans ?_
      refine (res_tensorProductSection_tmul _ _ _ _ _).trans ?_
      rw [res_pullbackSection]
      rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  have hT := (bijective_tensorProductSection T N hV).comp
    (hw.comp (TensorProduct.congr (LinearEquiv.refl Γ(Y, U) Γ(G, U)) e).bijective)
  have h : ρ ∘ (projectionFormulaHom f G N).app U ∘
      tensorProductSection G ((pushforward f).obj N) U =
      tensorProductSection T N V ∘ w ∘ (TensorProduct.congr (LinearEquiv.refl Γ(Y, U) Γ(G, U)) e) :=
    funext key
  rw [← h] at hT
  have h' := (Function.Bijective.of_comp_iff' hρ _).1 hT
  exact (Function.Bijective.of_comp_iff _
    (bijective_tensorProductSection G ((pushforward f).obj N) hU)).1 h'

end AlgebraicGeometry.Scheme.Modules
