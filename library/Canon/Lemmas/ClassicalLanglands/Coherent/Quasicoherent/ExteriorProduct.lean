import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Category
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ProjectionFormula

/-!
# Exterior products of quasi-coherent modules

On a fibre product `P` of `X` and `Y` over `S` with projections `p` and `q`, the exterior product
of `M` and `N` is `p^* M ⊗ q^* N`. Over a product of affine opens its sections are the tensor
product of the sections over the functions of the base.

## Main results

* `Scheme.Modules.exists_addEquiv_exteriorTensor`: the sections over a product of affine opens.
* `Scheme.Modules.isAffineOpen_inf_preimage_of_isPullback`: such a product is affine.
* `Scheme.Modules.exteriorPushforwardHom`, `Scheme.Modules.isIso_exteriorPushforwardHom`:
  `M ⊠ h_* N ≅ h'_* (M ⊠ N)` for an affine `h`, naturally.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite TensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AlgebraicGeometry.Scheme.Modules

variable {X Y S P : Scheme.{u}} {p : P ⟶ X} {q : P ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}

variable (p q) in
/-- The exterior product `p^* M ⊗ q^* N`. -/
abbrev exteriorTensor (M : X.Modules) (N : Y.Modules) : P.Modules :=
  tensorObj ((pullback p).obj M) ((pullback q).obj N)

variable (p q) in
/-- The product of a section of `M` and one of `N`. -/
def exteriorSection (M : X.Modules) (N : Y.Modules) {U : X.Opens} {V : Y.Opens} {D : P.Opens}
    (hp : D ≤ p ⁻¹ᵁ U) (hq : D ≤ q ⁻¹ᵁ V) (m : Γ(M, U)) (n : Γ(N, V)) :
    Γ(exteriorTensor p q M N, D) :=
  tensorProductSection _ _ D (pullbackSectionHom p M hp m ⊗ₜ pullbackSectionHom q N hq n)

/-- A fibre product of affine opens over an affine open is affine. -/
theorem isAffineOpen_inf_preimage_of_isPullback (H : IsPullback p q a b) {U : X.Opens}
    {V : Y.Opens} {W : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUW : U ≤ a ⁻¹ᵁ W) (hVW : V ≤ b ⁻¹ᵁ W) : IsAffineOpen (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) := by
  have : IsAffine _ := hU
  have : IsAffine _ := hV
  have : IsAffine _ := hW
  exact .of_isIso (Scheme.Hom.isPullback_resLE H hVW hUW rfl).isoPullback.hom

/-- The functions on a fibre product of affine opens are the pushout of their rings. -/
theorem isPushout_inf_preimage_of_isPullback (H : IsPullback p q a b) {U : X.Opens}
    {V : Y.Opens} {W : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUW : U ≤ a ⁻¹ᵁ W) (hVW : V ≤ b ⁻¹ᵁ W) :
    IsPushout (a.appLE W U hUW) (b.appLE W V hVW) (p.appLE U (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) inf_le_left)
      (q.appLE V (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) inf_le_right) :=
  (isIso_pushoutSection_iff H hVW hUW rfl).1
    (isIso_pushoutSection_of_isAffineOpen H hVW hUW rfl hW hV hU)

variable (M : X.Modules) (N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- **Sections of an exterior product.** Over a fibre product of affine opens they are the tensor
product of the sections over the functions of the base. -/
theorem exists_addEquiv_exteriorTensor (H : IsPullback p q a b) {U : X.Opens}
    {V : Y.Opens} {W : S.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUW : U ≤ a ⁻¹ᵁ W) (hVW : V ≤ b ⁻¹ᵁ W) :
    letI := Module.compHom Γ(M, U) (a.appLE W U hUW).hom
    letI := Module.compHom Γ(N, V) (b.appLE W V hVW).hom
    ∃ e : Γ(M, U) ⊗[Γ(S, W)] Γ(N, V) ≃+ Γ(exteriorTensor p q M N, p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V),
      ∀ m n, e (m ⊗ₜ n) = exteriorSection p q M N inf_le_left inf_le_right m n := by
  let := Module.compHom Γ(M, U) (a.appLE W U hUW).hom
  let := Module.compHom Γ(N, V) (b.appLE W V hVW).hom
  let D := p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V
  have hD : IsAffineOpen D := isAffineOpen_inf_preimage_of_isPullback H hU hV hW hUW hVW
  have hsq := isPushout_inf_preimage_of_isPullback H hU hV hW hUW hVW
  have : ((pullback p).obj M).IsQuasicoherent := isQuasicoherent_pullback_obj p M
  have : ((pullback q).obj N).IsQuasicoherent := isQuasicoherent_pullback_obj q N
  let w : Γ(M, U) ⊗[Γ(S, W)] Γ(N, V) →+
      Γ((pullback p).obj M, D) ⊗[Γ(P, D)] Γ((pullback q).obj N, D) :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun m ↦ AddMonoidHom.mk'
        (fun n ↦ pullbackSectionHom p M inf_le_left m ⊗ₜ pullbackSectionHom q N inf_le_right n)
        fun _ _ ↦ by simp only [map_add, tmul_add]) fun _ _ ↦ by ext; simp [add_tmul])
      fun r m n ↦ by
        change pullbackSectionHom p M _ (a.appLE W U hUW r • m) ⊗ₜ _ =
          _ ⊗ₜ pullbackSectionHom q N _ (b.appLE W V hVW r • n)
        rw [pullbackSection_smul, pullbackSection_smul, smul_tmul]
        exact congrArg (fun c : Γ(P, D) ↦ _ ⊗ₜ (c • _))
          (ConcreteCategory.congr_hom hsq.w r)
  have hw : Function.Bijective w :=
    CommRingCat.bijective_tensor_of_isPushout hsq (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (isBaseChangeMap_pullbackSection p M hU hD inf_le_left)
      (isBaseChangeMap_pullbackSection q N hV hD inf_le_right) w fun _ _ ↦ rfl
  exact ⟨(AddEquiv.ofBijective w hw).trans
    (AddEquiv.ofBijective (tensorProductSection _ _ D)
      (bijective_tensorProductSection _ _ hD)), fun _ _ ↦ rfl⟩

section Pushforward

variable {Y' P' : Scheme.{u}} {h : Y' ⟶ Y} {h' : P' ⟶ P} {q' : P' ⟶ Y'}

omit [M.IsQuasicoherent] [N.IsQuasicoherent] in
variable (p) in
/-- Pullback to `P` and then to `P'`, as pullback along the composite. -/
def exteriorPushforwardHom (w : q' ≫ h = h' ≫ q) (M : X.Modules) (N : Y'.Modules) :
    exteriorTensor p q M ((pushforward h).obj N) ⟶
      (pushforward h').obj (exteriorTensor (h' ≫ p) q' M N) :=
  tensorMap (𝟙 _) ((pushforwardBaseChangeMap h q h' q' w).app N) ≫
    projectionFormulaHom h' ((pullback p).obj M) ((pullback q').obj N) ≫
      (pushforward h').map (tensorMap ((pullbackComp h' p).hom.app M) (𝟙 _))

omit [M.IsQuasicoherent] [N.IsQuasicoherent] in
/-- The map `M ⊠ h_* N ⟶ h'_* (M ⊠ N)` is natural in both modules. -/
lemma exteriorPushforwardHom_naturality (w : q' ≫ h = h' ≫ q) {M M' : X.Modules}
    {N N' : Y'.Modules} (φ : M ⟶ M') (ψ : N ⟶ N') :
    tensorMap ((pullback p).map φ) ((pullback q).map ((pushforward h).map ψ)) ≫
        exteriorPushforwardHom p w M' N' =
      exteriorPushforwardHom p w M N ≫
        (pushforward h').map (tensorMap ((pullback (h' ≫ p)).map φ) ((pullback q').map ψ)) := by
  have e₁ : (pullback q).map ((pushforward h).map ψ) ≫
      (pushforwardBaseChangeMap h q h' q' w).app N' =
      (pushforwardBaseChangeMap h q h' q' w).app N ≫
        (pushforward h').map ((pullback q').map ψ) :=
    (pushforwardBaseChangeMap h q h' q' w).naturality ψ
  have e₂ := (pullbackComp h' p).hom.naturality φ
  rw [exteriorPushforwardHom, exteriorPushforwardHom, ← Category.assoc, ← tensorMap_comp, e₁,
    Category.comp_id, ← Category.id_comp ((pullback p).map φ), tensorMap_comp, Category.assoc,
    ← Category.assoc _ (projectionFormulaHom h' _ _), projectionFormulaHom_naturality]
  simp only [Category.assoc, ← Functor.map_comp]
  refine congrArg (fun z ↦ _ ≫ _ ≫ (pushforward h').map z) ?_
  rw [← tensorMap_comp, ← tensorMap_comp, Category.comp_id, Category.id_comp]
  exact congrArg (tensorMap · _) e₂

/-- **Exterior product with a direct image**: for an affine `h` and quasi-coherent modules the
canonical map `M ⊠ h_* N ⟶ h'_* (M ⊠ N)` is an isomorphism. -/
theorem isIso_exteriorPushforwardHom [IsAffineHom h] (H : IsPullback h' q' q h) (M : X.Modules)
    (N : Y'.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    IsIso (exteriorPushforwardHom p H.w.symm M N) := by
  have : IsAffineHom h' := MorphismProperty.of_isPullback H.flip inferInstance
  have := isIso_pushforwardBaseChangeMap_app H N
  have := isQuasicoherent_pullback_obj p M
  have := isQuasicoherent_pullback_obj q' N
  have := isIso_projectionFormulaHom h' ((pullback p).obj M) ((pullback q').obj N)
  let e₁ := tensorMapIso (Iso.refl ((pullback p).obj M))
    (asIso ((pushforwardBaseChangeMap h q h' q' H.w.symm).app N))
  let e₂ := tensorMapIso ((pullbackComp h' p).app M) (Iso.refl ((pullback q').obj N))
  have h₁ : e₁.hom = tensorMap (𝟙 _) ((pushforwardBaseChangeMap h q h' q' H.w.symm).app N) :=
    (tensorMap_comp _ _ _ _).symm.trans (congrArg₂ tensorMap (Category.comp_id _) (Category.id_comp _))
  have h₂ : e₂.hom = tensorMap ((pullbackComp h' p).hom.app M) (𝟙 _) :=
    (tensorMap_comp _ _ _ _).symm.trans (congrArg₂ tensorMap (Category.comp_id _) (Category.id_comp _))
  rw [exteriorPushforwardHom, ← h₁, ← h₂]
  infer_instance

end Pushforward

end AlgebraicGeometry.Scheme.Modules
