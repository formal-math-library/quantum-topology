import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.BaseChange

/-!
# Base change for modules supported on an open that is affine over the base

For a cartesian square the base change map `g^* f_* M ⟶ f'_* g'^* M` is invertible when the
sections of `M` are those over an open `D` whose intersections with preimages of affine opens are
affine, as for extensions from `D`; and inverse images of such extensions are again supported in
the preimage of `D`.

## Main results

* `Scheme.Modules.isIso_pushforwardBaseChangeMap_app_of_supported`
* `Scheme.Modules.bijective_res_pullback_extendOpen`
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

/-- The base change map is bijective over affine opens for a module supported in `D`. -/
lemma bijective_pushforwardBaseChangeMap_app_of_supported (H : IsPullback f' g' g f)
    [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent] (D : X.Opens)
    (hM : ∀ W : X.Opens, Function.Bijective (M.res (inf_le_left : W ⊓ D ≤ W)))
    (hM' : ∀ W : X'.Opens, Function.Bijective
      (((pullback g').obj M).res (inf_le_left : W ⊓ g' ⁻¹ᵁ D ≤ W)))
    {V : Y.Opens} {V' : Y'.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (h : V' ≤ g ⁻¹ᵁ V) (hD : IsAffineOpen (f ⁻¹ᵁ V ⊓ D))
    (hD' : IsAffineOpen (f' ⁻¹ᵁ V' ⊓ g' ⁻¹ᵁ D)) :
    Function.Bijective (((pushforwardBaseChangeMap f g f' g' H.w.symm).app M).app V') := by
  have : ((pushforward f).obj M).IsQuasicoherent := isQuasicoherent_pushforward_obj f
  let β := (pushforwardBaseChangeMap f g f' g' H.w.symm).app M
  let N := (pullback g').obj M
  let W : X.Opens := f ⁻¹ᵁ V ⊓ D
  let W' : X'.Opens := f' ⁻¹ᵁ V' ⊓ g' ⁻¹ᵁ D
  have h' : f' ⁻¹ᵁ V' ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ V) := by
    refine (f'.preimage_mono h).trans (le_of_eq ?_)
    simp only [← Scheme.Hom.comp_preimage, H.w]
  have hW'W : W' ≤ g' ⁻¹ᵁ W := le_inf (inf_le_left.trans h') inf_le_right
  have hUY : W' = f' ⁻¹ᵁ V' ⊓ g' ⁻¹ᵁ W :=
    le_antisymm (le_inf inf_le_left hW'W) (le_inf inf_le_left (inf_le_right.trans fun _ hx ↦ hx.2))
  have hp := (isIso_pushoutSection_iff H (US := V) (UX := V') (UT := W) inf_le_left h hUY).1
    (isIso_pushoutSection_of_isAffineOpen H inf_le_left h hUY hV hD hV')
  have h₁ : (g.appLE V V' h).hom.IsBaseChangeMap
      (pullbackSectionHom g ((pushforward f).obj M) h) :=
    isBaseChangeMap_pullbackSection g _ hV hV' h
  let : Module Γ(Y, V) Γ(M, W) := Module.compHom _ (f.appLE V W inf_le_left).hom
  let : Module Γ(Y', V') Γ(N, W') := Module.compHom _ (f'.appLE V' W' inf_le_left).hom
  have h₂ : (g.appLE V V' h).hom.IsBaseChangeMap (pullbackSectionHom g' M hW'W) :=
    CommRingCat.isBaseChangeMap_comp_of_isPushout hp
      (isBaseChangeMap_pullbackSection g' M hD hD' hW'W)
  let eM : Γ((pushforward f).obj M, V) ≃+ Γ(M, W) :=
    AddEquiv.ofBijective (M.presheaf.map (homOfLE (inf_le_left : W ≤ f ⁻¹ᵁ V)).op).hom (hM _)
  let eN : Γ((pushforward f').obj N, V') ≃+ Γ(N, W') :=
    AddEquiv.ofBijective (N.presheaf.map (homOfLE (inf_le_left : W' ≤ f' ⁻¹ᵁ V')).op).hom (hM' _)
  have heM (r : Γ(Y, V)) (x : Γ((pushforward f).obj M, V)) : eM (r • x) = r • eM x :=
    (res_smul _ (f.app V r) _).trans
      (congrArg (· • eM x) (ConcreteCategory.congr_hom
        (show f.app V ≫ X.presheaf.map (homOfLE (inf_le_left : W ≤ f ⁻¹ᵁ V)).op =
          f.appLE V W inf_le_left by rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]) r))
  have heN (r : Γ(Y', V')) (x : Γ((pushforward f').obj N, V')) : eN (r • x) = r • eN x :=
    (res_smul _ (f'.app V' r) _).trans
      (congrArg (· • eN x) (ConcreteCategory.congr_hom
        (show f'.app V' ≫ X'.presheaf.map (homOfLE (inf_le_left : W' ≤ f' ⁻¹ᵁ V')).op =
          f'.appLE V' W' inf_le_left by rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]) r))
  have h₃ : (g.appLE V V' h).hom.IsBaseChangeMap
      (eN.symm.toAddMonoidHom.comp ((pullbackSectionHom g' M hW'W).comp eM.toAddMonoidHom)) :=
    h₂.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ ↦ rfl) eM.symm eN.symm
      (fun r x ↦ eM.injective ((eM.apply_symm_apply _).trans
        ((congrArg (r • ·) (eM.apply_symm_apply x)).symm.trans (heM r (eM.symm x)).symm)))
      (fun r x ↦ eN.injective ((eN.apply_symm_apply _).trans
        ((congrArg (r • ·) (eN.apply_symm_apply x)).symm.trans (heN r (eN.symm x)).symm)))
      fun x ↦ congrArg eN.symm (congrArg (pullbackSectionHom g' M hW'W) (eM.apply_symm_apply x))
  have hβ : ∀ x, β.app V' (pullbackSectionHom g ((pushforward f).obj M) h x) =
      eN.symm (pullbackSectionHom g' M hW'W (eM x)) := fun x ↦ eN.injective <| by
    rw [AddEquiv.apply_symm_apply]
    refine (congrArg eN (pushforwardBaseChangeMap_pullbackSection H.w.symm M h h' x)).trans ?_
    exact (res_pullbackSection M _ _ _).trans (pullbackSection_res M hW'W inf_le_left x).symm
  change Function.Bijective (β.app V')
  clear_value β
  let w : Γ((pullback g).obj ((pushforward f).obj M), V') →ₗ[Γ(Y', V')]
      Γ((pushforward f').obj N, V') :=
    { toFun := β.app V'
      map_add' := map_add _
      map_smul' := Hom.app_smul β }
  exact h₁.bijective_of_comp h₃ w hβ

/-- **Base change for supported modules**: the base change map is invertible if the module is
supported in an open meeting preimages of affine opens in affine opens, before and after base
change. -/
theorem isIso_pushforwardBaseChangeMap_app_of_supported (H : IsPullback f' g' g f)
    [QuasiCompact f] [QuasiSeparated f] (M : X.Modules) [M.IsQuasicoherent] (D : X.Opens)
    (hM : ∀ W : X.Opens, Function.Bijective (M.res (inf_le_left : W ⊓ D ≤ W)))
    (hM' : ∀ W : X'.Opens, Function.Bijective
      (((pullback g').obj M).res (inf_le_left : W ⊓ g' ⁻¹ᵁ D ≤ W)))
    (hD : ∀ V : Y.Opens, IsAffineOpen V → IsAffineOpen (f ⁻¹ᵁ V ⊓ D))
    (hD' : ∀ V' : Y'.Opens, IsAffineOpen V' → IsAffineOpen (f' ⁻¹ᵁ V' ⊓ g' ⁻¹ᵁ D)) :
    IsIso ((pushforwardBaseChangeMap f g f' g' H.w.symm).app M) := by
  let β := (pushforwardBaseChangeMap f g f' g' H.w.symm).app M
  let B : {V' : Y'.Opens // IsAffineOpen V' ∧ ∃ V : Y.Opens, IsAffineOpen V ∧ V' ≤ g ⁻¹ᵁ V} →
      Opens Y' := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U y hy
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g y)) isOpen_univ
    obtain ⟨_, ⟨V', hV', rfl⟩, hyV', hle⟩ :=
      Y'.isBasis_affineOpens.exists_subset_of_mem_open
        (show y ∈ ((g ⁻¹ᵁ V ⊓ U : Y'.Opens) : Set Y') from ⟨hyV, hy⟩) (g ⁻¹ᵁ V ⊓ U).isOpen
    exact ⟨V', ⟨⟨V', hV', V, hV, fun a ha ↦ (hle ha).1⟩, rfl⟩, hyV', fun a ha ↦ (hle ha).2⟩
  let F : TopCat.Sheaf Ab Y' := ⟨_, ((pullback g).obj ((pushforward f).obj M)).isSheaf⟩
  let G : TopCat.Sheaf Ab Y' := ⟨_, ((pushforward f').obj ((pullback g').obj M)).isSheaf⟩
  let βs : F ⟶ G := ⟨β.mapPresheaf⟩
  have : IsIso βs := TopCat.Sheaf.isIso_iff_isIso_basis hB fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).2
      (bijective_pushforwardBaseChangeMap_app_of_supported H M D hM hM' i.2.2.choose_spec.1 i.2.1
        i.2.2.choose_spec.2 (hD _ i.2.2.choose_spec.1) (hD' _ i.2.1))
  have : IsIso ((toPresheaf Y').map β) := Functor.map_isIso (TopCat.Sheaf.forget Ab Y') βs
  exact isIso_of_reflects_iso β (toPresheaf Y')

/-- A module isomorphic to a direct image from an open is supported there. -/
lemma bijective_res_of_iso_pushforward {D : X.Opens} {M : X.Modules} {N : D.toScheme.Modules}
    (e : M ≅ (pushforward D.ι).obj N) (W : X.Opens) :
    Function.Bijective (M.res (inf_le_left : W ⊓ D ≤ W)) := by
  have hsq : (e.hom.app (W ⊓ D)) ∘ M.res (inf_le_left : W ⊓ D ≤ W) =
      ((pushforward D.ι).obj N).res (inf_le_left : W ⊓ D ≤ W) ∘ (e.hom.app W) :=
    funext fun x ↦
      ConcreteCategory.congr_hom (e.hom.mapPresheaf.naturality (homOfLE inf_le_left).op) x
  have heq : D.ι ⁻¹ᵁ (W ⊓ D) = D.ι ⁻¹ᵁ W := by
    rw [Scheme.Hom.preimage_inf, Scheme.Opens.ι_preimage_self, inf_top_eq]
  have hb : Function.Bijective (((pushforward D.ι).obj N).res (inf_le_left : W ⊓ D ≤ W)) :=
    ⟨res_injective_of_le (M := N) heq.le heq.ge,
      fun y ↦ ⟨N.res heq.ge y, (res_res (M := N) _ _ _).trans (res_self (M := N) y)⟩⟩
  have := hb.comp (ConcreteCategory.bijective_of_isIso (e.hom.app W))
  rw [← hsq] at this
  exact (Function.Bijective.of_comp_iff' (ConcreteCategory.bijective_of_isIso
    (e.hom.app (W ⊓ D))) _).1 this

/-- The inverse image of an extension from an open with affine inclusion is supported in the
preimage of the open. -/
theorem bijective_res_pullback_extendOpen (g : X' ⟶ X) (D : X.Opens) [IsAffineHom D.ι]
    (M : X.Modules) [M.IsQuasicoherent] (W : X'.Opens) :
    Function.Bijective
      (((pullback g).obj (extendOpen D M)).res (inf_le_left : W ⊓ g ⁻¹ᵁ D ≤ W)) :=
  have := isQuasicoherent_pullback_obj D.ι M
  have : (M.restrict D.ι).IsQuasicoherent :=
    isQuasicoherent_of_iso ((restrictFunctorIsoPullback D.ι).app M).symm
  have := isIso_pushforwardBaseChangeMap_app
    (isPullback_morphismRestrict g D).flip (M.restrict D.ι)
  bijective_res_of_iso_pushforward (asIso ((pushforwardBaseChangeMap D.ι g (g ⁻¹ᵁ D).ι (g ∣_ D)
    (isPullback_morphismRestrict g D).flip.w.symm).app (M.restrict D.ι))) W

end AlgebraicGeometry.Scheme.Modules
