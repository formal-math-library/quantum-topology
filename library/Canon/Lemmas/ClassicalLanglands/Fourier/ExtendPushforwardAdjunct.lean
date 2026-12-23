import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.BaseChange
import Canon.Lemmas.ClassicalLanglands.Fourier.PulledBackPushforward

/-!
# Base change for maps of extensions over the pulled back functions

Let the square `ρ ≫ f = q ≫ π` be cartesian, `D` an open meeting the preimages of affine opens in
affine opens and `g : M ⟶ ρ_* E` a map whose adjunct `ρ^* M ⟶ E` is invertible. Then the map
`f_* j_* M ⟶ π_* q_* j'_* E` of extensions from `D` and `ρ⁻¹ D` has invertible adjunct.

## Main results

* `ClassicalLanglands.isIso_adjunct_extendPushforwardMap`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (extendOpen extendEquiv pullbackSectionHom)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ClassicalLanglands

variable {Z Z₀ Y S : Scheme.{u}} {ρ : Z ⟶ Z₀} {q : Z ⟶ S} {f : Z₀ ⟶ Y} {π : S ⟶ Y}

/-- The adjunct of a map to a direct image, on a pulled back section. -/
theorem adjunct_app_pullbackSection {X X' : Scheme.{u}} {φ : X' ⟶ X} {M : X.Modules}
    {N : X'.Modules} (a : M ⟶ (Scheme.Modules.pushforward φ).obj N) {U : X.Opens} {U' : X'.Opens}
    (h : U' ≤ φ ⁻¹ᵁ U) (x : Γ(M, U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction φ).homEquiv M N).symm a).app U'
        (pullbackSectionHom φ M h x) =
      N.res h (a.app U x) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction φ
  have key : adj.unit.app M ≫ (Scheme.Modules.pushforward φ).map ((adj.homEquiv M N).symm a) = a :=
    (adj.homEquiv_unit M N _).symm.trans (Equiv.apply_symm_apply _ _)
  refine (Scheme.Modules.res_app ((adj.homEquiv M N).symm a) h
    ((adj.unit.app M).app U x)).symm.trans ?_
  exact congrArg (N.res h) congr(($key).app U x)

variable [QuasiCompact f] [QuasiSeparated f]

/-- **Base change for extensions**: the adjunct of the map between direct images of extensions is
invertible in a cartesian square. -/
theorem isIso_adjunct_extendPushforwardMap (H : IsPullback q ρ π f) {M : Z₀.Modules}
    [M.IsQuasicoherent] {E : Z.Modules} (g : M ⟶ (Scheme.Modules.pushforward ρ).obj E)
    [IsIso (((Scheme.Modules.pullbackPushforwardAdjunction ρ).homEquiv M E).symm g)]
    {D : Z₀.Opens} [QuasiCompact D.ι] {D' : Z.Opens} (h : D' ≤ ρ ⁻¹ᵁ D) (h' : ρ ⁻¹ᵁ D ≤ D')
    (hD : ∀ V : Y.Opens, IsAffineOpen V → IsAffineOpen (D ⊓ f ⁻¹ᵁ V)) :
    IsIso (((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv _ _).symm
      (extendPushforwardMap H.w.symm (restrictPushforward H.w.symm g) h)) := by
  obtain rfl : D' = ρ ⁻¹ᵁ D := le_antisymm h h'
  have : (extendOpen D M).IsQuasicoherent := Scheme.Modules.isQuasicoherent_extendOpen D M
  let G := (Scheme.Modules.pushforward f).obj (extendOpen D M)
  have : G.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pushforward_obj f
  let T := (relativePushforward q).obj ((extendFromOpen (ρ ⁻¹ᵁ D) (pulledBackSheaf q)).obj
    ((SheafOfModules.restrictScalars.{u} (pulledBackInclusion q)).obj E))
  let a : G ⟶ (Scheme.Modules.pushforward π).obj T :=
    extendPushforwardMap H.w.symm (restrictPushforward H.w.symm g) h
  let β := ((Scheme.Modules.pullbackPushforwardAdjunction π).homEquiv G T).symm a
  change IsIso β
  let γ := ((Scheme.Modules.pullbackPushforwardAdjunction ρ).homEquiv M E).symm g
  have hbij : ∀ (V : Y.Opens) (V' : S.Opens), IsAffineOpen V → IsAffineOpen V' →
      V' ≤ π ⁻¹ᵁ V → Function.Bijective (β.app V') := by
    intro V V' hV hV' hle
    let W : Z₀.Opens := D ⊓ f ⁻¹ᵁ V
    let W' : Z.Opens := ρ ⁻¹ᵁ D ⊓ q ⁻¹ᵁ V'
    have hW : IsAffineOpen W := hD V hV
    have hW' : IsAffineOpen W' :=
      Scheme.Modules.isAffineOpen_preimage_inf_of_isPullback H D hD V' hV'
    have hWW : W' ≤ ρ ⁻¹ᵁ W :=
      (inf_le_inf_left _ (q.preimage_mono hle)).trans (inf_preimage_le H.w.symm le_rfl V)
    have hUY : W' = q ⁻¹ᵁ V' ⊓ ρ ⁻¹ᵁ W :=
      le_antisymm (le_inf inf_le_right hWW)
        (le_inf (inf_le_right.trans fun _ hz => hz.1) inf_le_left)
    have hp := (isIso_pushoutSection_iff H (US := V) (UX := V') (UT := W) inf_le_right hle hUY).1
      (isIso_pushoutSection_of_isAffineOpen H inf_le_right hle hUY hV hW hV')
    have h₁ : (π.appLE V V' hle).hom.IsBaseChangeMap (pullbackSectionHom π G hle) :=
      Scheme.Modules.isBaseChangeMap_pullbackSection π G hV hV' hle
    let N := (Scheme.Modules.pullback ρ).obj M
    let : Module Γ(Y, V) Γ(M, W) := Module.compHom _ (f.appLE V W inf_le_right).hom
    let : Module Γ(S, V') Γ(N, W') := Module.compHom _ (q.appLE V' W' inf_le_right).hom
    have h₂ : (π.appLE V V' hle).hom.IsBaseChangeMap (pullbackSectionHom ρ M hWW) :=
      CommRingCat.isBaseChangeMap_comp_of_isPushout hp
        (Scheme.Modules.isBaseChangeMap_pullbackSection ρ M hW hW' hWW)
    let eM : Γ(M, W) ≃+ Γ(G, V) := (extendEquiv D M (f ⁻¹ᵁ V)).symm
    let eN : Γ(N, W') ≃+ Γ(T, V') := AddEquiv.ofBijective (γ.app W').hom
      (ConcreteCategory.bijective_of_isIso (γ.app W'))
    have heM (r : Γ(Y, V)) (x : Γ(M, W)) : eM (r • x) = r • eM x := by
      refine (AddEquiv.eq_symm_apply _).1 ?_
      let y : Γ(extendOpen D M, f ⁻¹ᵁ V) := eM x
      refine Eq.trans ?_ (Scheme.Modules.extendEquiv_smul (f.app V r) y).symm
      refine congr_arg₂ (· • ·) ?_ ((extendEquiv D M (f ⁻¹ᵁ V)).apply_symm_apply x).symm
      rfl
    have heN (r : Γ(S, V')) (x : Γ(N, W')) : eN (r • x) = r • eN x :=
      γ.app_smul (q.appLE V' W' inf_le_right r) x
    have h₃ : (π.appLE V V' hle).hom.IsBaseChangeMap
        (eN.toAddMonoidHom.comp ((pullbackSectionHom ρ M hWW).comp eM.symm.toAddMonoidHom)) :=
      h₂.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ => rfl) eM eN heM heN
        fun x => congrArg (fun y => eN (pullbackSectionHom ρ M hWW y)) (eM.symm_apply_apply x)
    have hβ : ∀ x, β.app V' (pullbackSectionHom π G hle x) =
        eN (pullbackSectionHom ρ M hWW (eM.symm x)) := fun x => by
      refine (adjunct_app_pullbackSection a hle x).trans ?_
      refine Eq.trans ?_ (adjunct_app_pullbackSection g hWW (eM.symm x)).symm
      let y : Γ(M, W) := eM.symm x
      change E.res (inf_le_inf_left _ (q.preimage_mono hle))
          (E.res (inf_preimage_le H.w.symm le_rfl V) (g.app W y)) =
        E.res hWW (g.app W y)
      exact Scheme.Modules.res_res _ _ _
    clear_value β
    let l : Γ((Scheme.Modules.pullback π).obj G, V') →ₗ[Γ(S, V')] Γ(T, V') :=
      { toFun := β.app V'
        map_add' := map_add _
        map_smul' := Scheme.Modules.Hom.app_smul β }
    exact h₁.bijective_of_comp h₃ l hβ
  let B : {V' : S.Opens // IsAffineOpen V' ∧ ∃ V : Y.Opens, IsAffineOpen V ∧ V' ≤ π ⁻¹ᵁ V} →
      Opens S := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    rw [Opens.isBasis_iff_nbhd]
    intro U y hy
    obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π y)) isOpen_univ
    obtain ⟨_, ⟨V', hV', rfl⟩, hyV', hle⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open
        (show y ∈ ((π ⁻¹ᵁ V ⊓ U : S.Opens) : Set S) from ⟨hyV, hy⟩) (π ⁻¹ᵁ V ⊓ U).isOpen
    exact ⟨V', ⟨⟨V', hV', V, hV, fun a ha ↦ (hle ha).1⟩, rfl⟩, hyV', fun a ha ↦ (hle ha).2⟩
  let βs : (⟨_, ((Scheme.Modules.pullback π).obj G).isSheaf⟩ : TopCat.Sheaf Ab S) ⟶
      ⟨_, T.isSheaf⟩ := ⟨β.mapPresheaf⟩
  have : IsIso βs := TopCat.Sheaf.isIso_iff_isIso_basis hB fun i ↦
    (ConcreteCategory.isIso_iff_bijective _).2 <| by
      obtain ⟨V, hV, hle⟩ := i.2.2
      exact hbij V i.1 hV i.2.1 hle
  have : IsIso ((Scheme.Modules.toPresheaf S).map β) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab S) βs
  exact isIso_of_reflects_iso β (Scheme.Modules.toPresheaf S)

end ClassicalLanglands

end
