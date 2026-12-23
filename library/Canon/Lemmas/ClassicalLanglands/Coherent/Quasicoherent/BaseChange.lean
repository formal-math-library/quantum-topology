import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Affine base change for quasi-coherent modules

For a cartesian square with `f : X ⟶ Y` affine and any `g : Y' ⟶ Y`, the canonical map
`g^* f_* M ⟶ f'_* g'^* M` is an isomorphism for every quasi-coherent `M`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y X' Y' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

variable (f g f' g') in
/-- The canonical map `g^* f_* M ⟶ f'_* g'^* M` of a commutative square. -/
def pushforwardBaseChangeMap (w : g' ≫ f = f' ≫ g) :
    pushforward f ⋙ pullback g ⟶ pullback g' ⋙ pushforward f' :=
  (mateEquiv (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction g)).symm
    ((pushforwardComp g' f).hom ≫ (pushforwardCongr w).hom ≫ (pushforwardComp f' g).inv)

/-- On pulled back sections the base change map is pullback of sections along `g'`. -/
lemma pushforwardBaseChangeMap_pullbackSection (w : g' ≫ f = f' ≫ g) (M : X.Modules) {V : Y.Opens}
    {V' : Y'.Opens} (h : V' ≤ g ⁻¹ᵁ V) (h' : f' ⁻¹ᵁ V' ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ V))
    (x : Γ((pushforward f).obj M, V)) :
    ((pushforwardBaseChangeMap f g f' g' w).app M).app V'
        (pullbackSectionHom g ((pushforward f).obj M) h x) =
      pullbackSectionHom g' M (U := f ⁻¹ᵁ V) h' x := by
  let β := (pushforwardBaseChangeMap f g f' g' w).app M
  let θ : pushforward g' ⋙ pushforward f ⟶ pushforward f' ⋙ pushforward g :=
    (pushforwardComp g' f).hom ≫ (pushforwardCongr w).hom ≫ (pushforwardComp f' g).inv
  have key : (pullbackPushforwardAdjunction g).unit.app ((pushforward f).obj M) ≫
      (pushforward g).map β =
      (pushforward f).map ((pullbackPushforwardAdjunction g').unit.app M) ≫
        θ.app ((pullback g').obj M) := by
    exact (unit_mateEquiv_symm (pullbackPushforwardAdjunction g') (pullbackPushforwardAdjunction g)
      θ M).symm
  have e := congr(($key).app V x)
  have n := ConcreteCategory.congr_hom (β.mapPresheaf.naturality (homOfLE h).op)
    (((pullbackPushforwardAdjunction g).unit.app ((pushforward f).obj M)).app V x)
  refine n.trans ((congrArg (((pushforward f').obj ((pullback g').obj M)).res h) e).trans ?_)
  let z := ((pullbackPushforwardAdjunction g').unit.app M).app (f ⁻¹ᵁ V) x
  have hA : g' ⁻¹ᵁ (f ⁻¹ᵁ V) = f' ⁻¹ᵁ (g ⁻¹ᵁ V) := by
    simp only [← Scheme.Hom.comp_preimage, w]
  show ((pullback g').obj M).res (f'.preimage_mono h) (((pullback g').obj M).res hA.ge z) =
    ((pullback g').obj M).res h' z
  exact res_res _ _ _

/-- The base change map is bijective on affine opens lying over affine opens. -/
lemma bijective_pushforwardBaseChangeMap_app (H : IsPullback f' g' g f) [IsAffineHom f] [IsAffineHom f']
    (M : X.Modules) [M.IsQuasicoherent] {V : Y.Opens} {V' : Y'.Opens} (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (h : V' ≤ g ⁻¹ᵁ V) :
    Function.Bijective (((pushforwardBaseChangeMap f g f' g' H.w.symm).app M).app V') := by
  have : ((pushforward f).obj M).IsQuasicoherent := isQuasicoherent_pushforward_obj f
  let β := (pushforwardBaseChangeMap f g f' g' H.w.symm).app M
  have hW : IsAffineOpen (f ⁻¹ᵁ V) := hV.preimage f
  have hW' : IsAffineOpen (f' ⁻¹ᵁ V') := hV'.preimage f'
  have h' : f' ⁻¹ᵁ V' ≤ g' ⁻¹ᵁ (f ⁻¹ᵁ V) := by
    refine (f'.preimage_mono h).trans (le_of_eq ?_)
    simp only [← Scheme.Hom.comp_preimage, H.w]
  have hUY : f' ⁻¹ᵁ V' = f' ⁻¹ᵁ V' ⊓ g' ⁻¹ᵁ (f ⁻¹ᵁ V) := (inf_eq_left.2 h').symm
  have hp := (isIso_pushoutSection_iff H (US := V) (UX := V') (UT := f ⁻¹ᵁ V) le_rfl h hUY).1
    (isIso_pushoutSection_of_isAffineOpen H le_rfl h hUY hV hW hV')
  have h₁ : (g.appLE V V' h).hom.IsBaseChangeMap
      (pullbackSectionHom g ((pushforward f).obj M) h) :=
    isBaseChangeMap_pullbackSection g _ hV hV' h
  let N := (pullback g').obj M
  let : Module Γ(Y, V) Γ(M, f ⁻¹ᵁ V) := Module.compHom _ (f.appLE V (f ⁻¹ᵁ V) le_rfl).hom
  let : Module Γ(Y', V') Γ(N, f' ⁻¹ᵁ V') := Module.compHom _ (f'.appLE V' (f' ⁻¹ᵁ V') le_rfl).hom
  have h₂ : (g.appLE V V' h).hom.IsBaseChangeMap (pullbackSectionHom g' M h') :=
    CommRingCat.isBaseChangeMap_comp_of_isPushout hp
      (isBaseChangeMap_pullbackSection g' M hW hW' h')
  let eM : Γ(M, f ⁻¹ᵁ V) ≃+ Γ((pushforward f).obj M, V) := AddEquiv.refl _
  let eN : Γ(N, f' ⁻¹ᵁ V') ≃+ Γ((pushforward f').obj N, V') := AddEquiv.refl _
  have heM (r : Γ(Y, V)) (x : Γ(M, f ⁻¹ᵁ V)) : eM (r • x) = r • eM x :=
    congrArg (fun a : Γ(X, f ⁻¹ᵁ V) ↦ a • x) (ConcreteCategory.congr_hom (f.appLE_eq_app (U := V)) r)
  have heN (r : Γ(Y', V')) (x : Γ(N, f' ⁻¹ᵁ V')) : eN (r • x) = r • eN x :=
    congrArg (fun a : Γ(X', f' ⁻¹ᵁ V') ↦ a • x)
      (ConcreteCategory.congr_hom (f'.appLE_eq_app (U := V')) r)
  have h₃ : (g.appLE V V' h).hom.IsBaseChangeMap
      (eN.toAddMonoidHom.comp ((pullbackSectionHom g' M h').comp eM.symm.toAddMonoidHom)) :=
    h₂.of_addEquiv (RingEquiv.refl _) (RingEquiv.refl _) (fun _ ↦ rfl) eM eN heM heN fun _ ↦ rfl
  have hβ : ∀ x, β.app V' (pullbackSectionHom g ((pushforward f).obj M) h x) =
      pullbackSectionHom g' M (U := f ⁻¹ᵁ V) h' x :=
    pushforwardBaseChangeMap_pullbackSection H.w.symm M h h'
  change Function.Bijective (β.app V')
  clear_value β
  let w : Γ((pullback g).obj ((pushforward f).obj M), V') →ₗ[Γ(Y', V')]
      Γ((pushforward f').obj N, V') :=
    { toFun := β.app V'
      map_add' := map_add _
      map_smul' := Hom.app_smul β }
  exact h₁.bijective_of_comp h₃ w hβ

/-- **Affine base change**: the canonical map is invertible for an affine morphism and a
quasi-coherent module. -/
theorem isIso_pushforwardBaseChangeMap_app (H : IsPullback f' g' g f) [IsAffineHom f] (M : X.Modules)
    [M.IsQuasicoherent] : IsIso ((pushforwardBaseChangeMap f g f' g' H.w.symm).app M) := by
  have : IsAffineHom f' := MorphismProperty.of_isPullback H.flip inferInstance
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
      (bijective_pushforwardBaseChangeMap_app H M i.2.2.choose_spec.1 i.2.1 i.2.2.choose_spec.2)
  have : IsIso ((toPresheaf Y').map β) := Functor.map_isIso (TopCat.Sheaf.forget Ab Y') βs
  exact isIso_of_reflects_iso β (toPresheaf Y')

end AlgebraicGeometry.Scheme.Modules
