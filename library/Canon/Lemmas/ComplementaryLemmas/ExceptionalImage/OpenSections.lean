import Canon.Lemmas.ComplementaryLemmas.ExceptionalImage.Proper
import Canon.Lemmas.MicrolocalSheaf.Derived.Cut
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Sections of the extension by zero

Let `U` be an open subspace of `Z` and let `p` be a map from `Z` with compact preimages of compact
subsets. A section over `U` has proper support over the target of `p` if and only if its germs
vanish off `U`. So the direct image with proper supports along the restriction of `p` to `U` is the
direct image of the extension by zero.

## Main results

* `ComplementaryLemmas.exists_cutOpenMap_app_eq_iff`
* `ComplementaryLemmas.hasProperSupport_iff_germ`
* `ComplementaryLemmas.cutOpenProperIso`
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Topology TopCat.Sheaf TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

variable {R : Type u} [Ring R] {X Y Z : TopCat.{u}}

section Sections

/-- Exact sequences of sheaves are exact on sections, up to surjectivity on the right. -/
theorem exact_app_of_shortExact {S : ShortComplex (Z.Sheaf (ModuleCat.{u} R))} (hS : S.ShortExact)
    (W : Opens Z) : Function.Injective (S.f.hom.app (op W)).hom ∧
      Function.Exact (S.f.hom.app (op W)).hom (S.g.hom.app (op W)).hom := by
  let F : Z.Sheaf (ModuleCat.{u} R) ⥤ ModuleCat.{u} R := sheafToPresheaf
    (Opens.grothendieckTopology Z) (ModuleCat.{u} R) ⋙ (evaluation _ _).obj (op W)
  have : F.Additive := ⟨rfl⟩
  have : PreservesFiniteLimits F := inferInstanceAs (PreservesFiniteLimits (sheafToPresheaf
    (Opens.grothendieckTopology Z) (ModuleCat.{u} R) ⋙
      (evaluation (Opens Z)ᵒᵖ (ModuleCat.{u} R)).obj (op W)))
  have := hS.mono_f
  refine ⟨(ModuleCat.mono_iff_injective _).1 (inferInstanceAs (Mono (F.map S.f))), ?_⟩
  have h := hS.exact.map_of_mono_of_preservesKernel F hS.mono_f inferInstance
  exact LinearMap.exact_iff.2 h.moduleCat_range_eq_ker.symm

variable (U : Opens Z) (G : Z.Sheaf (ModuleCat.{u} R)) (W : Opens Z)

/-- The sections of the open cut of a sheaf are sections of the sheaf. -/
theorem cutOpenMap_app_injective :
    Function.Injective (((cutOpenMap R U).app G).hom.app (op W)).hom :=
  (exact_app_of_shortExact (cutShortComplex_shortExact (U := U)
    (C := ⟨(U : Set Z)ᶜ, U.isOpen.isClosed_compl⟩) (fun _ ↦ not_not.symm) G) W).1

/-- A section of a sheaf is one of the open cut if its germs off the open subset vanish. -/
theorem exists_cutOpenMap_app_eq_iff (s : G.obj.obj (op W)) :
    (∃ t, (((cutOpenMap R U).app G).hom.app (op W)).hom t = s) ↔
      ∀ (x : Z) (hx : x ∈ W), x ∉ U → G.presheaf.germ W x hx s = 0 := by
  let C : Closeds Z := ⟨(U : Set Z)ᶜ, U.isOpen.isClosed_compl⟩
  have hC : ∀ x, x ∈ U ↔ x ∉ C := fun x ↦ not_not.symm
  have e (x : Z) (hx : x ∈ W) := TopCat.Presheaf.stalkFunctor_map_germ_apply W x hx
    ((cutClosedMap R C).app G).hom s
  refine ((exact_app_of_shortExact (cutShortComplex_shortExact hC G) W).2 s).symm.trans
    ⟨fun h x hx hxU ↦ ?_, fun h ↦
      TopCat.Presheaf.section_ext ((cutClosed R C).obj G) W _ _ fun x hx ↦ ?_⟩
  · have := isIso_stalk_cutClosedMap C hxU G
    exact (ModuleCat.mono_iff_injective ((moduleStalk R x).map ((cutClosedMap R C).app G))).1
      inferInstance ((e x hx).trans ((congrArg _ h).trans ((map_zero _).trans (map_zero _).symm)))
  · refine ((e x hx).symm.trans ?_).trans
      (map_zero (((cutClosed R C).obj G).presheaf.germ W x hx).hom).symm
    by_cases hxU : x ∈ U
    · exact congrArg (fun f : (moduleStalk R x).obj G ⟶ (moduleStalk R x).obj _ ↦ f.hom _)
        ((isSupportedIn_cutClosed C G x ((hC x).1 hxU)).eq_zero_of_tgt
          ((moduleStalk R x).map ((cutClosedMap R C).app G)))
    · exact (congrArg _ (h x hx hxU)).trans (map_zero _)

end Sections

section Support

variable {U : Opens Z} {p : Z ⟶ Y}

/-- The germ of a section vanishes if and only if the section vanishes nearby. -/
theorem germ_section_eq_zero_iff (G : Z.Sheaf (ModuleCat.{u} R)) {W : Opens Z} {x : Z} (hx : x ∈ W)
    (s : G.obj.obj (op W)) : G.presheaf.germ W x hx s = 0 ↔
      ∃ (N : Opens Z) (h : N ≤ W), x ∈ N ∧ (G.obj.map (homOfLE h).op).hom s = 0 := by
  constructor
  · intro h
    obtain ⟨N, hxN, i, i', e⟩ := G.presheaf.germ_eq x hx hx s 0 (h.trans (map_zero _).symm)
    exact ⟨N, leOfHom i, hxN, e.trans (map_zero _)⟩
  · rintro ⟨N, h, hxN, e⟩
    exact (G.presheaf.germ_res_apply (homOfLE h) x hxN s).symm.trans
      ((congrArg (G.presheaf.germ N x hxN).hom e).trans (map_zero _))

/-- Let `p` be a map with compact preimages of compact subsets. A section over an open subspace has
proper support if and only if its germs off the subspace vanish. -/
theorem hasProperSupport_iff_germ [T2Space Z] [LocallyCompactSpace Y]
    (hp : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))
    (F : ((Opens.toTopCat Z).obj U).Sheaf (ModuleCat.{u} R)) {V : Opens Y}
    (s : F.obj.obj (op ((Opens.map (U.inclusion' ≫ p)).obj V))) :
    HasProperSupport (f := U.inclusion' ≫ p) F.obj s ↔
      ∀ (x : Z) (hx : x ∈ (Opens.map p).obj V), x ∉ U →
        ((pushforward (ModuleCat.{u} R) U.inclusion').obj F).presheaf.germ
          ((Opens.map p).obj V) x hx s = 0 := by
  constructor
  · rintro ⟨C, hC, hK, h₀⟩ x hx hxU
    obtain ⟨K, hK', hxK, hKV⟩ := exists_compact_subset V.isOpen hx
    let T : Set Z := U.inclusion' '' (C ∩ (U.inclusion' ≫ p) ⁻¹' K)
    have hT : IsClosed T := ((hK K hKV hK').image U.inclusion'.hom.continuous).isClosed
    let N : Opens Z := ⟨p ⁻¹' interior K ∩ Tᶜ,
      (isOpen_interior.preimage p.hom.continuous).inter hT.isOpen_compl⟩
    have hN : N ≤ (Opens.map p).obj V := fun z hz ↦ hKV (interior_subset hz.1)
    refine (germ_section_eq_zero_iff ((pushforward (ModuleCat.{u} R) U.inclusion').obj F) hx s).2
      ⟨N, hN, ⟨hxK, fun ⟨y, _, hy⟩ ↦ hxU (hy ▸ y.2)⟩, ?_⟩
    refine TopCat.Presheaf.section_ext F ((Opens.map U.inclusion').obj N) _ _ fun z hz ↦ ?_
    have hz' : z ∈ (Opens.map (U.inclusion' ≫ p)).obj V := hN hz
    refine ((F.presheaf.germ_res_apply ((Opens.map U.inclusion').map (homOfLE hN)) z hz s).trans
      ((germ_section_eq_zero_iff F hz' s).2 (h₀ z hz' fun hzC ↦ hz.2
        ⟨z, ⟨hzC, show p z.1 ∈ K from interior_subset hz.1⟩, rfl⟩))).trans (map_zero _).symm
  · intro h
    let G := (pushforward (ModuleCat.{u} R) U.inclusion').obj F
    let N : Set Z := {x | ∃ hx : x ∈ (Opens.map p).obj V,
      G.presheaf.germ ((Opens.map p).obj V) x hx s = 0}
    have hN : IsOpen N := isOpen_iff_mem_nhds.2 fun x ⟨hx, h⟩ ↦ by
      obtain ⟨N', hN', hxN', e⟩ := (germ_section_eq_zero_iff G hx s).1 h
      exact Filter.mem_of_superset (N'.isOpen.mem_nhds hxN') fun y hy ↦
        ⟨hN' hy, (germ_section_eq_zero_iff G (hN' hy) s).2 ⟨N', hN', hy, e⟩⟩
    refine ⟨U.inclusion' ⁻¹' Nᶜ, hN.isClosed_compl.preimage U.inclusion'.hom.continuous,
      fun K hKV hK ↦ ?_, fun x hx hxN ↦ ?_⟩
    · refine (U.isOpenEmbedding.isInducing.isCompact_preimage_iff (K := Nᶜ ∩ p ⁻¹' K) ?_).2
        ((hp K hK).inter_left hN.isClosed_compl)
      exact fun x hx ↦ ⟨⟨x, by_contra fun hxU ↦ hx.1 ⟨hKV hx.2, h x (hKV hx.2) hxU⟩⟩, rfl⟩
    · obtain ⟨hx', h'⟩ := not_not.1 hxN
      obtain ⟨N', hN', hxN', e⟩ := (germ_section_eq_zero_iff G hx' s).1 h'
      exact ⟨(Opens.map U.inclusion').obj N', fun y hy ↦ hN' hy, hxN', e⟩

variable [T2Space Z] [LocallyCompactSpace Y] (hp : ∀ K : Set Y, IsCompact K → IsCompact (p ⁻¹' K))

/-- The sections of the extension by zero are the sections with proper support. -/
def cutOpenSectionsEquiv (F : ((Opens.toTopCat Z).obj U).Sheaf (ModuleCat.{u} R)) (V : Opens Y) :
    ((cutOpen R U).obj ((pushforward (ModuleCat.{u} R) U.inclusion').obj F)).obj.obj
        (op ((Opens.map p).obj V)) ≃ₗ[R]
      properSupportSubmodule R (U.inclusion' ≫ p) F.obj V :=
  let G := (pushforward (ModuleCat.{u} R) U.inclusion').obj F
  let φ : ((cutOpen R U).obj G).obj.obj (op ((Opens.map p).obj V)) →ₗ[R]
      F.obj.obj (op ((Opens.map (U.inclusion' ≫ p)).obj V)) :=
    (((cutOpenMap R U).app G).hom.app (op ((Opens.map p).obj V))).hom
  have h (s : G.obj.obj (op ((Opens.map p).obj V))) : s ∈ LinearMap.range φ ↔
      s ∈ properSupportSubmodule R (U.inclusion' ≫ p) F.obj V :=
    (exists_cutOpenMap_app_eq_iff U G _ s).trans (hasProperSupport_iff_germ hp F s).symm
  LinearEquiv.ofBijective (φ.codRestrict _ fun t ↦ (h _).1 ⟨t, rfl⟩)
    ⟨fun _ _ hab ↦ cutOpenMap_app_injective U G _ (congrArg Subtype.val hab), fun s ↦
      let ⟨t, ht⟩ := (h s.1).2 s.2
      ⟨t, Subtype.ext ht⟩⟩

/-- The direct image of the extension by zero is the direct image with proper supports. -/
def cutOpenProperIso : pushforward (ModuleCat.{u} R) U.inclusion' ⋙ cutOpen R U ⋙
      pushforward (ModuleCat.{u} R) p ≅ properPushforwardModule R (U.inclusion' ≫ p) :=
  let e : (pushforward (ModuleCat.{u} R) U.inclusion' ⋙ cutOpen R U ⋙
      pushforward (ModuleCat.{u} R) p) ⋙ sheafToPresheaf _ _ ≅
        sheafToPresheaf _ _ ⋙ properSupportPresheaf R (U.inclusion' ≫ p) :=
    NatIso.ofComponents (fun F ↦ NatIso.ofComponents
      (fun V ↦ (cutOpenSectionsEquiv hp F V.unop).toModuleIso) fun i ↦ ModuleCat.hom_ext
        (LinearMap.ext fun s ↦ Subtype.ext (congrArg (fun f ↦ f.hom s)
          (((cutOpenMap R U).app
            ((pushforward (ModuleCat.{u} R) U.inclusion').obj F)).hom.naturality
              ((Opens.map p).map i.unop).op)))) fun φ ↦ NatTrans.ext (funext fun V ↦
        ModuleCat.hom_ext (LinearMap.ext fun s ↦ Subtype.ext (congrArg (fun f ↦ (f.hom.app
          (op ((Opens.map p).obj V.unop))).hom s) ((cutOpenMap R U).naturality
            ((pushforward (ModuleCat.{u} R) U.inclusion').map φ)))))
  Functor.isoWhiskerLeft (pushforward (ModuleCat.{u} R) U.inclusion' ⋙ cutOpen R U ⋙
      pushforward (ModuleCat.{u} R) p)
      (sheafificationNatIso (Opens.grothendieckTopology Y) (ModuleCat.{u} R)) ≪≫
    Functor.isoWhiskerRight e (presheafToSheaf _ _)

end Support

end ComplementaryLemmas
