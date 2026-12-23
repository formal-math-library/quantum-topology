import Canon.Lemmas.ClassicalLanglands.BunG.Cohomology.TwoAffine
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.System
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.QuasiCoherent.ModuleOnMap

/-!
# Quasi-coherent modules supported at a closed point

On a separated scheme a quasi-coherent module whose sections vanish over the affine opens avoiding
a closed point `x` is determined by the module of its sections over one affine neighbourhood of
`x`. In particular such a module with cyclic sections killed by the maximal ideal is the direct
image of the structure sheaf of the point.

## Main results

* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_of_supported`.
* `AlgebraicGeometry.Scheme.Modules.nonempty_iso_pushforward_point`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y : Scheme.{u}} {M N : Y.Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- A map of quasi-coherent modules that is bijective on an affine open is bijective on its basic
opens. -/
theorem bijective_app_basicOpen (φ : M ⟶ N) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : Function.Bijective (φ.app W)) (r : Γ(Y, W)) :
    Function.Bijective (φ.app (Y.basicOpen r)) := by
  have hM := isLocalizingOn_of_isAffineOpen (M := M) hW
  have hN := isLocalizingOn_of_isAffineOpen (M := N) hW
  let ρ : Γ(Y, Y.basicOpen r) := Y.presheaf.map (homOfLE (Y.basicOpen_le r)).op r
  have hρ : IsUnit ρ := Y.toRingedSpace.isUnit_res_basicOpen r
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨n, t, ht⟩ := hM.exists_lift r s
    have h0 : N.res (Y.basicOpen_le r) (φ.app W t) = 0 := by
      rw [res_app, ht, Hom.app_smul, hs, smul_zero]
    obtain ⟨m, hm⟩ := hN.exists_torsion r _ h0
    have hm' : r ^ m • t = 0 := h.1 (by rw [Hom.app_smul, hm, map_zero])
    have hzero : ρ ^ m • (ρ ^ n • s) = 0 := by
      have := congrArg (M.res (Y.basicOpen_le r)) hm'
      rwa [res_smul, map_pow, ht, show M.res (Y.basicOpen_le r) (0 : Γ(M, W)) = 0 from map_zero _]
        at this
    exact (hρ.pow n).smul_eq_zero.1 ((hρ.pow m).smul_eq_zero.1 hzero)
  · obtain ⟨n, t, ht⟩ := hN.exists_lift r s
    obtain ⟨z, hz⟩ := h.2 t
    obtain ⟨ε, hε⟩ := hρ.pow n
    refine ⟨((ε⁻¹ : Γ(Y, Y.basicOpen r)ˣ) : Γ(Y, Y.basicOpen r)) •
      M.res (Y.basicOpen_le r) z, ?_⟩
    rw [Hom.app_smul, ← res_app, hz, ht, ← hε, smul_smul, Units.inv_mul, one_smul]

/-- A map of quasi-coherent modules that is bijective on an affine open is invertible on it. -/
theorem isIso_restrict_map_of_bijective (φ : M ⟶ N) {W : Y.Opens} (hW : IsAffineOpen W)
    (h : Function.Bijective (φ.app W)) : IsIso ((restrictFunctor W.ι).map φ) := by
  refine isIso_of_bijective_app_affine _
    (fun V ↦ ∃ r : Γ(Y, W), W.ι ''ᵁ V = Y.basicOpen r) (fun y V hy ↦ ?_) fun V ⟨r, hr⟩ ↦ ?_
  · obtain ⟨r, hle, hr⟩ := hW.exists_basicOpen_le (V := W.ι ''ᵁ V)
      ⟨W.ι.base y, ⟨y, hy, rfl⟩⟩ y.2
    refine ⟨W.ι ⁻¹ᵁ Y.basicOpen r, ⟨r, ?_⟩, hr, ?_⟩
    · rw [image_preimage_ι, inf_eq_right.2 (Y.basicOpen_le r)]
    · exact (W.ι.preimage_mono hle).trans (W.ι.preimage_image_eq V).le
  · change Function.Bijective (φ.app (W.ι ''ᵁ V))
    rw [hr]
    exact bijective_app_basicOpen φ hW h r

variable [Y.IsSeparated] {x : Y} (hx : IsClosed ({x} : Set Y)) {W : Y.Opens}
  (hW : IsAffineOpen W) (hxW : x ∈ W)

include hx hW hxW in
omit [M.IsQuasicoherent] [N.IsQuasicoherent] in
/-- A module supported at `x` is the extension of its restriction to a neighbourhood of `x`. -/
theorem isIso_extendUnit_of_supported
    (hM : ∀ V : Y.Opens, IsAffineOpen V → x ∉ V → Subsingleton Γ(M, V)) :
    IsIso (extendUnit W M) := by
  refine isIso_of_bijective_app_affine _ (fun V ↦ IsAffineOpen V ∧ (V ≤ W ∨ x ∉ V))
    (fun y U hy ↦ ?_) fun V hV ↦ ?_
  · by_cases hyW : y ∈ W
    · obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y) (U := U ⊓ W) ⟨hy, hyW⟩
      exact ⟨V, ⟨hV, .inl fun z hz ↦ (hVU hz).2⟩, hyV, fun z hz ↦ (hVU hz).1⟩
    · obtain ⟨V, hV, hyV, hVU⟩ := exists_isAffineOpen_mem_and_subset (x := y)
        (U := U ⊓ ⟨{x}ᶜ, hx.isOpen_compl⟩) ⟨hy, fun h ↦ hyW ((show y = x from h) ▸ hxW)⟩
      exact ⟨V, ⟨hV, .inr fun h ↦ (hVU h).2 rfl⟩, hyV, fun z hz ↦ (hVU hz).1⟩
  · obtain ⟨hV, hVW | hxV⟩ := hV
    · have hcomp : (fun z ↦ extendEquiv W M V ((extendUnit W M).app V z)) =
          M.res (inf_le_right : W ⊓ V ≤ V) := funext extendEquiv_unit
      have hb : Function.Bijective (M.res (inf_le_right : W ⊓ V ≤ V)) :=
        ⟨res_injective_of_le _ (le_inf hVW le_rfl), fun z ↦
          ⟨M.res (le_inf hVW le_rfl) z, by rw [res_res, res_self]⟩⟩
      rw [← hcomp] at hb
      exact (Function.Bijective.of_comp_iff' (extendEquiv W M V).bijective _).1 hb
    · have hWV : IsAffineOpen (W ⊓ V) := hW.inf hV
      have := hM V hV hxV
      have := hM (W ⊓ V) hWV fun h ↦ hxV h.2
      have : Subsingleton Γ(extendOpen W M, V) := (extendEquiv W M V).injective.subsingleton
      exact ⟨fun a b _ ↦ Subsingleton.elim a b, fun z ↦ ⟨0, Subsingleton.elim _ _⟩⟩

include hW hx hxW in
/-- **Modules supported at a point.** Two such modules are isomorphic if their sections over an
affine neighbourhood of the point are. -/
theorem nonempty_iso_of_supported
    (hM : ∀ V : Y.Opens, IsAffineOpen V → x ∉ V → Subsingleton Γ(M, V))
    (hN : ∀ V : Y.Opens, IsAffineOpen V → x ∉ V → Subsingleton Γ(N, V))
    (e : Γ(M, W) ≃ₗ[Γ(Y, W)] Γ(N, W)) : Nonempty (M ≅ N) := by
  let P : ModuleCat.{u} Γ(Y, W) := ModuleCat.of _ Γ(N, W)
  have := hW.isQuasicoherent_moduleOn P
  have hres (r : Γ(Y, W)) : Y.presheaf.map (homOfLE (le_refl W)).op r = r := by simp
  have key (L : Y.Modules) [L.IsQuasicoherent] (v : Γ(L, W) ≃ₗ[Γ(Y, W)] Γ(N, W)) :
      ∃ f : L ⟶ hW.moduleOn.obj P, IsIso ((restrictFunctor W.ι).map f) := by
    obtain ⟨f, hf⟩ := hW.exists_toModuleOn (P := P) hW le_rfl v.toLinearMap.toAddMonoidHom
      fun r z ↦ (v.map_smul r z).trans (congrArg (· • v z) (hres r).symm)
    refine ⟨f, isIso_restrict_map_of_bijective f hW ?_⟩
    have hcomp : (fun z ↦ hW.toModuleOnSection le_rfl (𝟙 (hW.moduleOn.obj P)) (f.app W z)) = v :=
      funext fun z ↦ ((hW.toModuleOnSection_comp le_rfl f (𝟙 _) z).symm.trans
        (congrArg (hW.toModuleOnSection le_rfl · z) (Category.comp_id f))).trans (hf z)
    exact (Function.Bijective.of_comp_iff' hW.bijective_toModuleOnSection_id _).1
      (show Function.Bijective (fun z ↦ _) from hcomp ▸ v.bijective)
  obtain ⟨f, hf⟩ := key M e
  obtain ⟨g, hg⟩ := key N (LinearEquiv.refl _ _)
  have := isIso_extendUnit_of_supported hx hW hxW hM
  have := isIso_extendUnit_of_supported hx hW hxW hN
  exact ⟨asIso (extendUnit W M) ≪≫
    (pushforward W.ι).mapIso (asIso ((restrictFunctor W.ι).map f) ≪≫
      (asIso ((restrictFunctor W.ι).map g)).symm) ≪≫ (asIso (extendUnit W N)).symm⟩

omit [N.IsQuasicoherent] [M.IsQuasicoherent] [Y.IsSeparated] in
/-- The direct image of a module along a point, over an open avoiding it, vanishes. -/
theorem subsingleton_pushforward_point {Z : Scheme.{u}} [Subsingleton Z] (e : Z ⟶ Y) (z : Z)
    (L : Z.Modules) {V : Y.Opens} (hV : e.base z ∉ V) :
    Subsingleton Γ((pushforward e).obj L, V) := by
  have h : e ⁻¹ᵁ V = ⊥ := by
    ext p
    simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
    obtain rfl := Subsingleton.elim p z
    exact hV
  change Subsingleton Γ(L, e ⁻¹ᵁ V)
  rw [h]
  exact Module.subsingleton Γ(Z, ⊥) Γ(L, ⊥)

omit [N.IsQuasicoherent] in
include hW hxW in
/-- **Skyscrapers.** A quasi-coherent module with no sections over the affine opens avoiding a
rational point and with the functions modulo those vanishing there as sections over an affine
neighbourhood of it is the direct image of the structure sheaf of the point. -/
theorem nonempty_iso_pushforward_point {K : CommRingCat.{u}} [Subsingleton (Spec K)]
    (s : Y ⟶ Spec K) (e : Spec K ⟶ Y) (he : e ≫ s = 𝟙 _) (z : Spec K) (hzx : e.base z = x)
    (hM : ∀ V : Y.Opens, IsAffineOpen V → x ∉ V → Subsingleton Γ(M, V))
    (hWe : ⊤ ≤ e ⁻¹ᵁ W)
    (l : Γ(M, W) ≃ₗ[Γ(Y, W)] Γ(Y, W) ⧸ RingHom.ker (e.appLE W ⊤ hWe).hom) :
    Nonempty (M ≅ (pushforward e).obj (SheafOfModules.unit (Spec K).ringCatSheaf)) := by
  have := isClosedImmersion_of_comp_eq_id s e he
  have hx : IsClosed ({x} : Set Y) := by
    have hrange : Set.range e.base = {x} := Set.eq_singleton_iff_unique_mem.2
      ⟨⟨z, hzx⟩, by rintro _ ⟨p, rfl⟩; rw [Subsingleton.elim p z, hzx]⟩
    rw [← hrange]
    exact e.isClosedEmbedding.isClosed_range
  let O : (Spec K).Modules := SheafOfModules.unit (Spec K).ringCatSheaf
  have : O.IsQuasicoherent := isQuasicoherent_unit (Spec K)
  have : ((pushforward e).obj O).IsQuasicoherent := isQuasicoherent_pushforward_obj e
  have heW : e ⁻¹ᵁ W = ⊤ := eq_top_iff.2 hWe
  let v : Γ(Y, W) →ₗ[Γ(Y, W)] Γ((pushforward e).obj O, W) :=
    LinearMap.toSpanSingleton _ _ (1 : Γ(Spec K, e ⁻¹ᵁ W))
  have hv (r : Γ(Y, W)) : (v r : Γ(Spec K, e ⁻¹ᵁ W)) = e.app W r :=
    show e.app W r * 1 = e.app W r from mul_one _
  have hsurj : Function.Surjective v := by
    intro (c : Γ(Spec K, e ⁻¹ᵁ W))
    let c' : Γ(Spec K, ⊤) := (Spec K).presheaf.map (eqToHom heW.symm).op c
    refine ⟨Y.presheaf.map (homOfLE le_top).op (s.appTop c'), ?_⟩
    refine (hv _).trans ?_
    have := congr(($he).appLE ⊤ (e ⁻¹ᵁ W) le_top c')
    simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, Scheme.Hom.id_app] at this ⊢
    rw [← ConcreteCategory.comp_apply, e.naturality]
    refine Eq.trans (by rfl) (this.trans ?_)
    simp only [c', ← ConcreteCategory.comp_apply, Category.id_comp, ← Functor.map_comp]
    convert ConcreteCategory.congr_hom ((Spec K).presheaf.map_id (op (e ⁻¹ᵁ W))) c <;>
      rfl
  have hker : RingHom.ker (e.appLE W ⊤ hWe).hom = LinearMap.ker v := by
    ext r
    rw [RingHom.mem_ker, LinearMap.mem_ker]
    change (Spec K).presheaf.map (homOfLE hWe).op (e.app W r) = 0 ↔ (v r : Γ(Spec K, e ⁻¹ᵁ W)) = 0
    rw [hv]
    exact map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso
      ((Spec K).presheaf.map (eqToHom heW.symm).op)).injective
  exact nonempty_iso_of_supported hx hW hxW hM
    (fun V _ hV ↦ subsingleton_pushforward_point e z O (hzx ▸ hV))
    ((l ≪≫ₗ Submodule.quotEquivOfEq _ _ hker) ≪≫ₗ v.quotKerEquivOfSurjective hsurj)

end AlgebraicGeometry.Scheme.Modules
