import Canon.ClassicalLanglands.Picard.LineBundle
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Criterion
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.LocalGenerators

/-!
# Generators of line bundles

An invertible module has, near each point, a section generating it freely on every smaller open,
and conversely. So invertible modules are quasi-coherent, with invertible modules of sections over
affine opens.

## Main results

* `Scheme.Modules.IsInvertible.exists_isGenerator`, `Scheme.Modules.isInvertible_of_isGenerator`.
* `Scheme.Modules.IsInvertible.isQuasicoherent`.
* `Scheme.Modules.IsInvertible.invertible_sections`.
-/

universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {L : X.Modules}

variable (L) in
/-- A section generating the sections over every smaller open freely. -/
def IsGenerator {U : X.Opens} (e : Γ(L, U)) : Prop :=
  ∀ (V : X.Opens) (h : V ≤ U), Function.Bijective fun r : Γ(X, V) ↦ r • L.res h e

theorem IsGenerator.res {U V : X.Opens} {e : Γ(L, U)} (he : IsGenerator L e) (h : V ≤ U) :
    IsGenerator L (L.res h e) := fun W hW ↦ by
  simpa only [res_res] using he W (hW.trans h)

/-- Functions on an open of an open subscheme act on the restricted module as on the module. -/
theorem restrict_ι_smul {U : X.Opens} (W : U.toScheme.Opens) (r : Γ(U.toScheme, W))
    (x : Γ(L.restrict U.ι, W)) :
    (show Γ(L, U.ι ''ᵁ W) from r • x) =
      (show Γ(X, U.ι ''ᵁ W) from r) • (show Γ(L, U.ι ''ᵁ W) from x) :=
  congrArg (· • (show Γ(L, U.ι ''ᵁ W) from x))
    (ConcreteCategory.congr_hom (congrArg Iso.inv (U.ι_appIso W)) r)

/-- A module trivial on an open has a generator there. -/
theorem exists_isGenerator_of_restrict {U : X.Opens}
    (φ : L.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    ∃ e : Γ(L, U), IsGenerator L e := by
  let e₀ : Γ(L, U.ι ''ᵁ ⊤) := φ.inv.app ⊤ (1 : Γ(U.toScheme, ⊤))
  have hbij : ∀ W : U.toScheme.Opens, Function.Bijective fun r : Γ(X, U.ι ''ᵁ W) ↦
      r • L.res (U.ι.image_mono le_top) e₀ := fun W ↦ by
    have key : ∀ r : Γ(X, U.ι ''ᵁ W), r • L.res (U.ι.image_mono le_top) e₀ =
        φ.inv.app W (show Γ(U.toScheme, W) from r) := fun r ↦ by
      have h1 : L.res (U.ι.image_mono (le_top : W ≤ ⊤)) e₀ =
          φ.inv.app W (1 : Γ(U.toScheme, W)) := by
        refine (ConcreteCategory.congr_hom
          (φ.inv.mapPresheaf.naturality (homOfLE (le_top : W ≤ ⊤)).op) _).symm.trans ?_
        exact congrArg _ (map_one (U.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op).hom)
      rw [h1]
      refine Eq.trans ?_ (congrArg (φ.inv.app W) (mul_one (show Γ(U.toScheme, W) from r)))
      refine Eq.trans ?_ (φ.inv.app_smul (show Γ(U.toScheme, W) from r) (1 : Γ(U.toScheme, W))).symm
      exact (restrict_ι_smul W _ _).symm
    have : IsIso (φ.inv.app W) := Hom.isIso_iff_isIso_app.1 (Iso.isIso_inv φ) W
    exact (congrArg Function.Bijective (funext key)).mpr
      (ConcreteCategory.bijective_of_isIso (φ.inv.app W))
  refine ⟨L.res U.ι_image_top.ge e₀, fun V hV ↦ ?_⟩
  obtain ⟨W, rfl⟩ : ∃ W : U.toScheme.Opens, V = U.ι ''ᵁ W :=
    ⟨U.ι ⁻¹ᵁ V, by rw [U.ι.image_preimage_eq_opensRange_inf, U.opensRange_ι, inf_eq_right.2 hV]⟩
  simpa only [res_res] using hbij W

/-- An invertible module has a generator near every point. -/
theorem IsInvertible.exists_isGenerator (hL : L.IsInvertible) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (e : Γ(L, U)), IsGenerator L e :=
  let ⟨U, hx, ⟨φ⟩⟩ := hL x
  ⟨U, hx, exists_isGenerator_of_restrict φ⟩

/-- A module with a generator near every point is invertible. -/
theorem isInvertible_of_isGenerator
    (h : ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (e : Γ(L, U)), IsGenerator L e) :
    L.IsInvertible := fun x ↦ by
  obtain ⟨U, hx, e, he⟩ := h x
  let s : SheafOfModules.sections (L.restrict U.ι) :=
    ⟨fun W ↦ (show Γ(L, U.ι ''ᵁ W.unop) from L.res (U.ι_image_le _) e),
      fun {W W'} i ↦ res_res (U.ι_image_le _) (U.ι.image_mono i.unop.le) e⟩
  let φ : (SheafOfModules.unit U.toScheme.ringCatSheaf : U.toScheme.Modules) ⟶ L.restrict U.ι :=
    (SheafOfModules.unitHomEquiv _).symm s
  have hφ : ∀ (W : U.toScheme.Opens) (r : Γ(X, U.ι ''ᵁ W)),
      Hom.app φ W (show Γ(U.toScheme, W) from r) = r • L.res (U.ι_image_le W) e := fun W r ↦ by
    have h1 : Hom.app φ W (1 : Γ(U.toScheme, W)) = L.res (U.ι_image_le W) e :=
      congrArg (fun t : SheafOfModules.sections (L.restrict U.ι) ↦ t.val (op W))
        ((SheafOfModules.unitHomEquiv _).apply_symm_apply s)
    refine (congrArg (Hom.app φ W) (mul_one (show Γ(U.toScheme, W) from r))).symm.trans ?_
    refine (Hom.app_smul φ (show Γ(U.toScheme, W) from r) (1 : Γ(U.toScheme, W))).trans ?_
    rw [h1]
    exact restrict_ι_smul W _ _
  have : IsIso φ := Hom.isIso_iff_isIso_app.2 fun W ↦ by
    rw [ConcreteCategory.isIso_iff_bijective]
    convert! he _ (U.ι_image_le W) using 1
    exact funext (hφ W)
  exact ⟨U, hx, ⟨(asIso φ).symm⟩⟩

/-- On an affine open with a generator, sections over basic opens are localisations. -/
theorem IsGenerator.isLocalizingOn {U V : X.Opens} {e : Γ(L, U)} (he : IsGenerator L e)
    (hV : IsAffineOpen V) (h : V ≤ U) : L.IsLocalizingOn V := by
  refine ⟨fun f s ↦ ?_, fun f t ht ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := (he _ ((X.basicOpen_le f).trans h)).2 s
    let := hV.isLocalization_basicOpen f
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj f a
    refine ⟨n, b • L.res h e, ?_⟩
    rw [res_smul, res_res, smul_smul]
    congr 1
    rw [mul_comm]
    exact hb.symm
  · obtain ⟨b, rfl⟩ := (he V h).2 t
    let := hV.isLocalization_basicOpen f
    rw [res_smul, res_res] at ht
    have h0 : (algebraMap Γ(X, V) Γ(X, X.basicOpen f)) b = 0 :=
      (he _ ((X.basicOpen_le f).trans h)).1 (ht.trans (zero_smul Γ(X, X.basicOpen f) _).symm)
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers f) Γ(X, X.basicOpen f) b).1 h0
    exact ⟨n, by rw [smul_smul]; exact (congrArg (· • L.res h e) hn).trans (zero_smul _ _)⟩

/-- Invertible modules are quasi-coherent. -/
theorem IsInvertible.isQuasicoherent (hL : L.IsInvertible) : L.IsQuasicoherent := by
  have : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧ L.IsLocalizingOn V := fun x ↦ by
    obtain ⟨U, hx, e, he⟩ := hL.exists_isGenerator x
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open hx U.2
    exact ⟨V, hV, hxV, he.isLocalizingOn hV hVU⟩
  choose V hV hxV hloc using this
  exact isQuasicoherent_of_isLocalizingOn L V hV
    (top_unique fun x _ ↦ Opens.mem_iSup.2 ⟨x, hxV x⟩) hloc

/-- The sections of an invertible module over an affine open form an invertible module. -/
theorem IsInvertible.invertible_sections (hL : L.IsInvertible) {V : X.Opens}
    (hV : IsAffineOpen V) : Module.Invertible Γ(X, V) Γ(L, V) := by
  have := hL.isQuasicoherent
  have hloc := isLocalizingOn_of_isAffineOpen (M := L) hV
  have key : ∀ p : V, ∃ (g : Γ(X, V)) (t : Γ(L, V)), p.1 ∈ X.basicOpen g ∧
      IsGenerator L (L.res (X.basicOpen_le g) t) := fun p ↦ by
    obtain ⟨U, hx, e, he⟩ := hL.exists_isGenerator p.1
    obtain ⟨g, hgU, hpg⟩ := hV.exists_basicOpen_le ⟨p.1, hx⟩ p.2
    obtain ⟨n, t, ht⟩ := hloc.exists_lift g (L.res hgU e)
    refine ⟨g, t, hpg, fun W hW ↦ ?_⟩
    have hu : IsUnit (X.presheaf.map (homOfLE hW).op
        (X.presheaf.map (homOfLE (X.basicOpen_le g)).op g ^ n)) :=
      ((RingedSpace.isUnit_res_basicOpen X.toRingedSpace g).pow n).map _
    rw [ht]
    simp only [res_smul, smul_smul, res_res]
    exact (he W (hW.trans hgU)).comp (IsUnit.isUnit_iff_mulRight_bijective.1 hu)
  choose g t hp he using key
  obtain ⟨S, hS⟩ := hV.isCompact.elim_finite_subcover (fun p : V ↦ (X.basicOpen (g p) : Set X))
    (fun p ↦ (X.basicOpen (g p)).2) fun x hx ↦ Set.mem_iUnion.2 ⟨⟨x, hx⟩, hp _⟩
  refine Module.Invertible.of_localGenerators (fun p : S ↦ t p.1) (g := fun p : S ↦ g p.1) ?_
    (fun p x ↦ ?_) fun p a ha ↦ ?_
  · rw [← hV.iSup_basicOpen_eq_self_iff]
    refine le_antisymm (iSup_le fun i ↦ X.basicOpen_le _) fun x hx ↦ ?_
    obtain ⟨p, hpS, hxp⟩ := Set.mem_iUnion₂.1 (hS hx)
    exact Opens.mem_iSup.2 ⟨⟨g p, ⟨⟨p, hpS⟩, rfl⟩⟩, hxp⟩
  · obtain ⟨r, hr⟩ := (he p.1 _ le_rfl).2 (L.res (X.basicOpen_le (g p.1)) x)
    let := hV.isLocalization_basicOpen (g p.1)
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (g p.1) r
    obtain ⟨m, hm⟩ := hloc.exists_torsion (g p.1) (g p.1 ^ n • x - b • t p.1) (by
      simp only [res_res] at hr
      simp only [Modules.res, map_sub, L.map_smul, map_pow, sub_eq_zero] at hr ⊢
      rw [← hr, smul_smul, mul_comm]
      exact congrArg (· • _) hb)
    rw [smul_sub, smul_smul, smul_smul, ← pow_add, sub_eq_zero] at hm
    exact ⟨m + n, _, hm⟩
  · let := hV.isLocalization_basicOpen (g p.1)
    have h0 : (algebraMap Γ(X, V) Γ(X, X.basicOpen (g p.1))) a = 0 := by
      refine (he p.1 _ le_rfl).1 ?_
      dsimp only
      rw [zero_smul, res_self]
      exact (res_smul (X.basicOpen_le _) a _).symm.trans (by rw [ha]; simp [Modules.res])
    obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (g p.1)) Γ(X, X.basicOpen (g p.1)) a).1 h0
    exact ⟨n, hn⟩

end AlgebraicGeometry.Scheme.Modules
