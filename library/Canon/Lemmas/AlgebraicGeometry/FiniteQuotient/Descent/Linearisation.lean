import Canon.Lemmas.AlgebraicGeometry.FiniteQuotient.Sections
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackSection

/-!
# Linearisations of modules for a group action

For an action of a group on a scheme, isomorphisms between the inverse images of a module and the
module satisfying the cocycle law let the group translate sections, semilinearly over the
translation of functions.

## Main results

* `AlgebraicGeometry.Scheme.Modules.IsLinearisation`: the cocycle law.
* `AlgebraicGeometry.Scheme.Modules.translateSection`: translation of sections, with
  `translateSection_mul` and `translateSection_one`.
-/

universe u

open CategoryTheory TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

/-- Morphisms out of an inverse image are determined by their values on pulled back sections. -/
theorem hom_ext_pullbackSection (f : X ⟶ Y) {N : Y.Modules} {P : X.Modules}
    {a b : (pullback f).obj N ⟶ P}
    (h : ∀ (U : Y.Opens) (x : Γ(N, U)), a.app (f ⁻¹ᵁ U) (pullbackSectionHom f N le_rfl x) =
      b.app (f ⁻¹ᵁ U) (pullbackSectionHom f N le_rfl x)) : a = b := by
  refine ((pullbackPushforwardAdjunction f).homEquiv N P).injective ?_
  refine hom_ext _ _ fun U => ?_
  ext x
  simpa [Adjunction.homEquiv_unit, pullbackSectionHom, res_self] using h U x

/-- An equation of composites, on a section whose images are known. -/
theorem app_eq_of_inv_comp_eq {A B C D E : X.Modules} (i : A ≅ D) {a : A ⟶ B} {b : B ⟶ C}
    {d : D ⟶ E} {e : E ⟶ C} (h : i.inv ≫ a ≫ b = d ≫ e) {W : X.Opens} {y : Γ(A, W)} {y₁ : Γ(D, W)}
    {y₂ : Γ(E, W)} {y₃ : Γ(B, W)} (h₁ : i.hom.app W y = y₁) (h₂ : d.app W y₁ = y₂)
    (h₃ : a.app W y = y₃) : e.app W y₂ = b.app W y₃ := by
  subst h₁ h₂ h₃
  exact (ConcreteCategory.congr_hom (congrArg (fun t => Modules.Hom.app t W) (i.inv_comp_eq.1 h))
    y).symm

variable {G : Type*} [Group G] (σ : G →* Aut X) {M : X.Modules}
  (φ : ∀ g : G, (pullback (σ g).hom).obj M ≅ M)

/-- A linearisation of a module: isomorphisms from its inverse images by the group elements to
itself satisfying the cocycle law. -/
def IsLinearisation : Prop :=
  ∀ g h : G, (pullbackComp (σ h).hom (σ g).hom).inv.app M ≫
      (pullback (σ h).hom).map (φ g).hom ≫ (φ h).hom =
    (pullbackCongr (Scheme.hom_map_mul g h).symm).hom.app M ≫ (φ (g * h)).hom

/-- The translate of a section by a group element, as a section over an open carried by it into
the given one. -/
def translateSection (g : G) {U V : X.Opens} (h : V ≤ (σ g).hom ⁻¹ᵁ U) : Γ(M, U) →+ Γ(M, V) :=
  ((φ g).hom.app V).hom.comp (pullbackSectionHom (σ g).hom M h)

theorem translateSection_smul (g : G) {U V : X.Opens} (h : V ≤ (σ g).hom ⁻¹ᵁ U) (r : Γ(X, U))
    (x : Γ(M, U)) : translateSection σ φ g h (r • x) =
      (σ g).hom.appLE U V h r • translateSection σ φ g h x :=
  (congrArg ((φ g).hom.app V) (pullbackSection_smul M h r x)).trans (Hom.app_smul _ _ _)

theorem res_translateSection (g : G) {U V V' : X.Opens} (h : V ≤ (σ g).hom ⁻¹ᵁ U) (hV : V' ≤ V)
    (x : Γ(M, U)) :
    M.res hV (translateSection σ φ g h x) = translateSection σ φ g (hV.trans h) x := by
  refine Eq.trans ?_ (congrArg ((φ g).hom.app V') (res_pullbackSection M h hV x))
  exact (ConcreteCategory.congr_hom
    ((φ g).hom.mapPresheaf.naturality (homOfLE hV).op) (pullbackSectionHom (σ g).hom M h x)).symm

theorem translateSection_res (g : G) {U U' V : X.Opens} (h : V ≤ (σ g).hom ⁻¹ᵁ U') (hU : U' ≤ U)
    (x : Γ(M, U)) : translateSection σ φ g h (M.res hU x) =
      translateSection σ φ g (h.trans ((σ g).hom.preimage_mono hU)) x :=
  congrArg ((φ g).hom.app V) (pullbackSection_res M h hU x)

theorem translateSection_congr {g g' : G} (hg : g = g') {U V : X.Opens}
    (h : V ≤ (σ g).hom ⁻¹ᵁ U) (x : Γ(M, U)) :
    translateSection σ φ g h x = translateSection σ φ g' (hg ▸ h) x := by
  subst hg
  rfl

theorem bijective_translateSection (g : G) {U V : X.Opens} (h : V ≤ (σ g).hom ⁻¹ᵁ U)
    (hUV : (σ g).hom ''ᵁ V = U) : Function.Bijective (translateSection σ φ g h) :=
  (ConcreteCategory.bijective_of_isIso ((φ g).hom.app V)).comp
    (bijective_pullbackSection_of_isOpenImmersion _ M h hUV)

variable {σ φ} (hφ : IsLinearisation σ φ)

include hφ

/-- Translations compose. -/
theorem translateSection_mul (g h : G) {U V W : X.Opens} (hg : V ≤ (σ g).hom ⁻¹ᵁ U)
    (hh : W ≤ (σ h).hom ⁻¹ᵁ V) (hgh : W ≤ (σ (g * h)).hom ⁻¹ᵁ U) (x : Γ(M, U)) :
    translateSection σ φ (g * h) hgh x =
      translateSection σ φ h hh (translateSection σ φ g hg x) := by
  exact app_eq_of_inv_comp_eq ((pullbackComp (σ h).hom (σ g).hom).app M) (hφ g h)
    (pullbackComp_hom_pullbackSection (σ h).hom (σ g).hom M hg hh x)
    (pullbackCongr_hom_pullbackSection _ _ M _ x)
    (pullbackSection_naturality (φ g).hom hh _)

/-- The identity translates sections to their restrictions. -/
theorem translateSection_one {U V : X.Opens} (h : V ≤ (σ 1).hom ⁻¹ᵁ U) (hVU : V ≤ U)
    (x : Γ(M, U)) : translateSection σ φ 1 h x = M.res hVU x := by
  have h1 (W : X.Opens) : (σ 1).hom ⁻¹ᵁ W = W := by
    rw [map_one]
    rfl
  have himg : (σ 1).hom ''ᵁ U = U := by
    refine Opens.ext ?_
    rw [map_one]
    exact Set.image_id _
  have hinj := (bijective_translateSection σ φ 1 (h1 U).ge himg).injective
  have hidem : translateSection σ φ 1 (h1 U).ge (translateSection σ φ 1 (h1 U).ge x) =
      translateSection σ φ 1 (h1 U).ge x := by
    rw [← translateSection_mul hφ 1 1 (h1 U).ge (h1 U).ge (by rw [one_mul]; exact (h1 U).ge)]
    exact translateSection_congr σ φ (one_mul 1) _ x
  rw [← res_translateSection σ φ 1 (h1 U).ge hVU, hinj hidem]

end AlgebraicGeometry.Scheme.Modules
