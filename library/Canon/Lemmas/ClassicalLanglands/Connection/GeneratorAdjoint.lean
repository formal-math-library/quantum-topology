import Canon.Lemmas.ClassicalLanglands.Connection.GeneratorPullback
import Canon.Lemmas.ClassicalLanglands.SquareRoot.LocallyBijective

/-!
# Generators under maps to a direct image

Let `g : X' ⟶ X` and let `N` be an invertible module on `X`.  The adjoint of a map `N ⟶ g_* N'` is
an isomorphism exactly if the map takes generators to generators.

## Main definition

* `AlgebraicGeometry.Scheme.Modules.pushApp`: a map to a direct image, on sections.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isGenerator_app_of_adjoint_isIso`: generators go to generators.
* `AlgebraicGeometry.Scheme.Modules.isIso_adjoint_of_isGenerator`: the converse.
-/

noncomputable section

universe u

open CategoryTheory TopologicalSpace Opposite

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X X' : Scheme.{u}} (g : X' ⟶ X) {N : X.Modules} {N' : X'.Modules}
  (φ : N ⟶ (pushforward g).obj N')

def pushApp (U : X.Opens) : Γ(N, U) →+ Γ(N', g ⁻¹ᵁ U) :=
  (φ.app U).hom

/-- A map to a direct image is semilinear. -/
theorem app_smul_pushforward {U : X.Opens} (r : Γ(X, U)) (s : Γ(N, U)) :
    pushApp g φ U (r • s) = g.app U r • pushApp g φ U s :=
  Hom.app_smul φ r s

/-- A map to a direct image commutes with restriction. -/
theorem res_app_pushforward {U V : X.Opens} (h : V ≤ U) (s : Γ(N, U)) :
    N'.res (g.preimage_mono h) (pushApp g φ U s) = pushApp g φ V (N.res h s) :=
  (ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op) s).symm

omit φ in
/-- The adjoint of a map out of a pullback, on sections, is the map at the pulled back section. -/
theorem pushApp_homEquiv (h : (pullback g).obj N ⟶ N') {U : X.Opens} (s : Γ(N, U)) :
    pushApp g ((pullbackPushforwardAdjunction g).homEquiv N N' h) U s =
      h.app (g ⁻¹ᵁ U) (pullbackSectionHom g N (le_refl (g ⁻¹ᵁ U)) s) := by
  rw [Adjunction.homEquiv_unit]
  change h.app (g ⁻¹ᵁ U) _ = h.app (g ⁻¹ᵁ U) _
  exact congrArg _ (res_self _).symm

/-- A map to a direct image whose adjoint is an isomorphism takes generators to generators. -/
theorem isGenerator_app_of_adjoint_isIso (hN : N.IsInvertible)
    [IsIso (((pullbackPushforwardAdjunction g).homEquiv N N').symm φ)] {U : X.Opens}
    {e : Γ(N, U)} (he : IsGenerator N e) :
    IsGenerator N' (pushApp g φ U e) := by
  let h := ((pullbackPushforwardAdjunction g).homEquiv N N').symm φ
  have happ : pushApp g φ U e =
      h.app (g ⁻¹ᵁ U) (pullbackSectionHom g N (le_refl (g ⁻¹ᵁ U)) e) := by
    conv_lhs => rw [← ((pullbackPushforwardAdjunction g).homEquiv N N').apply_symm_apply φ]
    exact pushApp_homEquiv g h e
  intro V hV
  have hg := he.pullbackSection g hN.isQuasicoherent V hV
  have hh : IsIso (h.app V) := Hom.isIso_iff_isIso_app.1 inferInstance V
  convert (ConcreteCategory.bijective_of_isIso (h.app V)).comp hg using 1
  funext r
  rw [Function.comp_apply, Hom.app_smul h r, happ]
  congr 1
  exact (ConcreteCategory.congr_hom (h.mapPresheaf.naturality (homOfLE hV).op) _).symm

/-- A map to a direct image taking generators to generators has an isomorphism as adjoint. -/
theorem isIso_adjoint_of_isGenerator (hN : N.IsInvertible)
    (h : ∀ z : X', ∃ (W : X.Opens) (e : Γ(N, W)),
      g z ∈ W ∧ IsGenerator N e ∧ IsGenerator N' (pushApp g φ W e)) :
    IsIso (((pullbackPushforwardAdjunction g).homEquiv N N').symm φ) := by
  let a := ((pullbackPushforwardAdjunction g).homEquiv N N').symm φ
  have hφ : φ = (pullbackPushforwardAdjunction g).unit.app N ≫ (pushforward g).map a :=
    (((pullbackPushforwardAdjunction g).homEquiv N N').apply_symm_apply φ).symm.trans
      ((pullbackPushforwardAdjunction g).homEquiv_unit _ _ _)
  refine isIso_of_locally_bijective a fun z => ?_
  obtain ⟨W, e, hz, he, hφe⟩ := h z
  have happ : pushApp g φ W e = a.app (g ⁻¹ᵁ W) (pullbackSectionHom g N (le_refl (g ⁻¹ᵁ W)) e) := by
    rw [hφ]
    change a.app (g ⁻¹ᵁ W) _ = a.app (g ⁻¹ᵁ W) _
    exact congrArg _ (res_self _).symm
  refine ⟨g ⁻¹ᵁ W, hz, fun V hV => (Function.Bijective.of_comp_iff _
    (he.pullbackSection g hN.isQuasicoherent V hV)).1 ?_⟩
  convert hφe V hV using 1
  funext r
  refine (Hom.app_smul a r _).trans (congrArg (r • ·) ?_)
  rw [happ]
  exact ConcreteCategory.congr_hom (a.mapPresheaf.naturality (homOfLE hV).op) _


end AlgebraicGeometry.Scheme.Modules

end
