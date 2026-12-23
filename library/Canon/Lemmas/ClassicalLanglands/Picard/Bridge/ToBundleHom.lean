import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.SectionsHom
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.ToBundle
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Morphism

/-!
# Morphisms of line bundles and of their bundles on two charts

Morphisms of invertible modules are the morphisms of their bundles on two charts; isomorphisms are
those bijective on the three modules.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Model.exists_toBundleHom_eq`, `toBundleHom_injective`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.nonempty_iso_iff`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]

namespace Bundle.Hom

/-- Morphisms of bundles are determined by their three maps. -/
theorem eq_of_maps {L L' : C.Bundle R} {f g : Hom L L'} (h₀ : f.map₀ = g.map₀)
    (h₁ : f.map₁ = g.map₁) (h : f.map = g.map) : f = g := by
  cases f
  cases g
  subst h₀ h₁ h
  rfl

end Bundle.Hom

namespace Model

variable {Y : Scheme.{u}} (M : C.Model R Y) {L L' : Y.Modules}

/-- A morphism of invertible modules on the sections over the charts. -/
def toBundleHom (hL : L.IsInvertible) (hL' : L'.IsInvertible) (α : L ⟶ L') :
    Bundle.Hom (M.toBundle L hL) (M.toBundle L' hL') where
  map₀ :=
    { toFun := α.app M.U₀
      map_add' := map_add _
      map_smul' := fun a x ↦ α.app_smul (M.e₀ a) x }
  map₁ :=
    { toFun := α.app M.U₁
      map_add' := map_add _
      map_smul' := fun a x ↦ α.app_smul (M.e₁ a) x }
  map :=
    { toFun := α.app (M.U₀ ⊓ M.U₁)
      map_add' := map_add _
      map_smul' := fun a x ↦ α.app_smul (M.e a) x }
  map_ι₀ x := ConcreteCategory.congr_hom (α.mapPresheaf.naturality (homOfLE inf_le_left).op) x
  map_ι₁ x := ConcreteCategory.congr_hom (α.mapPresheaf.naturality (homOfLE inf_le_right).op) x

/-- A morphism is determined by its bundle morphism. -/
theorem toBundleHom_injective (hL : L.IsInvertible) (hL' : L'.IsInvertible) :
    Function.Injective (M.toBundleHom hL hL') := fun α β h ↦ by
  have := hL.isQuasicoherent
  exact Scheme.Modules.hom_ext_of_sup_eq_top M.isAffineOpen₀ M.isAffineOpen₁
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen M.isAffineOpen₀)
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen M.isAffineOpen₁) M.sup_eq_top
    (fun t ↦ congrArg (fun φ : Bundle.Hom _ _ ↦ φ.map₀ t) h)
    (fun t ↦ congrArg (fun φ : Bundle.Hom _ _ ↦ φ.map₁ t) h)

/-- Every morphism of bundles comes from a morphism of modules. -/
theorem exists_toBundleHom_eq (hL : L.IsInvertible) (hL' : L'.IsInvertible)
    (φ : Bundle.Hom (M.toBundle L hL) (M.toBundle L' hL')) :
    ∃ α : L ⟶ L', M.toBundleHom hL hL' α = φ := by
  have := hL.isQuasicoherent
  let φ₀ : Γ(L, M.U₀) →ₗ[Γ(Y, M.U₀)] Γ(L', M.U₀) :=
    { toFun := φ.map₀
      map_add' := φ.map₀.map_add'
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := M.e₀.surjective r
        exact φ.map₀.map_smul' a x }
  let φ₁ : Γ(L, M.U₁) →ₗ[Γ(Y, M.U₁)] Γ(L', M.U₁) :=
    { toFun := φ.map₁
      map_add' := φ.map₁.map_add'
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := M.e₁.surjective r
        exact φ.map₁.map_smul' a x }
  let φ₂ : Γ(L, M.U₀ ⊓ M.U₁) →ₗ[Γ(Y, M.U₀ ⊓ M.U₁)] Γ(L', M.U₀ ⊓ M.U₁) :=
    { toFun := φ.map
      map_add' := φ.map.map_add'
      map_smul' := fun r x ↦ by
        obtain ⟨a, rfl⟩ := M.e.surjective r
        exact φ.map.map_smul' a x }
  obtain ⟨α, h₀, h₁, h⟩ := Scheme.Modules.exists_hom_of_sup_eq_top M.isAffineOpen₀
    M.isAffineOpen₁ M.isAffineOpen
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen M.isAffineOpen₀)
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen M.isAffineOpen₁)
    (Scheme.Modules.isLocalizingOn_of_isAffineOpen M.isAffineOpen) M.sup_eq_top φ₀ φ₁ φ₂
    φ.map_ι₀ φ.map_ι₁
  exact ⟨α, Bundle.Hom.eq_of_maps (LinearMap.ext h₀) (LinearMap.ext h₁) (LinearMap.ext h)⟩

/-- A morphism bijective on the sections over the charts is an isomorphism. -/
theorem isIso_of_bijective (hL : L.IsInvertible) (hL' : L'.IsInvertible) (α : L ⟶ L')
    (h₀ : Function.Bijective (α.app M.U₀)) (h₁ : Function.Bijective (α.app M.U₁))
    (h : Function.Bijective (α.app (M.U₀ ⊓ M.U₁))) : IsIso α := by
  let f := M.toBundleHom hL hL' α
  let e₀ := LinearEquiv.ofBijective f.map₀ h₀
  let e₁ := LinearEquiv.ofBijective f.map₁ h₁
  let e := LinearEquiv.ofBijective f.map h
  let g : Bundle.Hom (M.toBundle L' hL') (M.toBundle L hL) :=
    { map₀ := e₀.symm.toLinearMap
      map₁ := e₁.symm.toLinearMap
      map := e.symm.toLinearMap
      map_ι₀ := fun p ↦ e.symm_apply_eq.2 <| by
        refine Eq.trans ?_ (f.map_ι₀ (e₀.symm p)).symm
        exact congrArg _ (e₀.apply_symm_apply p).symm
      map_ι₁ := fun p ↦ e.symm_apply_eq.2 <| by
        refine Eq.trans ?_ (f.map_ι₁ (e₁.symm p)).symm
        exact congrArg _ (e₁.apply_symm_apply p).symm }
  obtain ⟨β, hβ⟩ := M.exists_toBundleHom_eq hL' hL g
  refine ⟨β, M.toBundleHom_injective hL hL ?_, M.toBundleHom_injective hL' hL' ?_⟩
  · refine Bundle.Hom.eq_of_maps (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
      (LinearMap.ext fun x ↦ ?_)
    · exact (congrArg (fun φ : Bundle.Hom _ _ ↦ φ.map₀ (f.map₀ x)) hβ).trans
        (e₀.symm_apply_apply x)
    · exact (congrArg (fun φ : Bundle.Hom _ _ ↦ φ.map₁ (f.map₁ x)) hβ).trans
        (e₁.symm_apply_apply x)
    · exact (congrArg (fun φ : Bundle.Hom _ _ ↦ φ.map (f.map x)) hβ).trans
        (e.symm_apply_apply x)
  · refine Bundle.Hom.eq_of_maps (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
      (LinearMap.ext fun x ↦ ?_)
    · exact (congrArg (fun φ : Bundle.Hom _ _ ↦ f.map₀ (φ.map₀ x)) hβ).trans
        (e₀.apply_symm_apply x)
    · exact (congrArg (fun φ : Bundle.Hom _ _ ↦ f.map₁ (φ.map₁ x)) hβ).trans
        (e₁.apply_symm_apply x)
    · exact (congrArg (fun φ : Bundle.Hom _ _ ↦ f.map (φ.map x)) hβ).trans
        (e.apply_symm_apply x)

/-- Invertible modules are isomorphic exactly when some morphism of their bundles is bijective on
the three modules. -/
theorem nonempty_iso_iff (hL : L.IsInvertible) (hL' : L'.IsInvertible) :
    Nonempty (L ≅ L') ↔ ∃ φ : Bundle.Hom (M.toBundle L hL) (M.toBundle L' hL'),
      Function.Bijective φ.map₀ ∧ Function.Bijective φ.map₁ ∧ Function.Bijective φ.map := by
  constructor
  · rintro ⟨i⟩
    have hi : ∀ U, Function.Bijective (i.hom.app U) := fun U ↦ by
      have : IsIso (i.hom.app U) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 (Iso.isIso_hom i) U
      exact ConcreteCategory.bijective_of_isIso _
    exact ⟨M.toBundleHom hL hL' i.hom, hi _, hi _, hi _⟩
  · rintro ⟨φ, h₀, h₁, h⟩
    obtain ⟨α, rfl⟩ := M.exists_toBundleHom_eq hL hL' φ
    have := M.isIso_of_bijective hL hL' α h₀ h₁ h
    exact ⟨asIso α⟩

end Model

end ClassicalLanglands.Picard.TwoChartCurve
