/-
Associated bundles of torsors induced over the same base.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.InducedIso

/-!
# Associated bundles of torsors induced over the same base

For an induced map `q : P₁ → P` of torsors on one scheme `Y` and a bijective intertwiner
`e : V → V'`, pullback of sections along `q` is an isomorphism `V_P ≅ V'_{P₁}`. It commutes with
the comparison maps along maps of both torsors over a map of bases.

## Main results

* `ClassicalLanglands.isIso_inducedHom`
* `ClassicalLanglands.inducedHom_comparison`
-/

noncomputable section

universe u

open CategoryTheory Limits TopologicalSpace TensorProduct Opposite AlgebraicGeometry

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H H' C : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] [CommRing C] [Algebra k C]

variable {Y P P₁ : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y) (π₁ : P₁ ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = pullback.fst _ _ ≫ π)
  (α₁ : pullback (π₁ ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H'))) ⟶ P₁)
  (hα₁ : α₁ ≫ π₁ = pullback.fst _ _ ≫ π₁)
  (q : P₁ ⟶ P) (hq : q ≫ π = π₁ ≫ 𝟙 Y)
  (μ : H' →ₐ[k] C) (ν : H →ₐ[k] C)
  (hequiv : changeFactor (π₁ ≫ f) μ ≫ α₁ ≫ q =
    inducedProductMap f f π π₁ (𝟙 Y) (Category.id_comp f) q hq ν ≫ α)
  {V : FDComod.{u, u} k H} {V' : FDComod.{u, u} k H'} (e : V ≃ₗ[k] V')
  (he : ∀ v, μ.toLinearMap.lTensor V' (V'.coact (e v)) =
    e.toLinearMap.rTensor C (ν.toLinearMap.lTensor V (V.coact v)))
  (hμ : Function.Injective μ)

/-- Pullback of sections along an induced map over one base, as a map of bundles on it. -/
def inducedHom : associatedBundle f π α hα V ⟶ associatedBundle f π₁ α₁ hα₁ V' :=
  inducedPullback f f π π₁ α hα α₁ hα₁ (𝟙 Y) (Category.id_comp f) q hq μ ν hequiv e.toLinearMap
    he hμ ≫ (Scheme.Modules.pushforwardId Y).hom.app _

/-- On sections it is `s ↦ e ∘ s ∘ q`. -/
theorem inducedHom_app (U : Y.Opens) (s : equivariantSections f π α hα V U) :
    Subtype.val (p := fun x => x ∈ equivariantSections f π₁ α₁ hα₁ V' U)
      ((inducedHom f π π₁ α hα α₁ hα₁ q hq μ ν hequiv e he hμ).app U s) =
      TensorProduct.map (totalPullback f f π π₁ (𝟙 Y) (Category.id_comp f) q hq U).toLinearMap
        e.toLinearMap s.1 :=
  rfl

/-- **The bundle of an induced torsor on the same base** is that of the restricted
representation. -/
theorem isIso_inducedHom (hT : IsTorsorAction f π α hα) (hT₁ : IsTorsorAction f π₁ α₁ hα₁) :
    IsIso (inducedHom f π π₁ α hα α₁ hα₁ q hq μ ν hequiv e he hμ) := by
  let β := inducedHom f π π₁ α hα α₁ hα₁ q hq μ ν hequiv e he hμ
  let B : {U : Y.Opens // IsAffineOpen U} → Opens Y := Subtype.val
  have hB : Opens.IsBasis (Set.range B) := by
    have : Set.range B = {U : Y.Opens | IsAffineOpen U} := Subtype.range_val
    rw [this]
    exact Y.isBasis_affineOpens
  let F : TopCat.Sheaf Ab Y := ⟨_, (associatedBundle f π α hα V).isSheaf⟩
  let G : TopCat.Sheaf Ab Y := ⟨_, (associatedBundle f π₁ α₁ hα₁ V').isSheaf⟩
  let βs : F ⟶ G := ⟨β.mapPresheaf⟩
  have : IsIso βs := TopCat.Sheaf.isIso_iff_isIso_basis hB fun i ↦ by
    obtain ⟨U, hU⟩ := i
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    let u := (equivariantRes f π₁ α₁ hα₁ V' (le_refl U)).comp
      (inducedSections f f π π₁ α hα α₁ hα₁ (𝟙 Y) (Category.id_comp f) q hq μ ν hequiv
        e.toLinearMap he hμ U)
    have hu := isBaseChangeMap_inducedSections f f π π₁ α hα α₁ hα₁ (𝟙 Y) (Category.id_comp f)
      q hq μ ν hequiv e he hμ hT hT₁ hU hU (le_refl U)
    have hr : ∀ r, ((𝟙 Y : Y ⟶ Y).appLE U U le_rfl).hom r = r := fun r ↦ by
      have e : (𝟙 Y : Y ⟶ Y).appLE U U le_rfl = 𝟙 Γ(Y, U) :=
        (Category.id_comp _).trans (Y.presheaf.map_id _)
      rw [e]
      rfl
    have hid : ((𝟙 Y : Y ⟶ Y).appLE U U le_rfl).hom.IsBaseChangeMap
        (AddMonoidHom.id (equivariantSections f π α hα V U)) :=
      { map_smul := fun r x ↦ congrArg (· • x) (hr r).symm
        existsUnique := fun Q _ _ v hv ↦
          ⟨{ v with map_smul' := fun r x ↦ (hv r x).trans (congrArg (· • v x) (hr r)) },
            fun _ ↦ rfl, fun w hw ↦ LinearMap.ext hw⟩ }
    have hres : ∀ x, equivariantRes f π₁ α₁ hα₁ V' (le_refl U) x = x := fun x ↦ Subtype.ext <| by
      change (totalRes f π₁ (le_refl U)).toLinearMap.rTensor V' x.1 = x.1
      rw [show totalRes f π₁ (le_refl U) = AlgHom.id k _ from AlgHom.ext fun a ↦ overMap_id a,
        AlgHom.toLinearMap_id, LinearMap.rTensor_id, LinearMap.id_apply]
    let w : equivariantSections f π α hα V U →ₗ[Γ(Y, U)] equivariantSections f π₁ α₁ hα₁ V' U :=
      { toFun := β.app U
        map_add' := map_add _
        map_smul' := Scheme.Modules.Hom.app_smul β }
    exact hid.bijective_of_comp hu w fun x ↦ (hres _).symm
  have : IsIso ((Scheme.Modules.toPresheaf Y).map β) :=
    Functor.map_isIso (TopCat.Sheaf.forget Ab Y) βs
  exact isIso_of_reflects_iso β (Scheme.Modules.toPresheaf Y)

section Natural

variable {W : FDComod.{u, u} k H} {W' : FDComod.{u, u} k H'} (e' : W ≃ₗ[k] W')
  (he' : ∀ v, μ.toLinearMap.lTensor W' (W'.coact (e' v)) =
    e'.toLinearMap.rTensor C (ν.toLinearMap.lTensor W (W.coact v)))

/-- The isomorphisms are natural in the representations. -/
theorem inducedHom_natural (φ : V ⟶ W) (φ' : V' ⟶ W')
    (hφ : e'.toLinearMap ∘ₗ FDComod.Hom.toLinearMap φ =
      FDComod.Hom.toLinearMap φ' ∘ₗ e.toLinearMap) :
    (associatedBundleFunctor f π α hα).map φ ≫
        inducedHom f π π₁ α hα α₁ hα₁ q hq μ ν hequiv e' he' hμ =
      inducedHom f π π₁ α hα α₁ hα₁ q hq μ ν hequiv e he hμ ≫
        (associatedBundleFunctor f π₁ α₁ hα₁).map φ' := by
  refine Scheme.Modules.hom_ext _ _ fun U ↦ ?_
  ext s
  refine Subtype.ext ?_
  change TensorProduct.map
      (totalPullback f f π π₁ (𝟙 Y) (Category.id_comp f) q hq U).toLinearMap e'.toLinearMap
      ((FDComod.Hom.toLinearMap φ).lTensor _ (Subtype.val s)) =
    (FDComod.Hom.toLinearMap φ').lTensor _ (TensorProduct.map
      (totalPullback f f π π₁ (𝟙 Y) (Category.id_comp f) q hq U).toLinearMap e.toLinearMap
      (Subtype.val s))
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.map_comp_lTensor, hφ,
    LinearMap.lTensor_comp_map]

end Natural

section BaseChange

variable {Z Q Q₁ : Scheme.{u}} (f' : Z ⟶ Spec (.of k)) (ρ : Q ⟶ Z) (ρ₁ : Q₁ ⟶ Z)
  (β : pullback (ρ ≫ f') (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ Q)
  (hβ : β ≫ ρ = pullback.fst _ _ ≫ ρ)
  (β₁ : pullback (ρ₁ ≫ f') (Spec.map (CommRingCat.ofHom (algebraMap k H'))) ⟶ Q₁)
  (hβ₁ : β₁ ≫ ρ₁ = pullback.fst _ _ ≫ ρ₁)
  (r : Q₁ ⟶ Q) (hr : r ≫ ρ = ρ₁ ≫ 𝟙 Z)
  (hequiv' : changeFactor (ρ₁ ≫ f') μ ≫ β₁ ≫ r =
    inducedProductMap f' f' ρ ρ₁ (𝟙 Z) (Category.id_comp f') r hr ν ≫ β)
  (t : Z ⟶ Y) (ht : t ≫ f = f') (p : Q ⟶ P) (hp : p ≫ π = ρ ≫ t)
  (p₁ : Q₁ ⟶ P₁) (hp₁ : p₁ ≫ π₁ = ρ₁ ≫ t) (hcomm : r ≫ p = p₁ ≫ q)
  (hequivp : β ≫ p = productMap f f' π ρ t ht p hp ≫ α)
  (hequivp₁ : β₁ ≫ p₁ = productMap f f' π₁ ρ₁ t ht p₁ hp₁ ≫ α₁)

include hcomm in
/-- The isomorphisms commute with the comparison maps along maps of both torsors. -/
theorem inducedHom_comparison :
    (Scheme.Modules.pullback t).map (inducedHom f π π₁ α hα α₁ hα₁ q hq μ ν hequiv e he hμ) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _).symm
          ((associatedBundleComparison f f' π₁ ρ₁ α₁ hα₁ β₁ hβ₁ t ht p₁ hp₁ hequivp₁).app V') =
      ((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv _ _).symm
          ((associatedBundleComparison f f' π ρ α hα β hβ t ht p hp hequivp).app V) ≫
        inducedHom f' ρ ρ₁ β hβ β₁ hβ₁ r hr μ ν hequiv' e he hμ := by
  refine ((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv_naturality_left_symm
    _ _).symm.trans ((congrArg _ (Scheme.Modules.hom_ext _ _ fun U ↦ ?_)).trans
      ((Scheme.Modules.pullbackPushforwardAdjunction t).homEquiv_naturality_right_symm _ _))
  ext s
  refine Subtype.ext ?_
  change (totalPullback f f' π₁ ρ₁ t ht p₁ hp₁ U).toLinearMap.rTensor V'
      (TensorProduct.map (totalPullback f f π π₁ (𝟙 Y) (Category.id_comp f) q hq U).toLinearMap
        e.toLinearMap (Subtype.val s)) =
    TensorProduct.map
      (totalPullback f' f' ρ ρ₁ (𝟙 Z) (Category.id_comp f') r hr (t ⁻¹ᵁ U)).toLinearMap
      e.toLinearMap ((totalPullback f f' π ρ t ht p hp U).toLinearMap.rTensor V (Subtype.val s))
  generalize Subtype.val s = z
  induction z using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, map_zero, map_zero]
    exact map_zero _
  | add x y hx hy =>
    rw [map_add, map_add, map_add]
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) hx hy)
  | tmul a v =>
    exact congrArg (fun x : totalSections f' ρ₁ (t ⁻¹ᵁ U) => x ⊗ₜ[k] e v)
      (overMap_square (z₁ := π₁ ≫ f) (z₂ := ρ ≫ f') q
        (by rw [reassoc_of% hq]) p₁ (by rw [reassoc_of% hp₁, ht]) p
        (by rw [reassoc_of% hp, ht]) r (by rw [reassoc_of% hr]) hcomm.symm
        _ _ _ _ a)

end BaseChange

end ClassicalLanglands
