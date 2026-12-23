import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.Picard.Functor.BundleClassOf

/-!
# Pullback of line bundles and change of base of classes

Over affine opens the sections of a pullback are the base change of the sections, so the class on
the charts of the pullback of a line bundle along `X × Spec R' → X × Spec R` is the change of base
of its class.

## Main results

* `RingHom.IsBaseChangeMap.exists_tensorEquiv`.
* `ClassicalLanglands.Picard.TwoChartCover.bundleClass_pullback`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open MonoidalCategory CartesianMonoidalCategory
open scoped TensorProduct

noncomputable section

/-- A base change map between modules over rings identified with `B` and `B'` is a base change
from `B` to `B'`. -/
theorem RingHom.IsBaseChangeMap.exists_tensorEquiv {B B' Γ₁ Γ₂ M N : Type u} [CommRing B]
    [CommRing B'] [Algebra B B'] [CommRing Γ₁] [CommRing Γ₂] [AddCommGroup M] [AddCommGroup N]
    [Module Γ₁ M] [Module Γ₂ N] [Module B M] [Module B' N] {φ : Γ₁ →+* Γ₂} {u : M →+ N}
    (hu : φ.IsBaseChangeMap u) (α : B ≃+* Γ₁) (β : B' ≃+* Γ₂)
    (h : ∀ b, φ (α b) = β (algebraMap B B' b)) (hM : ∀ (b : B) (m : M), b • m = α b • m)
    (hN : ∀ (c : B') (n : N), c • n = β c • n) :
    ∃ e : B' ⊗[B] M ≃ₗ[B'] N, ∀ c m, e (c ⊗ₜ m) = c • u m := by
  let := Module.compHom N (algebraMap B B')
  have : IsScalarTower B B' N := .of_algebraMap_smul fun _ _ ↦ rfl
  have hu' : (algebraMap B B').IsBaseChangeMap u :=
    hu.of_addEquiv α.symm β.symm
      (fun r ↦ β.injective (by rw [← h, α.apply_symm_apply, β.apply_symm_apply]))
      (AddEquiv.refl M) (AddEquiv.refl N) (fun r m ↦ by simp [hM]) (fun r n ↦ by simp [hN])
      fun _ ↦ rfl
  let f : M →ₗ[B] N := { u with map_smul' := fun b m ↦ hu'.map_smul b m }
  have hf : IsBaseChange B' f := hu'.isBaseChange rfl f fun _ ↦ rfl
  exact ⟨hf.equiv, fun c m ↦ hf.equiv_tmul c m⟩

namespace ClassicalLanglands.Picard.TwoChartCover

open Scheme.Modules TwoChartCurve.Bundle

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom] (C : TwoChartCover X.hom) {R : Type u} [CommRing R] [Algebra k R]

/-- The class of a pullback is the change of base of the class. -/
theorem bundleClass_pullback (R' : Type u) [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] (L : (X ⊗ specOver k R).left.LineBundle) :
    C.bundleClass ((Scheme.LineBundle.pullback
        (X ◁ specOverMap (IsScalarTower.toAlgHom k R R')).left).obj L) =
      TwoChartCurve.BundleClass.baseChange R' (C.bundleClass L) := by
  let φ := IsScalarTower.toAlgHom k R R'
  let g := (X ◁ specOverMap φ).left
  let M := C.model R
  let M' := C.model R'
  have := L.2.isQuasicoherent
  have halg : ∀ (A : Type u) [CommRing A] [Algebra k A] (z : R ⊗[k] A),
      Algebra.TensorProduct.map φ (AlgHom.id k A) z =
        (letI := chartAlgebra (k := k) (R := R) R' A; algebraMap (R ⊗[k] A) (R' ⊗[k] A) z) := by
    intro A _ _ z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | tmul r a => rfl
  let B := M.toBundle L.1 L.2
  let B' := M'.toBundle ((Scheme.Modules.pullback g).obj L.1) (L.2.pullback g)
  let := chartAlgebra (k := k) (R := R) R' C.toTwoChartCurve.A₀
  let := chartAlgebra (k := k) (R := R) R' C.toTwoChartCurve.A₁
  let := chartAlgebra (k := k) (R := R) R' C.toTwoChartCurve.A
  let := Module.compHom Γ(L.1, M.U₀) M.e₀.toRingHom
  let := Module.compHom Γ((Scheme.Modules.pullback g).obj L.1, M'.U₀) M'.e₀.toRingHom
  let := Module.compHom Γ(L.1, M.U₁) M.e₁.toRingHom
  let := Module.compHom Γ((Scheme.Modules.pullback g).obj L.1, M'.U₁) M'.e₁.toRingHom
  let := Module.compHom Γ(L.1, M.U₀ ⊓ M.U₁) M.e.toRingHom
  let := Module.compHom Γ((Scheme.Modules.pullback g).obj L.1, M'.U₀ ⊓ M'.U₁) M'.e.toRingHom
  obtain ⟨e₀, he₀⟩ := (isBaseChangeMap_pullbackSection g L.1 M.isAffineOpen₀ M'.isAffineOpen₀
    (C.preimage_model_U₀ φ).ge).exists_tensorEquiv M.e₀ M'.e₀
      (fun z ↦ (C.appLE_model_e₀ φ z).trans (congrArg M'.e₀ (halg _ z)))
      (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  obtain ⟨e₁, he₁⟩ := (isBaseChangeMap_pullbackSection g L.1 M.isAffineOpen₁ M'.isAffineOpen₁
    (C.preimage_model_U₁ φ).ge).exists_tensorEquiv M.e₁ M'.e₁
      (fun z ↦ (C.appLE_model_e₁ φ z).trans (congrArg M'.e₁ (halg _ z)))
      (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  obtain ⟨e, he⟩ := (isBaseChangeMap_pullbackSection g L.1 M.isAffineOpen M'.isAffineOpen
    (C.preimage_model_U₀_inf_U₁ φ).ge).exists_tensorEquiv M.e M'.e
      (fun z ↦ (C.appLE_model_e φ z).trans (congrArg M'.e (halg _ z)))
      (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  refine Eq.symm (TwoChartCurve.BundleClass.mk_eq_mk_iff.2 ⟨(⟨e₀, e₁, e,
    forall_apply_eq_of_tmul (e.toLinearMap.toAddMonoidHom.comp (B.baseChange R').ι₀.toAddMonoidHom)
      (B'.ι₀.toAddMonoidHom.comp e₀.toLinearMap.toAddMonoidHom) fun c m ↦ ?_,
    forall_apply_eq_of_tmul (e.toLinearMap.toAddMonoidHom.comp (B.baseChange R').ι₁.toAddMonoidHom)
      (B'.ι₁.toAddMonoidHom.comp e₁.toLinearMap.toAddMonoidHom) fun c m ↦ ?_⟩ :
    TwoChartCurve.Bundle.Iso (B.baseChange R') B')⟩)
  · change e (C.toTwoChartCurve.res₀ R' c ⊗ₜ[R ⊗[k] C.toTwoChartCurve.A] B.ι₀ m) =
      B'.ι₀ (e₀ (c ⊗ₜ m))
    refine (he _ _).trans (Eq.trans ?_ ((congrArg B'.ι₀ (he₀ c m)).trans
      (B'.map_smul₀ c _)).symm)
    refine congrArg (C.toTwoChartCurve.res₀ R' c • ·) ?_
    change pullbackSectionHom g L.1 _ (L.1.res inf_le_left m) =
      ((Scheme.Modules.pullback g).obj L.1).res inf_le_left (pullbackSectionHom g L.1 _ m)
    exact (pullbackSection_res L.1 _ _ _).trans (res_pullbackSection L.1 _ _ _).symm
  · change e (C.toTwoChartCurve.res₁ R' c ⊗ₜ[R ⊗[k] C.toTwoChartCurve.A] B.ι₁ m) =
      B'.ι₁ (e₁ (c ⊗ₜ m))
    refine (he _ _).trans (Eq.trans ?_ ((congrArg B'.ι₁ (he₁ c m)).trans
      (B'.map_smul₁ c _)).symm)
    refine congrArg (C.toTwoChartCurve.res₁ R' c • ·) ?_
    change pullbackSectionHom g L.1 _ (L.1.res inf_le_right m) =
      ((Scheme.Modules.pullback g).obj L.1).res inf_le_right (pullbackSectionHom g L.1 _ m)
    exact (pullbackSection_res L.1 _ _ _).trans (res_pullbackSection L.1 _ _ _).symm

end ClassicalLanglands.Picard.TwoChartCover
