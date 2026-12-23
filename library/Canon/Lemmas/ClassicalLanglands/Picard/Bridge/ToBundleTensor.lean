import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.ToBundle
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.TensorIso

/-!
# Bundles of tensor products of line bundles

Taking bundles on two charts carries the structure sheaf to the structure bundle and tensor
products of line bundles to tensor products of bundles.

## Main results

* `Scheme.Modules.exists_tensorSectionEquiv`.
* `ClassicalLanglands.Picard.TwoChartCurve.Model.nonempty_toBundle_tensor_iso`,
  `nonempty_toBundle_unit_iso`.
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open scoped TensorProduct

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (L L' : X.Modules)

/-- The sections of a tensor product on an affine open are the tensor product of the sections over
any ring identified with the functions there. -/
theorem exists_tensorSectionEquiv [L.IsQuasicoherent] [L'.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) {A : Type u} [CommRing A] (e : A ≃+* Γ(X, U)) [Module A Γ(L, U)]
    [Module A Γ(L', U)] [Module A Γ(tensorObj L L', U)]
    (hP : ∀ (a : A) (p : Γ(L, U)), a • p = e a • p)
    (hQ : ∀ (a : A) (q : Γ(L', U)), a • q = e a • q)
    (hT : ∀ (a : A) (t : Γ(tensorObj L L', U)), a • t = e a • t) :
    ∃ f : Γ(L, U) ⊗[A] Γ(L', U) ≃ₗ[A] Γ(tensorObj L L', U),
      ∀ m n, f (m ⊗ₜ n) = tensorProductSection L L' U (m ⊗ₜ n) := by
  let φ : Γ(L, U) ⊗[A] Γ(L', U) →+ Γ(L, U) ⊗[Γ(X, U)] Γ(L', U) :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun p ↦ AddMonoidHom.mk' (fun q ↦ p ⊗ₜ[Γ(X, U)] q)
        (TensorProduct.tmul_add p))
        fun p p' ↦ AddMonoidHom.ext (TensorProduct.add_tmul p p'))
      fun a p q ↦ by
        change (a • p) ⊗ₜ[Γ(X, U)] q = p ⊗ₜ[Γ(X, U)] (a • q)
        rw [hP, hQ, TensorProduct.smul_tmul]
  let ψ : Γ(L, U) ⊗[Γ(X, U)] Γ(L', U) →+ Γ(L, U) ⊗[A] Γ(L', U) :=
    TensorProduct.liftAddHom
      (AddMonoidHom.mk' (fun p ↦ AddMonoidHom.mk' (fun q ↦ p ⊗ₜ[A] q) (TensorProduct.tmul_add p))
        fun p p' ↦ AddMonoidHom.ext (TensorProduct.add_tmul p p'))
      fun b p q ↦ by
        obtain ⟨a, rfl⟩ := e.surjective b
        change (e a • p) ⊗ₜ[A] q = p ⊗ₜ[A] (e a • q)
        rw [← hP, ← hQ, TensorProduct.smul_tmul]
  have h : Function.Bijective φ := Function.bijective_iff_has_inverse.2
    ⟨ψ, ClassicalLanglands.Picard.forall_apply_eq_of_tmul (ψ.comp φ) (.id _) fun _ _ ↦ rfl,
      ClassicalLanglands.Picard.forall_apply_eq_of_tmul (φ.comp ψ) (.id _) fun _ _ ↦ rfl⟩
  refine ⟨LinearEquiv.ofBijective
    ({ __ := (tensorProductSection L L' U).comp φ
       map_smul' := fun a z ↦ ?_ } : Γ(L, U) ⊗[A] Γ(L', U) →ₗ[A] Γ(tensorObj L L', U))
    ((bijective_tensorProductSection L L' hU).comp h), fun _ _ ↦ rfl⟩
  change tensorProductSection L L' U (φ (a • z)) = a • tensorProductSection L L' U (φ z)
  rw [hT, ← tensorProductSection_smul]
  congr 1
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]
  | tmul p q =>
    change (a • p) ⊗ₜ[Γ(X, U)] q = e a • p ⊗ₜ[Γ(X, U)] q
    rw [hP, TensorProduct.smul_tmul']

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.Picard.TwoChartCurve.Model

variable {k : Type u} [Field k] {C : TwoChartCurve k} {R : Type u} [CommRing R] [Algebra k R]
  {Y : Scheme.{u}} (M : C.Model R Y) {L L' : Y.Modules}

open Scheme.Modules in
/-- The bundle of a tensor product is the tensor product of the bundles. -/
theorem nonempty_toBundle_tensor_iso (hL : L.IsInvertible) (hL' : L'.IsInvertible)
    (h : (tensorObj L L').IsInvertible) :
    Nonempty (Bundle.Iso ((M.toBundle L hL).tensor (M.toBundle L' hL'))
      (M.toBundle (tensorObj L L') h)) := by
  have := hL.isQuasicoherent
  have := hL'.isQuasicoherent
  let B := M.toBundle L hL
  let B' := M.toBundle L' hL'
  let T := M.toBundle (tensorObj L L') h
  let : Module (R ⊗[k] C.A₀) Γ(L, M.U₀) := B.moduleChart₀
  let : Module (R ⊗[k] C.A₁) Γ(L, M.U₁) := B.moduleChart₁
  let : Module (R ⊗[k] C.A) Γ(L, M.U₀ ⊓ M.U₁) := B.moduleChart
  let : Module (R ⊗[k] C.A₀) Γ(L', M.U₀) := B'.moduleChart₀
  let : Module (R ⊗[k] C.A₁) Γ(L', M.U₁) := B'.moduleChart₁
  let : Module (R ⊗[k] C.A) Γ(L', M.U₀ ⊓ M.U₁) := B'.moduleChart
  let : Module (R ⊗[k] C.A₀) Γ(tensorObj L L', M.U₀) := T.moduleChart₀
  let : Module (R ⊗[k] C.A₁) Γ(tensorObj L L', M.U₁) := T.moduleChart₁
  let : Module (R ⊗[k] C.A) Γ(tensorObj L L', M.U₀ ⊓ M.U₁) := T.moduleChart
  obtain ⟨f₀, hf₀⟩ := exists_tensorSectionEquiv L L' M.isAffineOpen₀ M.e₀
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  obtain ⟨f₁, hf₁⟩ := exists_tensorSectionEquiv L L' M.isAffineOpen₁ M.e₁
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  obtain ⟨f, hf⟩ := exists_tensorSectionEquiv L L' M.isAffineOpen M.e
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl
  exact ⟨{
    equiv₀ := f₀
    equiv₁ := f₁
    equiv := f
    equiv_ι₀ := forall_apply_eq_of_tmul (f.toLinearMap.toAddMonoidHom.comp
        (B.tensor B').ι₀.toAddMonoidHom) (T.ι₀.toAddMonoidHom.comp f₀.toLinearMap.toAddMonoidHom)
      fun m n ↦ (hf _ _).trans ((res_tensorProductSection_tmul L L' inf_le_left m n).symm.trans
        (congrArg ((tensorObj L L').res inf_le_left) (hf₀ m n).symm))
    equiv_ι₁ := forall_apply_eq_of_tmul (f.toLinearMap.toAddMonoidHom.comp
        (B.tensor B').ι₁.toAddMonoidHom) (T.ι₁.toAddMonoidHom.comp f₁.toLinearMap.toAddMonoidHom)
      fun m n ↦ (hf _ _).trans ((res_tensorProductSection_tmul L L' inf_le_right m n).symm.trans
        (congrArg ((tensorObj L L').res inf_le_right) (hf₁ m n).symm)) }⟩

/-- The bundle of the structure sheaf is the structure bundle. -/
theorem nonempty_toBundle_unit_iso
    (h : Scheme.Modules.IsInvertible (SheafOfModules.unit Y.ringCatSheaf : Y.Modules)) :
    Nonempty (Bundle.Iso (Bundle.trivial C R) (M.toBundle (SheafOfModules.unit _) h)) :=
  ⟨{equiv₀ := LinearEquiv.ofBijective
      ({ toFun := M.e₀, map_add' := map_add M.e₀, map_smul' := map_mul M.e₀ } :
        (Bundle.trivial C R).M₀ →ₗ[R ⊗[k] C.A₀] (M.toBundle (SheafOfModules.unit _) h).M₀)
      M.e₀.bijective
    equiv₁ := LinearEquiv.ofBijective
      ({ toFun := M.e₁, map_add' := map_add M.e₁, map_smul' := map_mul M.e₁ } :
        (Bundle.trivial C R).M₁ →ₗ[R ⊗[k] C.A₁] (M.toBundle (SheafOfModules.unit _) h).M₁)
      M.e₁.bijective
    equiv := LinearEquiv.ofBijective
      ({ toFun := M.e, map_add' := map_add M.e, map_smul' := map_mul M.e } :
        (Bundle.trivial C R).M →ₗ[R ⊗[k] C.A] (M.toBundle (SheafOfModules.unit _) h).M)
      M.e.bijective
    equiv_ι₀ := fun p ↦ (M.map_e₀ p).symm
    equiv_ι₁ := fun p ↦ (M.map_e₁ p).symm }⟩

end ClassicalLanglands.Picard.TwoChartCurve.Model
