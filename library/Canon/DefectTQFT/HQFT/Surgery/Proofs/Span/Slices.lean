/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# A map of tensor products with all slices in two subspaces

A linear map `A ⊗ B → A' ⊗ B'` of finite-dimensional spaces, whose slices lie in subspaces `U` of
`A → A'` and `U'` of `B → B'`, lies in the image of `U ⊗ U'`.

## Main results

* `ShortProofs.SurgeryHQFT.injective_homTensor`: the image is a faithful one.
* `ShortProofs.SurgeryHQFT.mem_range_homTensor`: the criterion by slices.
-/

open scoped TensorProduct

universe w

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k]

/-- A tensor whose contractions with a separating set of functionals vanish is zero. -/
theorem eq_zero_of_contract {P G : Type*} [AddCommGroup P] [Module k P] [AddCommGroup G]
    [Module k G] [Module.Finite k G] {s : Set (Module.Dual k G)}
    (hs : ∀ g, (∀ θ ∈ s, θ g = 0) → g = 0) (z : P ⊗[k] G)
    (h : ∀ θ ∈ s, TensorProduct.rid k P (TensorProduct.map LinearMap.id θ z) = 0) : z = 0 := by
  classical
  let b := Module.finBasis k G
  have top : Submodule.span k s = ⊤ := by
    have hbot : (Submodule.span k s).dualCoannihilator = ⊥ :=
      eq_bot_iff.2 fun g hg => (Submodule.mem_bot k).2 (hs g fun θ hθ =>
        (Submodule.mem_dualCoannihilator g).1 hg θ (Submodule.subset_span hθ))
    refine Submodule.eq_top_of_finrank_eq ?_
    have hr := Subspace.finrank_add_finrank_dualCoannihilator_eq (Submodule.span k s)
    rw [hbot, finrank_bot, add_zero] at hr
    rw [hr, Subspace.dual_finrank_eq]
  -- every functional contracts it to zero
  have all : ∀ θ : Module.Dual k G,
      TensorProduct.rid k P (TensorProduct.map LinearMap.id θ z) = 0 := fun θ => by
    have hθ : θ ∈ Submodule.span k s := top ▸ Submodule.mem_top
    induction hθ using Submodule.span_induction with
    | mem θ hθ => exact h θ hθ
    | zero => simp
    | add p q _ _ hp hq => simp [TensorProduct.map_add_right, hp, hq]
    | smul a p _ hp => simp [TensorProduct.map_smul_right, hp]
  refine (TensorProduct.equivFinsuppOfBasisRight b).injective ?_
  rw [map_zero]
  ext i
  refine Eq.trans ?_ (all (b.coord i))
  clear h all
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, Finsupp.add_apply, hp, hq]
  | tmul p q => simp

variable {A A' B B' : Type*} [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A']
  [AddCommGroup B] [Module k B] [AddCommGroup B'] [Module k B']

/-- Two subspaces of linear maps as maps of the tensor products. -/
def homTensor (U : Submodule k (A →ₗ[k] A')) (U' : Submodule k (B →ₗ[k] B')) :
    U ⊗[k] U' →ₗ[k] (A ⊗[k] B →ₗ[k] A' ⊗[k] B') :=
  TensorProduct.homTensorHomMap (RingHom.id k) A B A' B' ∘ₗ TensorProduct.map U.subtype U'.subtype

/-- The map of two linear maps. -/
@[simp]
theorem homTensor_tmul (U : Submodule k (A →ₗ[k] A')) (U' : Submodule k (B →ₗ[k] B')) (f : U)
    (g : U') : homTensor U U' (f ⊗ₜ g) = TensorProduct.map (f : A →ₗ[k] A') (g : B →ₗ[k] B') :=
  rfl

variable [Module.Finite k A] [Module.Finite k A'] [Module.Finite k B] [Module.Finite k B']

omit [Module.Finite k A'] [Module.Finite k B'] in
/-- Subspaces of linear maps tensor faithfully. -/
theorem injective_homTensor (U : Submodule k (A →ₗ[k] A')) (U' : Submodule k (B →ₗ[k] B')) :
    Function.Injective (homTensor U U') := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨p', hp'⟩ := U'.subtype.exists_leftInverse_of_injective U'.ker_subtype
  have h : Function.Injective (TensorProduct.map U.subtype U'.subtype) :=
    Function.LeftInverse.injective (g := TensorProduct.map p p') fun t => by
      rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hp, hp', TensorProduct.map_id]
      rfl
  rw [homTensor, ← homTensorHomEquiv_toLinearMap]
  exact (homTensorHomEquiv k A B A' B').injective.comp h

/-- **A map whose slices lie in two subspaces comes from their tensor product.** -/
theorem mem_range_homTensor (U : Submodule k (A →ₗ[k] A')) (U' : Submodule k (B →ₗ[k] B'))
    (T : A ⊗[k] B →ₗ[k] A' ⊗[k] B')
    (h₁ : ∀ (y : B) (ξ : Module.Dual k B'), (TensorProduct.rid k A').toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id ξ ∘ₗ T ∘ₗ (TensorProduct.mk k A B).flip y ∈ U)
    (h₂ : ∀ (a : A) (η : Module.Dual k A'), (TensorProduct.lid k B').toLinearMap ∘ₗ
      TensorProduct.map η LinearMap.id ∘ₗ T ∘ₗ TensorProduct.mk k A B a ∈ U') :
    T ∈ LinearMap.range (homTensor U U') := by
  obtain ⟨p, hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  obtain ⟨p', hp'⟩ := U'.subtype.exists_leftInverse_of_injective U'.ker_subtype
  obtain ⟨t, rfl⟩ := (homTensorHomEquiv k A B A' B').surjective T
  -- the slices are contractions of the tensor
  have s₁ : ∀ (t : (A →ₗ[k] A') ⊗[k] (B →ₗ[k] B')) y ξ,
      (TensorProduct.rid k A').toLinearMap ∘ₗ TensorProduct.map LinearMap.id ξ ∘ₗ
        homTensorHomEquiv k A B A' B' t ∘ₗ (TensorProduct.mk k A B).flip y =
      TensorProduct.rid k (A →ₗ[k] A')
        (TensorProduct.map LinearMap.id (ξ ∘ₗ LinearMap.applyₗ y) t) := by
    intro t y ξ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
    | tmul f g => ext a; simp
  have s₂ : ∀ (t : (A →ₗ[k] A') ⊗[k] (B →ₗ[k] B')) a η,
      (TensorProduct.lid k B').toLinearMap ∘ₗ TensorProduct.map η LinearMap.id ∘ₗ
        homTensorHomEquiv k A B A' B' t ∘ₗ TensorProduct.mk k A B a =
      TensorProduct.rid k (B →ₗ[k] B') (TensorProduct.map LinearMap.id (η ∘ₗ LinearMap.applyₗ a)
        (TensorProduct.comm k _ _ t)) := by
    intro t a η
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, ha, hb]
    | tmul f g => ext b; simp
  have sep₁ : ∀ g : B →ₗ[k] B', (∀ θ ∈ {θ : Module.Dual k (B →ₗ[k] B') |
      ∃ y ξ, θ = ξ ∘ₗ LinearMap.applyₗ y}, θ g = 0) → g = 0 := fun g hg =>
    LinearMap.ext fun y => (Module.forall_dual_apply_eq_zero_iff k _).1 fun ξ =>
      hg _ ⟨y, ξ, rfl⟩
  have sep₂ : ∀ f : A →ₗ[k] A', (∀ θ ∈ {θ : Module.Dual k (A →ₗ[k] A') |
      ∃ a η, θ = η ∘ₗ LinearMap.applyₗ a}, θ f = 0) → f = 0 := fun f hf =>
    LinearMap.ext fun a => (Module.forall_dual_apply_eq_zero_iff k _).1 fun η =>
      hf _ ⟨a, η, rfl⟩
  have fix₁ : ∀ f ∈ U, U.subtype (p f) = f := fun f hf =>
    congrArg U.subtype (LinearMap.congr_fun hp ⟨f, hf⟩)
  have fix₂ : ∀ f ∈ U', U'.subtype (p' f) = f := fun f hf =>
    congrArg U'.subtype (LinearMap.congr_fun hp' ⟨f, hf⟩)
  have e₁ : TensorProduct.map (U.subtype ∘ₗ p) LinearMap.id t = t := by
    refine sub_eq_zero.1 (eq_zero_of_contract sep₁ _ ?_)
    rintro _ ⟨y, ξ, rfl⟩
    have hm : ∀ t, TensorProduct.rid k (A →ₗ[k] A') (TensorProduct.map LinearMap.id
        (ξ ∘ₗ LinearMap.applyₗ y) (TensorProduct.map (U.subtype ∘ₗ p) LinearMap.id t)) =
        U.subtype (p (TensorProduct.rid k (A →ₗ[k] A')
          (TensorProduct.map LinearMap.id (ξ ∘ₗ LinearMap.applyₗ y) t))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul f g => simp
    rw [map_sub, map_sub, hm, sub_eq_zero]
    exact fix₁ _ (s₁ t y ξ ▸ h₁ y ξ)
  have e₂ : TensorProduct.map LinearMap.id (U'.subtype ∘ₗ p') t = t := by
    refine (TensorProduct.comm k _ _).injective (sub_eq_zero.1 (eq_zero_of_contract sep₂ _ ?_))
    rintro _ ⟨a, η, rfl⟩
    have hm : ∀ t, TensorProduct.rid k (B →ₗ[k] B') (TensorProduct.map LinearMap.id
        (η ∘ₗ LinearMap.applyₗ a) (TensorProduct.comm k _ _
          (TensorProduct.map LinearMap.id (U'.subtype ∘ₗ p') t))) =
        U'.subtype (p' (TensorProduct.rid k (B →ₗ[k] B')
          (TensorProduct.map LinearMap.id (η ∘ₗ LinearMap.applyₗ a)
            (TensorProduct.comm k _ _ t)))) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | tmul f g => simp
    rw [map_sub, map_sub, hm, sub_eq_zero]
    exact fix₂ _ (s₂ t a η ▸ h₂ a η)
  refine ⟨TensorProduct.map p p' t, ?_⟩
  show TensorProduct.homTensorHomMap (RingHom.id k) A B A' B'
    (TensorProduct.map U.subtype U'.subtype (TensorProduct.map p p' t)) = _
  rw [← LinearMap.comp_apply (f := TensorProduct.map U.subtype U'.subtype),
    ← TensorProduct.map_comp, show TensorProduct.map (U.subtype ∘ₗ p) (U'.subtype ∘ₗ p') =
      TensorProduct.map (U.subtype ∘ₗ p) LinearMap.id ∘ₗ
        TensorProduct.map LinearMap.id (U'.subtype ∘ₗ p') by rw [← TensorProduct.map_comp]; rfl,
    LinearMap.comp_apply, e₂, e₁, homTensorHomEquiv_apply]

end ShortProofs.SurgeryHQFT

end
