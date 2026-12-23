import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.SpecificLimits.RCLike

open Filter Topology Bornology Complex
open scoped TensorProduct ZeroAtInfty

noncomputable section

namespace CStarAlgebra

structure Grading (A : Type*) [NonUnitalCStarAlgebra A] where
  toStarAlgEquiv : A ≃⋆ₐ[ℂ] A
  involutive : ∀ a, toStarAlgEquiv (toStarAlgEquiv a) = a

namespace Grading

variable {A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]

instance : CoeFun (Grading A) fun _ => A → A := ⟨fun α => α.toStarAlgEquiv⟩

def even (α : Grading A) : Submodule ℂ A where
  carrier := {a | α a = a}
  add_mem' {a b} ha hb := (map_add α.toStarAlgEquiv a b).trans (congrArg₂ (· + ·) ha hb)
  zero_mem' := map_zero α.toStarAlgEquiv
  smul_mem' c a ha := (map_smul α.toStarAlgEquiv c a).trans (congrArg (c • ·) ha)

def odd (α : Grading A) : Submodule ℂ A where
  carrier := {a | α a = -a}
  add_mem' {a b} ha hb :=
    (map_add α.toStarAlgEquiv a b).trans ((congrArg₂ (· + ·) ha hb).trans (neg_add a b).symm)
  zero_mem' := (map_zero α.toStarAlgEquiv).trans neg_zero.symm
  smul_mem' c a ha :=
    (map_smul α.toStarAlgEquiv c a).trans ((congrArg (c • ·) ha).trans (smul_neg c a))

def IsGradedHom (α : Grading A) (β : Grading B) (φ : A →⋆ₙₐ[ℂ] B) : Prop :=
  ∀ a, φ (α a) = β (φ a)

end Grading

variable {A B D : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  [NonUnitalCStarAlgebra D]

structure IsGradedTensorProduct (α : Grading A) (β : Grading B) (δ : Grading D)
    (ι : A ⊗[ℂ] B →ₗ[ℂ] D) : Prop where
  mul_tmul_of_even : ∀ (a a' : A) (b b' : B), a' ∈ α.even ∨ b ∈ β.even →
    ι (a ⊗ₜ b) * ι (a' ⊗ₜ b') = ι ((a * a') ⊗ₜ (b * b'))
  mul_tmul_of_odd : ∀ (a a' : A) (b b' : B), a' ∈ α.odd → b ∈ β.odd →
    ι (a ⊗ₜ b) * ι (a' ⊗ₜ b') = -ι ((a * a') ⊗ₜ (b * b'))
  star_tmul_of_even : ∀ (a : A) (b : B), a ∈ α.even ∨ b ∈ β.even →
    star (ι (a ⊗ₜ b)) = ι (star a ⊗ₜ star b)
  star_tmul_of_odd : ∀ a ∈ α.odd, ∀ b ∈ β.odd, star (ι (a ⊗ₜ b)) = -ι (star a ⊗ₜ star b)
  grading_tmul : ∀ (a : A) (b : B), δ (ι (a ⊗ₜ b)) = ι (α a ⊗ₜ β b)
  injective : Function.Injective ι
  dense_range : Dense (Set.range ι)

universe u v w

structure IsGradedSpatialTensorProduct {A : Type u} {B : Type v} {D : Type w}
    [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [NonUnitalCStarAlgebra D]
    (α : Grading A) (β : Grading B) (δ : Grading D) (ι : A ⊗[ℂ] B →ₗ[ℂ] D) : Prop
    extends IsGradedTensorProduct α β δ ι where
  norm_le : ∀ (D' : Type (max u v)) [NonUnitalCStarAlgebra D'] (ι' : A ⊗[ℂ] B →ₗ[ℂ] D'),
    (∀ (a a' : A) (b b' : B), a' ∈ α.even ∨ b ∈ β.even →
      ι' (a ⊗ₜ b) * ι' (a' ⊗ₜ b') = ι' ((a * a') ⊗ₜ (b * b'))) →
    (∀ (a a' : A) (b b' : B), a' ∈ α.odd → b ∈ β.odd →
      ι' (a ⊗ₜ b) * ι' (a' ⊗ₜ b') = -ι' ((a * a') ⊗ₜ (b * b'))) →
    (∀ (a : A) (b : B), a ∈ α.even ∨ b ∈ β.even →
      star (ι' (a ⊗ₜ b)) = ι' (star a ⊗ₜ star b)) →
    (∀ a ∈ α.odd, ∀ b ∈ β.odd, star (ι' (a ⊗ₜ b)) = -ι' (star a ⊗ₜ star b)) →
    Function.Injective ι' → ∀ x, ‖ι x‖ ≤ ‖ι' x‖

end CStarAlgebra

namespace ZeroAtInftyContinuousMap

def negGrading : CStarAlgebra.Grading C₀(ℝ, ℂ) where
  toStarAlgEquiv :=
    { toFun := fun f => f.comp (Homeomorph.neg ℝ).toCocompactMap
      invFun := fun f => f.comp (Homeomorph.neg ℝ).toCocompactMap
      left_inv := fun f => ext fun t => congrArg f (neg_neg t)
      right_inv := fun f => ext fun t => congrArg f (neg_neg t)
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      map_star' := fun _ => rfl
      map_smul' := fun _ _ => rfl }
  involutive f := ext fun t => congrArg f (neg_neg t)

def cayleyGenerator : C₀(ℝ, ℂ) where
  toFun x := 2 * I / (x - I)
  continuous_toFun := continuous_const.div (continuous_ofReal.sub continuous_const) fun x h => by
    have h' := congrArg Complex.im (sub_eq_zero.1 h)
    simp only [ofReal_im, I_im, zero_ne_one] at h'
  zero_at_infty' := by
    have h : Tendsto (fun x : ℝ => (x : ℂ) - I) (cocompact ℝ) (cobounded ℂ) :=
      (tendsto_sub_const_cobounded I).comp
        ((RCLike.tendsto_ofReal_cobounded_cobounded ℂ).mono_left Metric.cobounded_eq_cocompact.ge)
    have h' := (tendsto_inv₀_cobounded.comp h).const_mul (2 * I)
    rw [mul_zero] at h'
    exact h'.congr fun x => (div_eq_mul_inv _ _).symm

end ZeroAtInftyContinuousMap
