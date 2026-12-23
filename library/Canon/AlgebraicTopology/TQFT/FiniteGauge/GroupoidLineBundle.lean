import Canon.AlgebraicTopology.SingularHomology.Chains
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Bundle
import Canon.AlgebraicTopology.TQFT.Equivariant.Basic
import Canon.AlgebraicTopology.TQFT.PushPull
import Canon.AlgebraicTopology.TQFT.FiniteGauge.MetrizedLine
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Comma.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RepresentationTheory.Basic
import Canon.AlgebraicTopology.TQFT.Morse
import Mathlib.CategoryTheory.Groupoid

open CategoryTheory

universe u₂ v₂ w

noncomputable section

namespace CategoryTheory.Groupoid

open TensorProduct

structure MultiplicativeLineBundle (N : Type u₂) [Groupoid.{v₂} N] where
  line : ∀ {X Y : N}, (X ⟶ Y) → MetrizedLine.{w}
  mul : ∀ {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}, f ≫ g = h →
    (line f ⊗[ℂ] line g) ≃ₗ[ℂ] line h
  norm_mul : ∀ {X Y Z : N} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) (a : line f)
    (b : line g), ‖mul e (a ⊗ₜ b)‖ = ‖a‖ * ‖b‖
  mul_assoc : ∀ {W X Y Z : N} {f : W ⟶ X} {g : X ⟶ Y} {h : Y ⟶ Z} {fg : W ⟶ Y} {gh : X ⟶ Z}
    {fgh : W ⟶ Z} (efg : f ≫ g = fg) (egh : g ≫ h = gh) (e₁ : fg ≫ h = fgh) (e₂ : f ≫ gh = fgh)
    (a : line f) (b : line g) (c : line h),
    mul e₁ (mul efg (a ⊗ₜ b) ⊗ₜ c) = mul e₂ (a ⊗ₜ mul egh (b ⊗ₜ c))
  unit : ∀ X : N, line (𝟙 X)
  mul_unit_left : ∀ {X Y : N} (f : X ⟶ Y) (a : line f), mul (Category.id_comp f) (unit X ⊗ₜ a) = a
  mul_unit_right : ∀ {X Y : N} (f : X ⟶ Y) (a : line f),
    mul (Category.comp_id f) (a ⊗ₜ unit Y) = a

end CategoryTheory.Groupoid
