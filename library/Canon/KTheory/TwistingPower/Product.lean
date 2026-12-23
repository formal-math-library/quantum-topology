/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.KTheory.TwistedPairing.DegreeProduct
import Canon.KTheory.TwistingPower.Power
import Canon.Lemmas.KTheory.UnitalSections
import Canon.Lemmas.KTheory.UnitClass
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Exterior products of classes of a twisting

The frames of two twistings have products, which are frames of their exterior product.  So `k`
classes of a twisting of `X` have an exterior product, a class of its power on `X^k`.

## Main definitions

* `KTheory.Twisting.exteriorPairing t₁ t₂`: the product of frames.
* `KTheory.Twisting.powerProduct`: the exterior product of `k` classes.
-/

noncomputable section

open UniformSpace
open scoped TensorProduct

namespace KTheory

section operators

variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup H₂]
  [InnerProductSpace ℂ H₂]

variable (H₂) in
/-- The operators `A ⊗ 1`. -/
def leftOperators : (H₁ →L[ℂ] H₁) →ₐ[ℂ] (Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂)) :=
  AlgHom.ofLinearMap
    { toFun A := tensorOperator A 1
      map_add' _ _ := ext_tensorVectors fun v w => by simp [tensorOperator_apply]
      map_smul' _ _ := ext_tensorVectors fun v w => by simp [tensorOperator_apply] }
    tensorOperator_one fun _ _ => ext_tensorVectors fun v w => by simp [tensorOperator_apply]

variable (H₁) in
/-- The operators `1 ⊗ B`. -/
def rightOperators : (H₂ →L[ℂ] H₂) →ₐ[ℂ] (Completion (H₁ ⊗[ℂ] H₂) →L[ℂ] Completion (H₁ ⊗[ℂ] H₂)) :=
  AlgHom.ofLinearMap
    { toFun B := tensorOperator 1 B
      map_add' _ _ := ext_tensorVectors fun v w => by simp [tensorOperator_apply]
      map_smul' _ _ := ext_tensorVectors fun v w => by simp [tensorOperator_apply] }
    tensorOperator_one fun _ _ => ext_tensorVectors fun v w => by simp [tensorOperator_apply]

end operators

namespace Twisting

section exterior

variable {G X₁ X₂ X : Type} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]

variable (t₁ : Twisting G X₁) (t₂ : Twisting G X₂) (f : EquivariantMap G (X₁ × X₂) X)
  (hf : IsHomeomorph f.1)

/-- Moving the factors by `u` and `v` moves their product by `u ⊗ v`. -/
theorem mk_act (p : t₁.Frames) (q : t₂.Frames) (u : unitary (t₁.Fibre →L[ℂ] t₁.Fibre))
    (v : unitary (t₂.Fibre →L[ℂ] t₂.Fibre)) :
    Quotient.mk (exteriorSetoid t₁ t₂) ((t₁.bundle.act p u, t₂.bundle.act q v), Frame.one) =
      (t₁.exterior t₂ f hf).bundle.act (Quotient.mk (exteriorSetoid t₁ t₂) ((p, q), Frame.one))
        (tensorUnitary (u, v)) := by
  have h := (tensorProductUnitary t₁.Fibre t₂.Fibre).triple_act t₁.bundle t₂.bundle p q u v
    Frame.one
  rw [Frame.one_conj] at h
  exact h

/-- The product of frames of two twistings, as a pairing with their exterior product. -/
def exteriorPairing :
    CompactOperatorBundle.Pairing t₁.bundle t₂.bundle (t₁.exterior t₂ f hf).bundle f where
  tensor := tensorVectors t₁.Fibre t₂.Fibre
  inner_tensor := inner_tensorVectors
  dense_tensor := dense_tensorVectors
  left := leftOperators t₂.Fibre
  left_tensor A := tensorOperator_apply A 1
  right := rightOperators t₁.Fibre
  right_tensor := tensorOperator_apply 1
  frame p q := Quotient.mk (exteriorSetoid t₁ t₂) ((p, q), Frame.one)
  continuous_frame := continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
  proj_frame _ _ := rfl
  frame_smul _ _ _ := rfl
  frame_act_left p q u := ⟨tensorUnitary (u, 1), rfl, by rw [← mk_act, t₂.bundle.act_one]⟩
  frame_act_right p q v := ⟨tensorUnitary (1, v), rfl, by rw [← mk_act, t₁.bundle.act_one]⟩

end exterior

variable {G X : Type} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X]

/-- The pairing of the `k`-th power and the twisting with the `(k+1)`-st power. -/
def powerPairing (t : Twisting G X) (k : ℕ) :
    CompactOperatorBundle.Pairing
      ((t.power k).bundle.along (powerHom G (Fin.castSucc (n := k))))
      (t.bundle.along (factorHom G (Fin.last k))) (t.power (k + 1)).bundle (snocMap G X k) :=
  ((t.power k).along (powerHom G (Fin.castSucc (n := k)))).exteriorPairing
    (t.along (factorHom G (Fin.last k))) (snocMap G X k) (isHomeomorph_snocMap k)

variable [IsTopologicalGroup G] [CompactSpace G]

/-- The class of the trivial line bundle on the point `X^0`. -/
def powerOne (t : Twisting G X) : (t.power 0).bundle.TwistedKDegree 0 :=
  ⟨equivariantK0.of (((t.power 0).bundle.suspension 0).idempotentOfSection
    ⟨1, ((trivialTwisting (Fin 0 → G) (Fin 0 → X) ℂ).suspension 0).isSection_one⟩
    (Subtype.ext (funext fun _ => mul_one _)) fun _ => rfl),
    CompactOperatorBundle.of_idempotentOfSection_mem_twistedK _ _ _ _⟩

/-- The **exterior product** `x₀ ⊠ ⋯ ⊠ x_{k-1}` of `k` twisted classes of degree `-d` of `X`, a
class of degree `-dk` of `X^k` with the power of the twisting.  For `k = 0` it is the class of the
trivial line bundle; otherwise it is the exterior product of that of the first classes with the last
one.

See more: fht-consistent-orientation-moduli p.21
See more: teleman-five-lectures-tft p.12
Convention: degree `-d` stands for `d` by Bott periodicity; the coordinates of `ℝ^(dk)` are those of the factors in their order. -/
def powerProduct (t : Twisting G X) (d k : ℕ) :
    MultilinearMap ℤ (fun _ : Fin k => t.bundle.TwistedKDegree d)
      ((t.power k).bundle.TwistedKDegree (d * k)) :=
  k.rec (MultilinearMap.constOfIsEmpty ℤ _ t.powerOne) fun k x =>
    MultilinearMap.uncurryRight (((addMonoidHomLequivInt ℤ).toLinearMap ∘ₗ
      ((t.powerPairing k).degreeProduct (isHomeomorph_snocMap k)
        (d * k) d).toIntLinearMap).compMultilinearMap x)

end Twisting

end KTheory

end
