/-
Diagrams of the right part above the exchange of a block.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedExchange

/-!
# The right part above the exchange

Above the exchange of a block past the left part, a diagram of the block juxtaposed with one of
the strands behind it is the same as the latter behind the block and the former on the block
below, up to what is killed in the left part.

## Main results

* `FloerLinks.Webster.RedKLR.juxtapose_mul_exchangeTail_sub_mem`: the slide.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' μ : I →₀ ℕ}
  {X : Submodule k (KLRAlgebra P ν)}
  (hX : ∀ x ∈ X, ∀ r, x * r ∈ X)
  (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ X)

/-- Diagrams of the right part multiply the coefficients of a combination over rotations. -/
theorem juxtapose_mul_rotatedSum {v : Canon.KLR.Seq (ν + μ)} (z : KLRAlgebra P (ν' + μ))
    (c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P (ν' + μ)) :
    juxtapose P ν (ν' + μ) (1 ⊗ₜ z) * rotatedSum v c =
      rotatedSum v fun g => (1 : KLRAlgebra P ν) ⊗ₜ z * c g := by
  rw [rotatedSum, rotatedSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [← mul_assoc, ← map_mul, mul_assoc]

/-- Beside the block, a diagram of it and diagrams behind it pass one another. -/
theorem tmul_juxtapose_mul_lTensor (d : KLRAlgebra P ν') (x : KLRAlgebra P μ)
    (c : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) :
    (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ x) *
        LinearMap.lTensor (KLRAlgebra P ν) ((juxtapose P ν' μ : KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ
          →ₗ[k] KLRAlgebra P (ν' + μ)) ∘ₗ TensorProduct.mk k _ _ 1) c =
      LinearMap.lTensor (KLRAlgebra P ν) ((juxtapose P ν' μ : KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ
          →ₗ[k] KLRAlgebra P (ν' + μ)) ∘ₗ TensorProduct.mk k _ _ 1)
          ((1 : KLRAlgebra P ν) ⊗ₜ x * c) *
        (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1) := by
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => simp only [map_add, mul_add, add_mul, hp, hq]
  | tmul a b =>
    rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.lTensor_tmul, LinearMap.lTensor_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
    show (1 * a) ⊗ₜ[k] (juxtapose P ν' μ (d ⊗ₜ x) * juxtapose P ν' μ (1 ⊗ₜ b)) =
      (1 * a) ⊗ₜ[k] (juxtapose P ν' μ (1 ⊗ₜ (x * b)) * juxtapose P ν' μ (d ⊗ₜ 1))
    simp only [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

include hX hJ in
/-- **A diagram of the block and the strands behind it slides down past the exchange.** -/
theorem juxtapose_mul_exchangeTail_sub_mem (x : KLRAlgebra P μ) {u d : KLRAlgebra P ν'}
    (hdu : d * u = d) (v : Canon.KLR.Seq (ν + μ)) (r : KLRAlgebra P (ν + μ)) :
    juxtapose P ν (ν' + μ) (1 ⊗ₜ juxtapose P ν' μ (d ⊗ₜ x)) *
          exchangeTail P ν ν' μ (concatUnit P ν μ * r * e P v) * frontLift P ν ν' μ u -
        exchangeTail P ν ν' μ (juxtapose P ν μ (1 ⊗ₜ x) * (concatUnit P ν μ * r * e P v)) *
          frontLift P ν ν' μ d ∈
      juxtaposeKilled X (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) := by
  obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) v r
  have hS : juxtapose P ν μ (1 ⊗ₜ x) * (concatUnit P ν μ * r * e P v) =
      ∑ f, juxtapose P ν μ ((1 : KLRAlgebra P ν) ⊗ₜ x * c f * e P f.leftSeq ⊗ₜ e P f.rightSeq) *
        (crossingWord P (ν + μ) (shuffleLetters 0 f.1) * e P v) := by
    rw [hc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by rw [← mul_assoc, ← map_mul, mul_assoc _ (c f)]
  set T := LinearMap.lTensor (KLRAlgebra P ν) ((juxtapose P ν' μ :
    KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ →ₗ[k] KLRAlgebra P (ν' + μ)) ∘ₗ
      TensorProduct.mk k _ _ 1)
  set c₂ := fun f => T ((1 : KLRAlgebra P ν) ⊗ₜ x * c f)
  have h₁ := mul_mem_juxtaposeKilled _ _ (juxtapose_one_tmul_mul_mem_killed
    (juxtapose P ν' μ (d ⊗ₜ x)) (exchangeTail_juxtapose_sub_mem (Y := ⊥) hX hJ c))
    (frontLift P ν ν' μ u)
  have h₂ := mul_mem_juxtaposeKilled _ _ (exchangeTail_juxtapose_sub_mem (Y := ⊥) hX hJ
    fun f => (1 : KLRAlgebra P ν) ⊗ₜ x * c f) (frontLift P ν ν' μ d)
  have h₃ := mul_mem_juxtaposeKilled _ _
    (rotatedSum_mul_frontLift_sub_mem (Y := ⊥) hX hJ c₂ d) (frontLift P ν ν' μ u)
  rw [← hc, mul_sub, juxtapose_mul_rotatedSum, sub_mul] at h₁
  rw [← hS, sub_mul] at h₂
  rw [sub_mul, mul_assoc (rotatedSum v c₂), ← frontLift_mul, hdu] at h₃
  have e : (fun f => (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ x) * T (c f)) =
      fun f => c₂ f * (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (d ⊗ₜ 1) :=
    funext fun f => tmul_juxtapose_mul_lTensor d x (c f)
  rw [e] at h₁
  have h := sub_mem (sub_mem h₁ h₃) h₂
  convert h using 1
  abel

end FloerLinks.Webster.RedKLR

end
