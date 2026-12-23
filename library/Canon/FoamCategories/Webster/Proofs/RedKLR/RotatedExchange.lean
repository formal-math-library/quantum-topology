/-
Diagrams behind a block carried past the left part above.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.RotatedTail

/-!
# What is killed behind a block is killed past the exchange

Behind a block at an idempotent `u` let the diagrams of two parts be killed on the left or on the
right. Carried past the left part above they are killed, if on the right what is killed beside `u`
contains what was killed, and the juxtapositions over a shuffle become those over its rotation.

## Main results

* `FloerLinks.Webster.RedKLR.exchangeTail_juxtapose_sub_mem`: juxtapositions become rotations.
* `FloerLinks.Webster.RedKLR.exchangeTail_mem_killed`: what is killed stays killed.
-/

noncomputable section

namespace FloerLinks.Webster.RedKLR

universe u v

open Canon.KLR
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k]
  {P : Canon.KLRParameters D k} {ν ν' μ : I →₀ ℕ} {v : Canon.KLR.Seq (ν + μ)}
  {X : Submodule k (KLRAlgebra P ν)} {Y : Submodule k (KLRAlgebra P (ν' + μ))}
  (hX : ∀ x ∈ X, ∀ r, x * r ∈ X)
  (hJ : ∀ (u : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → u.1.head? = some i → ∀ r, r * e P u ∈ X)

include hX hJ in
/-- **Juxtapositions behind the block become rotated ones past the exchange.** -/
theorem exchangeTail_juxtapose_sub_mem
    (c : Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) :
    exchangeTail P ν ν' μ (∑ g, juxtapose P ν μ (c g * e P g.leftSeq ⊗ₜ e P g.rightSeq) *
        (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v)) -
      rotatedSum v (fun g => LinearMap.lTensor (KLRAlgebra P ν) ((juxtapose P ν' μ :
        KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ →ₗ[k] KLRAlgebra P (ν' + μ)) ∘ₗ
          TensorProduct.mk k _ _ 1) (c g)) ∈ juxtaposeKilled X Y := by
  have h := juxtaposeKilled_mono (blockHeaded_le hX hJ) (bot_le (a := Y))
    (exchange_shuffleMap_sub_mem (ν' := ν') v
      fun g => c g * e P g.leftSeq ⊗ₜ e P g.rightSeq)
  convert h using 2
  refine Finset.sum_congr rfl fun g _ => ?_
  have key : ∀ d : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ,
      tailTop P ν ν' μ (d * e P g.leftSeq ⊗ₜ e P g.rightSeq) * concatUnit P ν (ν' + μ) =
        juxtapose P ν (ν' + μ) (LinearMap.lTensor (KLRAlgebra P ν) ((juxtapose P ν' μ :
          KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ →ₗ[k] KLRAlgebra P (ν' + μ)) ∘ₗ
            TensorProduct.mk k _ _ 1) d * e P g.leftSeq ⊗ₜ blockBeside P v g) := fun d => by
    induction d using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul a b =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, tailTop_tmul, juxtapose_mul_concatUnit,
        LinearMap.lTensor_tmul, LinearMap.comp_apply, TensorProduct.mk_apply, blockBeside,
        Algebra.TensorProduct.tmul_mul_tmul]
      refine congrArg (fun z => juxtapose P ν (ν' + μ) (_ ⊗ₜ z)) ?_
      show juxtapose P ν' μ (1 ⊗ₜ (b * e P g.rightSeq)) =
        juxtapose P ν' μ (1 ⊗ₜ b) * juxtapose P ν' μ (1 ⊗ₜ e P g.rightSeq)
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [← key, mul_assoc]

include hX hJ in
/-- **What is killed behind the block is killed past the exchange.** -/
theorem exchangeTail_mem_killed {Y₀ : Submodule k (KLRAlgebra P μ)}
    (hY₀ : ∀ y ∈ Y₀, ∀ b, y * b ∈ Y₀) (u : KLRAlgebra P ν')
    (hYu : ∀ (g : Shuffle ν μ v) (y : KLRAlgebra P μ), y * e P g.rightSeq ∈ Y₀ →
      juxtapose P ν' μ (u ⊗ₜ (y * e P g.rightSeq)) ∈ Y)
    {r : KLRAlgebra P (ν + μ)}
    (hr : concatUnit P ν μ * r * e P v ∈ juxtaposeKilled X Y₀) :
    exchangeTail P ν ν' μ (concatUnit P ν μ * r * e P v) * frontLift P ν ν' μ u ∈
      juxtaposeKilled X Y := by
  obtain ⟨c, hc⟩ := exists_shuffle_sum (P := P) v r
  have h0 := map_mkQ_eq_zero_of_mem v hX hY₀ c (hc ▸ hr)
  set J₁ := (juxtapose P ν' μ : KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ →ₗ[k]
    KLRAlgebra P (ν' + μ)) ∘ₗ TensorProduct.mk k _ _ 1
  rw [hc]
  refine sub_add_cancel (G := KLRAlgebra P (ν + (ν' + μ)))
    (exchangeTail P ν ν' μ _ * frontLift P ν ν' μ u)
    (rotatedSum v (fun g => LinearMap.lTensor (KLRAlgebra P ν) J₁ (c g)) *
      frontLift P ν ν' μ u) ▸ add_mem ?_ ?_
  · rw [← sub_mul]
    exact mul_mem_juxtaposeKilled _ _ (exchangeTail_juxtapose_sub_mem hX hJ c) _
  refine sub_add_cancel (G := KLRAlgebra P (ν + (ν' + μ))) (rotatedSum v _ * _)
    (rotatedSum v _) ▸ add_mem (rotatedSum_mul_frontLift_sub_mem hX hJ _ u) ?_
  refine sum_mem fun g _ => Submodule.subset_span ⟨_, _, ?_, rfl⟩
  obtain ⟨L, hL⟩ := exists_comp_eq (Y₀.mkQ ∘ₗ LinearMap.mulRight k (e P g.rightSeq))
    (Y.mkQ ∘ₗ (juxtapose P ν' μ : KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ →ₗ[k]
      KLRAlgebra P (ν' + μ)) ∘ₗ TensorProduct.mk k _ _ u ∘ₗ
        LinearMap.mulRight k (e P g.rightSeq))
    fun y hy => (Submodule.Quotient.mk_eq_zero Y).2
      (hYu g y ((Submodule.Quotient.mk_eq_zero Y₀).1 hy))
  have key : ∀ d : KLRAlgebra P ν ⊗[k] KLRAlgebra P μ,
      TensorProduct.map X.mkQ Y.mkQ (LinearMap.lTensor (KLRAlgebra P ν) J₁ d *
        (1 : KLRAlgebra P ν) ⊗ₜ juxtapose P ν' μ (u ⊗ₜ 1) *
          e P g.leftSeq ⊗ₜ blockBeside P v g) =
      LinearMap.lTensor (KLRAlgebra P ν ⧸ X) L
        (TensorProduct.map X.mkQ Y₀.mkQ (d * e P g.leftSeq ⊗ₜ e P g.rightSeq)) := fun d => by
    induction d using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.lTensor_tmul, mul_one]
      refine congrArg (fun z => X.mkQ (a * e P g.leftSeq) ⊗ₜ[k] z)
        (Eq.trans ?_ (LinearMap.congr_fun hL b).symm)
      show Y.mkQ (juxtapose P ν' μ (1 ⊗ₜ b) * juxtapose P ν' μ (u ⊗ₜ 1) *
        juxtapose P ν' μ (1 ⊗ₜ e P g.rightSeq)) = _
      rw [← map_mul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, mul_one]
      rfl
  exact (key (c g)).trans ((congrArg _ (h0 g)).trans (map_zero _))

end FloerLinks.Webster.RedKLR

end
