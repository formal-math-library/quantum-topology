/-
A diagram behind a block, carried past the left part, under a diagram of the right part.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.ExchangeSlide

/-!
# Diagrams carried past the left part under diagrams of the right part

Carried past the left part, juxtaposed diagrams over one shuffle under a diagram of the right part
that ends in a diagram of the block become, up to what is killed, one rotated juxtaposition with
that diagram of the block below.

## Main results

* `FloerLinks.Webster.RedKLR.juxtapose_mul_exchangeTail_shuffle_sub_mem`: the congruence.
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
/-- **Diagrams carried past the left part become rotated juxtapositions.** -/
theorem juxtapose_mul_exchangeTail_shuffle_sub_mem (g : Shuffle ν μ v) (a : KLRAlgebra P ν)
    (z : KLRAlgebra P (ν' + μ)) (d u : KLRAlgebra P ν') :
    juxtapose P ν (ν' + μ) ((1 : KLRAlgebra P ν) ⊗ₜ
          (z * juxtapose P ν' μ (d ⊗ₜ e P g.rightSeq))) *
        exchangeTail P ν ν' μ (juxtapose P ν μ ((a * e P g.leftSeq) ⊗ₜ e P g.rightSeq) *
          (crossingWord P (ν + μ) (shuffleLetters 0 g.1) * e P v)) * frontLift P ν ν' μ u -
      rotatedSum v (Pi.single g (a ⊗ₜ z)) * frontLift P ν ν' μ (d * u) ∈
        juxtaposeKilled X Y := by
  have hY : (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) ≤ Y := bot_le
  refine juxtaposeKilled_mono (blockHeaded_le hX hJ) hY ?_
  clear hY hX hJ
  have hX : ∀ x ∈ blockHeaded P ν ν', ∀ r, x * r ∈ blockHeaded P ν ν' := fun x hx r => by
    induction hx using Submodule.span_induction with
    | zero => simp
    | add p q _ _ hp hq => rw [add_mul]; exact add_mem hp hq
    | smul c p _ hp => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hp
    | mem y hy =>
      obtain ⟨w, i, r₁, r₂, hi, hw, rfl⟩ := hy
      exact Submodule.subset_span ⟨w, i, r₁, r₂ * r, hi, hw, by simp only [mul_assoc]⟩
  have hJ : ∀ (w : Canon.KLR.Seq ν) (i : I), ν' i ≠ 0 → w.1.head? = some i →
      ∀ r, r * e P w ∈ blockHeaded P ν ν' := fun w i hi hw r => mul_e_mem_blockHeaded w i hi hw r
  let Z := z * juxtapose P ν' μ (d ⊗ₜ e P g.rightSeq)
  let L := juxtapose P ν (ν' + μ) ((1 : KLRAlgebra P ν) ⊗ₜ Z)
  -- carrying past the left part
  have h1 := exchangeTail_juxtapose_sub_mem (v := v) (Y := ⊥) hX hJ
    (Pi.single g (a ⊗ₜ (1 : KLRAlgebra P μ)))
  rw [Finset.sum_eq_single g (fun g' _ hne => by simp [Pi.single_eq_of_ne hne])
    (fun h => absurd (Finset.mem_univ g) h), Pi.single_eq_same,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h1
  -- above the rotation
  have h2 : L * rotatedSum v (fun g' => LinearMap.lTensor (KLRAlgebra P ν)
        ((juxtapose P ν' μ : KLRAlgebra P ν' ⊗[k] KLRAlgebra P μ →ₗ[k] KLRAlgebra P (ν' + μ)) ∘ₗ
          TensorProduct.mk k _ _ 1) ((Pi.single g (a ⊗ₜ (1 : KLRAlgebra P μ)) :
            Shuffle ν μ v → KLRAlgebra P ν ⊗[k] KLRAlgebra P μ) g')) =
      rotatedSum v (Pi.single g (a ⊗ₜ (z * juxtapose P ν' μ (d ⊗ₜ 1)))) := by
    rw [juxtapose_mul_rotatedSum, rotatedSum, rotatedSum]
    refine Finset.sum_congr rfl fun g' _ => ?_
    rcases eq_or_ne g' g with rfl | hne
    · rw [Pi.single_eq_same, Pi.single_eq_same, LinearMap.lTensor_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      refine congrArg (fun y => juxtapose P ν (ν' + μ) (_ ⊗ₜ y) * _) ?_
      show z * juxtapose P ν' μ (d ⊗ₜ e P g'.rightSeq) * juxtapose P ν' μ (1 ⊗ₜ 1) *
          juxtapose P ν' μ (1 ⊗ₜ e P g'.rightSeq) =
        z * juxtapose P ν' μ (d ⊗ₜ 1) * juxtapose P ν' μ (1 ⊗ₜ e P g'.rightSeq)
      simp only [mul_assoc, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
        e_mul_self]
    · simp [Pi.single_eq_of_ne hne]
  -- the block below
  have hsingle : ∀ (y : KLRAlgebra P (ν' + μ)) (w : KLRAlgebra P ν'),
      rotatedSum v (Pi.single g (a ⊗ₜ y)) * frontLift P ν ν' μ w -
        rotatedSum v (Pi.single g (a ⊗ₜ (y * juxtapose P ν' μ (w ⊗ₜ 1)))) ∈
          juxtaposeKilled (blockHeaded P ν ν') (⊥ : Submodule k (KLRAlgebra P (ν' + μ))) :=
    fun y w => by
      convert rotatedSum_mul_frontLift_sub_mem hX hJ (Pi.single g (a ⊗ₜ y)) w using 3
      refine funext fun g' => ?_
      rcases eq_or_ne g' g with rfl | hne
      · simp [Algebra.TensorProduct.tmul_mul_tmul]
      · simp [Pi.single_eq_of_ne hne]
  have h3 := hsingle z (d * u)
  have h4 := hsingle (z * juxtapose P ν' μ (d ⊗ₜ 1)) u
  rw [mul_assoc z, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h4
  have h5 := juxtapose_mul_mem_blockHeaded ((1 : KLRAlgebra P ν) ⊗ₜ Z)
    (mul_mem_juxtaposeKilled _ _ h1 (frontLift P ν ν' μ u))
  simp only [sub_mul, mul_sub, ← mul_assoc] at h5
  erw [h2] at h5
  have h := add_mem h5 (sub_mem h4 h3)
  simp only [← mul_assoc] at h ⊢
  convert h using 1
  simp only [Z]
  abel

end FloerLinks.Webster.RedKLR

end
