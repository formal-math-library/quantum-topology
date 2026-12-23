import Canon.Lemmas.ComplementaryLemmas.SlTwoInterval.Module
import Mathlib.LinearAlgebra.Basis.MulOpposite
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.OrzechProperty

/-!
# The larger multiplicity module is a free module

Multiplication gives an isomorphism from the tensor product of `L(m, n, i, λ)` and of the nil Hecke
algebras of the first `m - i` and of the first `n - i` strands to `L̄(m, n, i, λ)`.
-/

noncomputable section

open Equiv MvPolynomial QuiverHecke TwoKacMoody
open scoped TensorProduct

namespace ComplementaryLemmas.SlTwoMultiplicity

universe u

variable (k : Type u) [CommRing k] {m n i : ℕ}

/-- The basis of the nil Hecke algebra that consists of the elements of the permutations. -/
def permBasis (d : ℕ) : Module.Basis (Perm (Fin d)) k (finiteNilHecke k d d) :=
  (Module.Basis.span (linearIndependent_permT k d)).map
    (LinearEquiv.ofEq _ _ (toSubmodule_finiteNilHecke k d).symm)

/-- The nil Hecke algebra of the first `d` strands is the one of `d` strands. -/
def firstStrandsEquiv {d : ℕ} (h : d ≤ m) : finiteNilHecke k d d ≃ₐ[k] finiteNilHecke k m d :=
  ((finiteNilHecke k d d).equivMapOfInjective _ (shiftHom_injective k (s := 0) h)).trans
    (Subalgebra.equivOfEq _ _ (by
      rw [finiteNilHecke, AlgHom.map_adjoin, finiteNilHecke, Set.image_image]
      congr 1
      refine Set.image_congr fun j hj => ?_
      exact (shiftHom_T k _ j).trans (if_pos hj)))

variable (hm : i ≤ m) (hn : i ≤ n) (l : ℤ)

/-- The module `L(m, n, i, λ)` lies in `L̄(m, n, i, λ)`. -/
theorem bimoduleL_le : bimoduleL k m n i l hm hn ≤ bimoduleLBar k m n i l hm hn :=
  Submodule.span_mono fun _ ⟨w, hw, w', hw', μ, hμ, h⟩ =>
    ⟨w, hw, w', hw', μ, hμ, 1, one_mem _, 1, one_mem _, by rw [h, mul_one, one_mul]⟩

/-- The multiplication of the elements of `L(m, n, i, λ)` by the nil Hecke algebras of the first
`m - i` and of the first `n - i` strands. -/
def multiplication :
    bimoduleL k m n i l hm hn ⊗[k] LBarRing k m n i →ₗ[k] bimoduleLBar k m n i l hm hn :=
  TensorProduct.lift (LinearMap.mk₂ k
    (fun x s => ⟨shiftTensorAction k m n i hm hn s x,
      (bimoduleLBarSub k m n i l hm hn).smul_mem s (bimoduleL_le k hm hn l x.2)⟩)
    (fun x y s => Subtype.ext (map_add _ _ _))
    (fun c x s => Subtype.ext (map_smul _ _ _))
    (fun x s t => Subtype.ext (by simp))
    (fun c x s => Subtype.ext (by simp)))

/-- Every element of `L̄(m, n, i, λ)` is a sum of such products. -/
theorem multiplication_surjective : Function.Surjective (multiplication k hm hn l) := by
  have key (x) (hx : x ∈ bimoduleLBar k m n i l hm hn) :
      ∃ t, (multiplication k hm hn l t : BalancedTensor k _ _ (shiftPairs k m n i hm hn)) = x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, hw, w', hw', μ, hμ, a, ha, b, hb, rfl⟩ := hx
      exact ⟨⟨_, Submodule.subset_span ⟨w, hw, w', hw', μ, hμ, rfl⟩⟩ ⊗ₜ
        (MulOpposite.op ⟨a, ha⟩ ⊗ₜ ⟨b, hb⟩),
        shiftTensorAction_tmul k m n i hm hn ⟨a, ha⟩ ⟨b, hb⟩ _ _⟩
    | zero => exact ⟨0, by rw [map_zero]; rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨t, rfl⟩ := hy
      exact ⟨s + t, by rw [map_add]; rfl⟩
    | smul c x _ hx =>
      obtain ⟨s, rfl⟩ := hx
      exact ⟨c • s, by rw [map_smul]; rfl⟩
  rintro ⟨x, hx⟩
  obtain ⟨t, ht⟩ := key x hx
  exact ⟨t, Subtype.ext ht⟩

/-- Multiplication is an isomorphism: a surjective map of free modules with bases of the same finite
size. -/
theorem multiplication_bijective : Function.Bijective (multiplication k hm hn l) := by
  let b₁ := (basis k l hm hn).tensorProduct
    (((permBasis k (m - i)).map
      (firstStrandsEquiv k (Nat.sub_le m i)).toLinearEquiv).mulOpposite.tensorProduct
        ((permBasis k (n - i)).map (firstStrandsEquiv k (Nat.sub_le n i)).toLinearEquiv))
  have h : Nat.card (Perm (Fin m) × Perm (Fin n) × boxPartitions i (-((m : ℤ) - n + l) - i)) =
      Nat.card ((minLeftCosetReps m (m - i) × minRightCosetReps n (n - i) ×
        boxPartitions i (-((m : ℤ) - n + l) - i)) × Perm (Fin (m - i)) × Perm (Fin (n - i))) := by
    have hp (d : ℕ) : Nat.card (Perm (Fin d)) = d.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    simp only [Nat.card_prod, hp, card_minLeftCosetReps, card_minRightCosetReps,
      Nat.sub_sub_self hm, Nat.sub_sub_self hn]
    rw [← Nat.factorial_mul_descFactorial hm, ← Nat.factorial_mul_descFactorial hn]
    ring
  obtain ⟨f⟩ := Finite.card_eq.1 h
  let e := (barBasis k hm hn l).equiv b₁ f
  have : Module.Finite k (bimoduleL k m n i l hm hn ⊗[k] LBarRing k m n i) :=
    Module.Finite.of_basis b₁
  refine ⟨?_, multiplication_surjective k hm hn l⟩
  have h₁ : Function.Injective (e ∘ multiplication k hm hn l) :=
    OrzechProperty.injective_of_surjective_endomorphism
      (e.toLinearMap ∘ₗ multiplication k hm hn l)
      (e.surjective.comp (multiplication_surjective k hm hn l))
  exact h₁.of_comp

end ComplementaryLemmas.SlTwoMultiplicity
