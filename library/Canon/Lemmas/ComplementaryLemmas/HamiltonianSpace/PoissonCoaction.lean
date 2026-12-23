/-
Coactions that preserve a Poisson bracket.
-/
import Canon.RingTheory.Poisson.DeformationQuantization
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Actions by Poisson automorphisms

A Poisson bracket on an algebra `A` extends `H`-linearly to `H ⊗ A`. An algebra map
`ρ : A → H ⊗ A`, such as the coaction of an action of `Spec H` on `Spec A`, respects the brackets as
soon as it does so on a generating set.

## Main results

* `ComplementaryLemmas.baseChange_bracket_mul`: the Leibniz rule for the extended bracket.
* `ComplementaryLemmas.map_bracket_of_adjoin`: invariance of the bracket is checked on generators.
-/

noncomputable section

open TensorProduct

namespace ComplementaryLemmas

variable {k H A : Type*} [CommRing k] [CommRing H] [Algebra k H] [CommRing A] [Algebra k A]
  (P : PoissonAlgebra k A)

/-- The Leibniz rule for the `H`-linear extension of a Poisson bracket. -/
theorem baseChange_bracket_mul (u v w : H ⊗[k] A) :
    LinearMap.BilinMap.baseChange H P.bracket u (v * w) =
      LinearMap.BilinMap.baseChange H P.bracket u v * w +
        v * LinearMap.BilinMap.baseChange H P.bracket u w := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu', add_mul, mul_add]; ring
  | tmul g a =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, hv, hv', add_mul]; ring
    | tmul h b =>
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [map_add, hw, hw', mul_add]; ring
      | tmul l c =>
        simp only [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.BilinMap.baseChange_tmul,
          P.leibniz, tmul_add]
        congr 2 <;> ring

/-- The `H`-linear extension of a Poisson bracket is antisymmetric. -/
theorem baseChange_bracket_swap (u v : H ⊗[k] A) :
    LinearMap.BilinMap.baseChange H P.bracket v u =
      -LinearMap.BilinMap.baseChange H P.bracket u v := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' hu hu' => simp only [map_add, LinearMap.add_apply, hu, hu']; ring
  | tmul g a =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv']; ring
    | tmul h b =>
      have hs : P.bracket b a = -P.bracket a b := by
        have := P.bracket_self (a + b)
        simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at this
        exact eq_neg_of_add_eq_zero_left this
      rw [LinearMap.BilinMap.baseChange_tmul, LinearMap.BilinMap.baseChange_tmul, hs, tmul_neg,
        mul_comm]

/-- An algebra map `A → H ⊗ A` respects the bracket if it does so on generators of `A`. -/
theorem map_bracket_of_adjoin {ρ : A →ₐ[k] H ⊗[k] A} {s : Set A} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ s, ρ (P.bracket a b) =
      LinearMap.BilinMap.baseChange H P.bracket (ρ a) (ρ b)) (a b : A) :
    ρ (P.bracket a b) = LinearMap.BilinMap.baseChange H P.bracket (ρ a) (ρ b) := by
  have hone : ∀ a, P.bracket a 1 = 0 := fun a => by simpa using P.leibniz a 1 1
  have hone' : ∀ u : H ⊗[k] A, LinearMap.BilinMap.baseChange H P.bracket u 1 = 0 := fun u => by
    simpa using baseChange_bracket_mul P u 1 1
  have right : ∀ a, (∀ b ∈ s, ρ (P.bracket a b) =
      LinearMap.BilinMap.baseChange H P.bracket (ρ a) (ρ b)) → ∀ b, ρ (P.bracket a b) =
      LinearMap.BilinMap.baseChange H P.bracket (ρ a) (ρ b) := fun a ha b => by
    have hb : b ∈ Algebra.adjoin k s := hs ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact ha x hx
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hone, smul_zero, map_zero, map_smul, map_one,
        ← algebraMap_smul H r (1 : H ⊗[k] A), map_smul, hone', smul_zero]
    | add x y _ _ hx hy => simp only [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [P.leibniz, map_add, map_mul, map_mul, hx, hy, map_mul,
        baseChange_bracket_mul]
  have swap : ∀ a b, P.bracket b a = -P.bracket a b := fun a b => by
    have := P.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at this
    exact eq_neg_of_add_eq_zero_left this
  refine right a (fun x hx => ?_) b
  rw [swap, map_neg, right x (h x hx), baseChange_bracket_swap, neg_neg]

end ComplementaryLemmas

end
