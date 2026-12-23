/-
Tensor products with algebras that have a twisted basis.
-/
import Canon.Lemmas.QuantumTorus.Ore
import Mathlib.LinearAlgebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor products with algebras that have a twisted basis

Let `T` be an algebra over a field `k` with a twisted basis: a basis `b` indexed by an additive
group with unique sums such that `b u * b v = c u v • b (u + v)` with nonvanishing scalars
`c u v`.

* `TwistedBasis.noZeroDivisors_tensorProduct`: for every algebra `C` over `k` without zero
  divisors, commutative or not, `C ⊗[k] T` has no zero divisors: it is a twisted group algebra
  with coefficients in `C`.
* `TwistedBasis.tensorProduct_mul`: the tensor product of two twisted bases is a twisted basis.
-/

open scoped TensorProduct

namespace TwistedBasis

variable {k C T Λ : Type*} [Field k] [Ring C] [Algebra k C] [Ring T] [Algebra k T]
  [AddCommGroup Λ]

/-- If `C` has no zero divisors and `T` has a twisted basis indexed by a group with unique sums,
then `C ⊗[k] T` has no zero divisors. -/
theorem noZeroDivisors_tensorProduct [NoZeroDivisors C] [UniqueSums Λ]
    (b : Module.Basis Λ k T) (c : Λ → Λ → k)
    (hc : ∀ u v, b u * b v = c u v • b (u + v)) (hc0 : ∀ u v, c u v ≠ 0) :
    NoZeroDivisors (C ⊗[k] T) := by
  classical
  let φ : C ⊗[k] T ≃ₗ[k] (Λ →₀ C) :=
    (TensorProduct.congr (LinearEquiv.refl k C) b.repr).trans
      (TensorProduct.finsuppScalarRight k k C Λ)
  have hφ : ∀ a u, φ (a ⊗ₜ b u) = Finsupp.single u a := fun a u => by
    apply φ.symm.injective
    rw [φ.symm_apply_apply]
    simp [φ, TensorProduct.finsuppScalarRight_symm_apply_single]
  have hexp : ∀ x, x = ∑ u ∈ (φ x).support, φ x u ⊗ₜ[k] b u := fun x => by
    apply φ.injective
    rw [map_sum]
    simp only [hφ]
    exact (φ x).sum_single.symm
  refine ⟨fun {x y} hxy => ?_⟩
  by_contra h
  push Not at h
  have hne : ∀ z, z ≠ 0 → (φ z).support.Nonempty := fun z hz =>
    Finsupp.support_nonempty_iff.2 fun e => hz (φ.map_eq_zero_iff.1 e)
  obtain ⟨u₀, hu₀, v₀, hv₀, huniq⟩ :=
    UniqueSums.uniqueAdd_of_nonempty (hne x h.1) (hne y h.2)
  have key : φ (x * y) (u₀ + v₀) = ∑ u ∈ (φ x).support, ∑ v ∈ (φ y).support,
      if u + v = u₀ + v₀ then c u v • (φ x u * φ y v) else 0 := by
    conv_lhs => rw [hexp x, hexp y]
    rw [Finset.sum_mul_sum]
    simp only [map_sum, Algebra.TensorProduct.tmul_mul_tmul, hc, TensorProduct.tmul_smul,
      map_smul, hφ, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      Finsupp.single_apply, smul_ite, smul_zero]
  rw [hxy, map_zero, Finsupp.zero_apply, Finset.sum_eq_single u₀, Finset.sum_eq_single v₀,
    if_pos rfl] at key
  · exact smul_ne_zero (hc0 u₀ v₀) (mul_ne_zero (Finsupp.mem_support_iff.1 hu₀)
      (Finsupp.mem_support_iff.1 hv₀)) key.symm
  · exact fun v hv hne => if_neg fun e => hne (huniq hu₀ hv e).2
  · exact fun h => absurd hv₀ h
  · exact fun u hu hne => Finset.sum_eq_zero fun v hv => if_neg fun e => hne (huniq hu hv e).1
  · exact fun h => absurd hu₀ h

/-- The tensor product of two twisted bases is twisted, by the products of the structure
constants. -/
theorem tensorProduct_mul {T' Λ' : Type*} [Ring T'] [Algebra k T'] [AddCommGroup Λ']
    (b : Module.Basis Λ k T) (c : Λ → Λ → k) (hc : ∀ u v, b u * b v = c u v • b (u + v))
    (b' : Module.Basis Λ' k T') (c' : Λ' → Λ' → k)
    (hc' : ∀ u v, b' u * b' v = c' u v • b' (u + v)) (u v : Λ × Λ') :
    b.tensorProduct b' u * b.tensorProduct b' v =
      (c u.1 v.1 * c' u.2 v.2) • b.tensorProduct b' (u + v) := by
  simp only [Module.Basis.tensorProduct_apply', Algebra.TensorProduct.tmul_mul_tmul, hc, hc',
    TensorProduct.smul_tmul_smul, Prod.fst_add, Prod.snd_add]

end TwistedBasis
