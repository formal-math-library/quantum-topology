import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing
import Canon.RepresentationTheory.QuantumGroup.SlTwo.RepresentationRing.Multiplication

/-!
# The representation ring of `U_h(sl₂)` and the Clebsch–Gordan rule

The representation ring of `U_h(sl₂)`, whose multiplication is induced by the tensor product of
representations, is the ring described by `QuantumSl2.IsRepresentationRing`.
-/

open QuantumSl2

universe u v w

namespace ComparisonTheorems.RepresentationRing

/-- **The representation ring of `U_h(sl₂)`.**  Let `A` be a commutative ring.

* `V_n` is irreducible of rank `n + 1`, and every irreducible representation of that rank is
  isomorphic to it.
* `V_m ⊗ V_n` is isomorphic to a finite direct sum of representations `V_k`, and the multiplicities
  are uniquely determined.
* `V_m ⊗ V_n ≅ V_{|m-n|} ⊕ V_{|m-n|+2} ⊕ ⋯ ⊕ V_{m+n}`.
* There is exactly one multiplication `μ` of the representation ring `R_A`, and it makes `R_A` an
  associative, commutative and unital algebra `R` over `A` with unit `V_0`; here `e` is the identity
  from `R_A`, with the product `μ`, to `R`.
* `R` with the elements `V_n` is as described by `IsRepresentationRing`, and for every `A`-algebra
  `S` with elements `W_n` so described there is exactly one isomorphism of `A`-algebras from `R` to
  `S` that sends `V_n` to `W_n`.

Catalogue: qt-thm-w-std-bridge-3-15-is-representation-ring
First proved or stated (we believe): Standard. -/
theorem isRepresentationRing_of_tensorProduct (A : Type u) [CommRing A] :
    (∀ n, irrep n ∈ irreducibleClass n ∧ ∀ W ∈ irreducibleClass.{v} n, IsIsomorphic W (irrep n)) ∧
      (∀ m n, ∃! c, IsIsomorphic (tensor (irrep m) (irrep n)) (directSum irrep c)) ∧
      (∀ m n, IsIsomorphic (tensor (irrep m) (irrep n)) (directSum irrep
        (∑ j ∈ Finset.range (min m n + 1), .single (Nat.dist m n + 2 * j) 1))) ∧
      ∃ μ : (ℕ →₀ A) →ₗ[A] (ℕ →₀ A) →ₗ[A] (ℕ →₀ A),
        (∀ ν, IsRepresentationRingMul ν ↔ ν = μ) ∧
        ∃ (R : Type u) (_ : CommRing R) (_ : Algebra A R) (e : (ℕ →₀ A) ≃ₗ[A] R),
          (∀ x y, e (μ x y) = e x * e y) ∧ e (.single 0 1) = 1 ∧
          IsRepresentationRing A (fun n => e (.single n 1)) ∧
          ∀ (S : Type w) [Ring S] [Algebra A S] (W : ℕ → S), IsRepresentationRing A W →
            ∃! f : R ≃ₐ[A] S, ∀ n, f (e (.single n 1)) = W n :=
  sorry

end ComparisonTheorems.RepresentationRing
