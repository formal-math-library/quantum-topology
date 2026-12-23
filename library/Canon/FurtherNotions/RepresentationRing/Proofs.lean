/-
The representation ring of `U_h(sl₂)` is the ring of the Clebsch–Gordan rule.
-/
import Canon.Lemmas.RepresentationRing.Classification
import Canon.Lemmas.RepresentationRing.Product
import Canon.FurtherNotions.RepresentationRing.Proofs.Multiplication
import Canon.FurtherNotions.RepresentationRing.Statements

/-!
# Proof of the theorem on the representation ring of `U_h(sl₂)`
-/

open QuantumSl2

universe u v w

namespace ComparisonTheorems.RepresentationRing

/-- **The representation ring of `U_h(sl₂)`** has the multiplication that the tensor product of
representations induces, and it is the ring of the Clebsch–Gordan rule.

Route: the source takes two facts as known.  The decomposition of every finite-dimensional
representation into modules `V_n` is `exists_equiv_directSum`, and the isomorphism of `V_m ⊗ V_n`
with `V_|m-n| ⊕ V_(|m-n|+2) ⊕ ⋯ ⊕ V_(m+n)` is `clebschGordan`; both are proved over `ℚ⟦h⟧`, with the
ranks of the weight spaces for the multiplicities.  The laws of the algebra come from the polynomial
ring with the Chebyshev polynomials `S_n` in `exists_commRing_of_clebschGordan`. -/
theorem isRepresentationRing_of_tensorProduct_proved (A : Type u) [CommRing A] :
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
            ∃! f : R ≃ₐ[A] S, ∀ n, f (e (.single n 1)) = W n := by
  refine ⟨fun n => ⟨irrep_mem_irreducibleClass n, fun W => nonempty_equiv_irrep⟩, fun m n => ?_,
    isIsomorphic_tensor_irrep, ?_⟩
  · obtain ⟨Φ⟩ := isIsomorphic_directSum_iff.1 (isIsomorphic_tensor_irrep m n)
    exact ⟨_, isIsomorphic_tensor_irrep m n, fun c hc =>
      (isIsomorphic_directSum_iff.1 hc).elim fun Ψ => multiplicities_unique Ψ Φ⟩
  · obtain ⟨μ, hμ⟩ := exists_isRepresentationRingMul_iff A
    obtain ⟨e, he, h1, hV⟩ := exists_commRing_of_clebschGordan Finsupp.basisSingleOne (μ := μ)
      (isRepresentationRingMul_iff.1 ((hμ μ).2 rfl))
    exact ⟨μ, hμ, Polynomial A, inferInstance, inferInstance, e, he, h1, hV,
      fun S _ _ W hW => existsUnique_algEquiv hV hW⟩

end ComparisonTheorems.RepresentationRing
