/-
The quotient of the reduced Burau matrix of a braid is the Alexander polynomial of the closure of
the braid: proof.
-/
import Canon.Lemmas.ComparisonTheorems.LinkPolynomial.AlexanderPolynomial
import Canon.FurtherNotions.LinkPolynomial.Statements

/-!
# The Burau matrix and the Alexander polynomial of a link: proof

The group of a closed braid is presented by the Artin relators of a word of the braid, on the
inverses of positive meridians, and the Fox matrix of this presentation is the identity minus the
Burau matrix up to a unit.  So the quotient of the reduced Burau matrix generates the first
elementary ideal.  By the Fox–Crowell presentation of the Alexander module the ideal is the same
for all presentations by meridians, and its generators are the orders of the Alexander module.
Every link is a closed braid, so all links have Alexander polynomials.

* `ComparisonTheorems.LinkPolynomial.isAlexanderPolynomial_alexanderQuotient_proved`: the statement.
-/

open scoped Manifold
open LaurentPolynomial Metric

attribute [local instance 1100] chartedSpaceSelf

namespace ComparisonTheorems.LinkPolynomial

/-- **The Burau matrix gives the Alexander polynomial of every closed braid**, with any number of
components: proof of `ComparisonTheorems.LinkPolynomial.isAlexanderPolynomial_alexanderQuotient`.

Route: Burau's theorem as in Birman's book (Theorem 3.11).  The group of a closed braid has Artin's
presentation (`exists_meridian_presentation_of_isClosure`), its Fox matrix is the identity minus the
Burau matrix up to a unit (`Burau.laurentMatrix_artinRelator`, by the chain rule
`Alexander.laurentMatrix_map`), and the reduced Burau matrix has the determinant
`Burau.sum_range_T_mul_eq_det_sub_one`.  Fox's theorem that the elementary ideal does not depend on
the presentation is `elementaryIdeal_one_eq_of_presentedGroup`, and Crowell's description of the
module that the matrix presents is `nonempty_quotient_laurentMatrix_linearEquiv`.  Departures: the
generators of Artin's presentation are inverses of positive meridians, so the Burau matrix enters
with `t⁻¹` for `t` and the symmetry `associated_invert_alexanderQuotient` is used; that the ideal is
principal for every link follows from Alexander's theorem on closed braids
(`exists_isClosure_of_link`) and not from a relator that can be left out; for split links a crossed
homomorphism on the free product is used (`eq_zero_of_isOrder_of_coprod`). -/
theorem isAlexanderPolynomial_alexanderQuotient_proved :
    (∀ μ : ℕ, 1 ≤ μ → ∀ (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ)
      (x : L.complement),
      (∃ (n k : ℕ) (r : Fin k → FreeGroup (Fin n))
        (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x),
        ∀ j : Fin n, ∃ i : Fin μ, L.IsMeridian i (e (PresentedGroup.of j))) ∧
      ∃ (φ : FundamentalGroup L.complement x →* Multiplicative ℤ) (hφ : Function.Surjective φ)
        (Δ : ℤ[T;T⁻¹]),
        (∀ ψ : FundamentalGroup L.complement x →* Multiplicative ℤ,
          (∀ (i : Fin μ) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
            ψ g = Multiplicative.ofAdd 1) ↔ ψ = φ) ∧
        (∀ (n k : ℕ) (r : Fin k → FreeGroup (Fin n))
          (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x),
          (∀ j : Fin n, ∃ i : Fin μ, L.IsMeridian i (e (PresentedGroup.of j))) →
          let A : Matrix (Fin k) (Fin n) ℤ[T;T⁻¹] := Published3.foxJacobian
            ((AddMonoidAlgebra.of ℤ ℤ).comp (FreeGroup.lift fun _ => Multiplicative.ofAdd 1)) r
          A.elementaryIdeal 1 = Ideal.span {Δ} ∧
            Nonempty (((Fin n → ℤ[T;T⁻¹]) ⧸ Submodule.span ℤ[T;T⁻¹] (Set.range A.row)) ≃ₗ[ℤ[T;T⁻¹]]
              Alexander.Module φ hφ × ℤ[T;T⁻¹])) ∧
        ∀ Δ' : ℤ[T;T⁻¹],
          (IsAlexanderPolynomial L Δ' ↔ ∃ (ε : ℤˣ) (s : ℤ), Δ' = ε • (T s * Δ)) ∧
          (IsAlexanderPolynomial L Δ' ↔
            Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ')) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ β : Braid.BraidGroup m,
      Matrix.det ((Burau.reducedBurau m β : Matrix (Fin (m - 1)) (Fin (m - 1)) ℤ[T;T⁻¹]) - 1) =
        (∑ j ∈ Finset.range m, T (j : ℤ)) * Burau.alexanderQuotient β ∧
      ∀ (μ : ℕ) (l : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ)
        (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) μ),
        Braid.IsClosure β l → L.IsotopicB l.toSphere →
        (∀ Δ : ℤ[T;T⁻¹], IsAlexanderPolynomial L Δ →
          (∃ (ε : ℤˣ) (s : ℤ), Burau.alexanderQuotient β = ε • (T s * Δ)) ∧
          (Burau.alexanderQuotient β = 0 ↔ Δ = 0)) ∧
        (∀ (x : L.complement) (φ : FundamentalGroup L.complement x →* Multiplicative ℤ)
          (hφ : Function.Surjective φ),
          (∀ (i : Fin μ) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
            φ g = Multiplicative.ofAdd 1) →
          Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) (Burau.alexanderQuotient β)) ∧
        (l.IsSplitLink → Burau.alexanderQuotient β = 0)) ∧
    (∀ (μ : ℕ) (l : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) μ),
      Braid.IsClosure (1 : Braid.BraidGroup 2) l → l.IsSplitLink) ∧
    Burau.alexanderQuotient (1 : Braid.BraidGroup 2) = 0 := by
  refine ⟨fun μ hμ L x => ?_, fun m hm β => ⟨(Burau.sum_range_T_mul_alexanderQuotient hm β).symm,
    fun μ l L hβ hL => ?_⟩, fun μ l hl => isSplitLink_of_isClosure_one hl, ?_⟩
  · have hμ' : μ ≠ 0 := Nat.one_le_iff_ne_zero.1 hμ
    obtain ⟨φ, hφ, huniq⟩ := existsUnique_monoidHom_isMeridian L x
    obtain ⟨l, m, β, hL, hβ⟩ := exists_isClosure_of_link L
    obtain ⟨n, r, e, he, h⟩ := exists_presentation_of_isClosure hL hβ x
    refine ⟨⟨n, n, r, e, he⟩, φ, surjective_of_isMeridian hμ' hφ, Burau.alexanderQuotient β,
      fun ψ => ⟨fun hψ => huniq ψ hψ, fun hψ => hψ ▸ hφ⟩, fun n' k' r' e' he' => ⟨?_, ?_⟩,
      fun Δ' => ⟨?_, isAlexanderPolynomial_iff_isOrder hμ' φ _ hφ Δ'⟩⟩
    · exact (isAlexanderPolynomial_iff hμ' e' he' _).1 ⟨x, n, n, r, e, he, h⟩
    · refine nonempty_quotient_linearEquiv_of_presentedGroup φ _ e' fun j => ?_
      obtain ⟨i, hi⟩ := he' j
      exact hφ i _ hi
    · exact (isAlexanderPolynomial_of_isClosure hL hβ).iff_exists_T_mul hμ' Δ'
  · have hμ := ne_zero_of_isClosure hm hβ
    have hQ := isAlexanderPolynomial_of_isClosure hL hβ
    refine ⟨fun Δ hΔ => ?_, fun x φ hφ hmer =>
      (isAlexanderPolynomial_iff_isOrder hμ φ hφ hmer _).1 hQ,
      alexanderQuotient_eq_zero_of_isSplitLink hm hβ⟩
    have h := (hΔ.iff_exists_T_mul hμ _).1 hQ
    refine ⟨h, ?_⟩
    rw [← Ideal.span_singleton_eq_bot, ← (span_singleton_eq_iff_exists_T_mul _ _).2 h,
      Ideal.span_singleton_eq_bot]
  · obtain ⟨l, hl⟩ := Braid.ClosedBraid.exists_isClosedBraid ([] : List (Fin (2 - 1) × Bool))
    have hβ : Braid.IsClosure (1 : Braid.BraidGroup 2) l := ⟨[], l, map_one _, hl, .refl _⟩
    exact alexanderQuotient_eq_zero_of_isSplitLink one_le_two hβ (isSplitLink_of_isClosure_one hβ)

end ComparisonTheorems.LinkPolynomial
