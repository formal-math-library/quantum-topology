/-
The Euler characteristic that the Alexander polynomial of a link gives to its hat homology.
-/
import Canon.Lemmas.Alexander.SymmetrizedNormalisation
import Canon.Lemmas.Grid.EulerCharacteristicKnot

/-!
# The Euler characteristic given by the Alexander polynomial of a link

For a diagram with `k_j` pairs of basepoints on the component `j` of a link, the Euler
characteristic of the hat homology is the symmetrised Alexander polynomial of the link with some
further factors (Manolescu, Ozsváth, Szabó and Thurston, Section 6).

## Main definitions

* `ComparisonTheorems.LinkGrading.eulerPolynomial comp Δ`: the polynomial `Δ` with these factors.

## Main results

* `ComparisonTheorems.LinkGrading.exists_eq_smul_of_isSymmetrizedAlexanderPolynomial`: the symmetrised
  Alexander polynomials of a link agree up to sign.
-/

open AddMonoidAlgebra
open scoped Manifold

namespace ComparisonTheorems.LinkGrading

variable {k r : ℕ}

/-- The Laurent polynomial `∏_j (1 - t_j⁻¹)^(k_j - 1) · P`, where `k_j` is the number of the `i`
with `comp i = j`, and `P` is `Δ` for `r = 1` and `∏_j (t_j^(1/2) - t_j^(-1/2)) · Δ` otherwise. -/
noncomputable def eulerPolynomial (comp : Fin k → Fin r) (Δ : AddMonoidAlgebra ℤ (Fin r → ℚ)) :
    AddMonoidAlgebra ℤ (Fin r → ℚ) :=
  (∏ j, (1 - single (Pi.single j (-1)) 1) ^ ((Finset.univ.filter fun i => comp i = j).card - 1)) *
    if r = 1 then Δ else
      (∏ j, (single (Pi.single j (1 / 2)) 1 - single (Pi.single j (-1 / 2)) 1)) * Δ

variable {comp : Fin k → Fin r} {Δ Δ' : AddMonoidAlgebra ℤ (Fin r → ℚ)}

/-- The Euler characteristic given by an Alexander polynomial is linear in the polynomial. -/
theorem eulerPolynomial_smul (ε : ℤ) :
    eulerPolynomial comp (ε • Δ) = ε • eulerPolynomial comp Δ := by
  unfold eulerPolynomial
  split_ifs <;> simp only [mul_smul_comm]

/-- The Euler characteristic given by the zero polynomial is zero. -/
theorem eulerPolynomial_zero : eulerPolynomial comp 0 = 0 := by
  unfold eulerPolynomial
  split_ifs <;> simp only [mul_zero]

/-- The Euler characteristic given by an Alexander polynomial that is not zero is not zero. -/
theorem eulerPolynomial_ne_zero (hΔ : Δ ≠ 0) : eulerPolynomial comp Δ ≠ 0 := by
  refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ fun h => ?_) ?_
  · have h1 := congrFun ((single_left_inj (one_ne_zero (α := ℤ))).1 (sub_eq_zero.1 h)) j
    norm_num at h1
  · split_ifs
    · exact hΔ
    · exact mul_ne_zero (Knot.Link.prod_single_sub_single_ne_zero r) hΔ

/-- Any two symmetrised Alexander polynomials of a link agree up to sign. -/
theorem exists_eq_smul_of_isSymmetrizedAlexanderPolynomial
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) r}
    (hΔ : L.IsSymmetrizedAlexanderPolynomial Δ) (hΔ' : L.IsSymmetrizedAlexanderPolynomial Δ') :
    ∃ ε : ℤˣ, Δ' = (ε : ℤ) • Δ := by
  have := L.pathConnectedSpace_complement_sphere
  by_cases h0 : Δ' = 0
  · by_cases h1 : Δ = 0
    · exact ⟨1, by rw [h0, h1, smul_zero]⟩
    · rcases hΔ.eq_or_eq_neg hΔ' h1 with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨-1, by simp [h]⟩
  · rcases hΔ'.eq_or_eq_neg hΔ h0 with h | h
    · exact ⟨1, by simp [h]⟩
    · exact ⟨-1, by simp [h]⟩

end ComparisonTheorems.LinkGrading
