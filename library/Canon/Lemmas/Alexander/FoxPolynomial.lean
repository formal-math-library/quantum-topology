/-
Alexander polynomials of links by free differential calculus and orders of Alexander modules.
-/
import Canon.Alexander.FoxPolynomial
import Canon.Lemmas.Alexander.MultiFoxMatrix

/-!
# Fox's Alexander polynomial and the order of the Alexander module

For a link with at least two components a greatest common divisor of the first elementary ideal
of an Alexander matrix is an order of the Alexander module, and conversely.

## Main statements

* `Knot.Link.IsFoxAlexanderPolynomial.isMultivariableAlexanderPolynomial`: for links.
* `Knot.Link.isFoxAlexanderPolynomial_iff_of_mulEquiv`: the two notions agree once a finite
  presentation of the group of the link is given.
-/

open scoped Manifold
open Metric

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)}

/-- For at least two components an Alexander polynomial in the sense of Fox is an order of the
Alexander module. -/
theorem IsFoxAlexanderPolynomial.isMultivariableAlexanderPolynomial
    (h : L.IsFoxAlexanderPolynomial Δ) (hn : 2 ≤ n) :
    L.IsMultivariableAlexanderPolynomial Δ := by
  obtain ⟨x, ψ, k, m, r, e, hψ, hker, hmer, hΔ⟩ := h
  exact ⟨x, ψ, hψ, hker, hmer, (Alexander.isOrder_multiModule_iff_matrix hn ψ hψ r e Δ).2 hΔ⟩

/-- For at least two components, once the group of the link has a finite presentation at some
base point, the Alexander polynomials in the sense of Fox are exactly the multivariable Alexander
polynomials. -/
theorem isFoxAlexanderPolynomial_iff_of_mulEquiv (hn : 2 ≤ n) {x : L.complement} {k m : ℕ}
    (r : Fin m → FreeGroup (Fin k))
    (e : PresentedGroup (Set.range r) ≃* FundamentalGroup L.complement x)
    (Δ : AddMonoidAlgebra ℤ (Fin n → ℤ)) :
    L.IsFoxAlexanderPolynomial Δ ↔ L.IsMultivariableAlexanderPolynomial Δ := by
  refine ⟨fun h => h.isMultivariableAlexanderPolynomial hn, fun h => ?_⟩
  obtain ⟨ψ, hψ, hker, hmer⟩ := L.exists_monoidHom_meridian x
  have hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ (Fin n → ℤ))
      (Alexander.MultiModule ψ hψ) Δ := by
    have := AddMonoidAlgebra.isGCDMonoid_int_pi n
    obtain ⟨Δ₁, hΔ₁⟩ := Module.exists_isOrder (R := AddMonoidAlgebra ℤ (Fin n → ℤ))
      (M := Alexander.MultiModule ψ hψ)
    exact hΔ₁.of_associated (h.associated_sphere ⟨x, ψ, hψ, hker, hmer, hΔ₁⟩).symm
  exact ⟨x, ψ, k, m, r, e, hψ, hker, hmer,
    (Alexander.isOrder_multiModule_iff_matrix hn ψ hψ r e Δ).1 hΔ⟩

end Knot.Link
