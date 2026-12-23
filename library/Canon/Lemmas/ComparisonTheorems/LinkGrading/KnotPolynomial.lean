/-
The symmetrised multivariable Alexander polynomial of a knot is its normalised Alexander
polynomial.
-/
import Canon.Alexander.NormalizedPolynomial
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.MultivariableInvariance
import Canon.Lemmas.Alexander.SpacePolynomial

/-!
# The symmetrised Alexander polynomial of a knot, in the multivariable form

A knot of the 3-sphere has a symmetrised multivariable Alexander polynomial in one variable: its
normalised Alexander polynomial, the exponents read as rational numbers.  It is the only one up to
sign, since it is not zero.

## Main results

* `ComparisonTheorems.LinkGrading.isSymmetrizedAlexanderPolynomial_mapDomain_normalized`: the normalised
  polynomial is a symmetrised one.
* `ComparisonTheorems.LinkGrading.exists_eq_smul_mapDomain_normalized`: every symmetrised one is this one
  up to sign.
-/

open scoped Manifold
open AddMonoidAlgebra LaurentPolynomial

namespace ComparisonTheorems.LinkGrading

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The normalised Alexander polynomial of a knot is a symmetrised one**, when its exponents are
read as rational numbers. -/
theorem isSymmetrizedAlexanderPolynomial_mapDomain_normalized {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ) :
    K.IsSymmetrizedAlexanderPolynomial
      (mapDomain (fun (j : ℤ) (_ : Fin 1) => (j : ℚ)) Δ) := by
  have := K.pathConnectedSpace_complement_sphere
  obtain ⟨Δ₀, hΔ₀⟩ := K.exists_isMultivariableAlexanderPolynomial
  set α : (Fin 1 → ℤ) ≃+ ℤ := AddEquiv.funUnique (Fin 1) ℤ with hα
  set E := mapDomainRingEquiv ℤ α with hE
  have hass : Associated (E Δ₀) Δ := by
    rcases hΔ₀.isAlexanderPolynomial.associated_or hΔ.1 with h | h
    · exact h
    · rwa [hΔ.2.1] at h
  have h₁ : K.IsMultivariableAlexanderPolynomial (E.symm Δ) := by
    have h := hass.map E.symm
    rw [RingEquiv.symm_apply_apply] at h
    exact hΔ₀.of_associated h
  have hEΔ : mapDomain (fun (u : Fin 1 → ℤ) (i : Fin 1) => (u i : ℚ)) (E.symm Δ) =
      mapDomain (fun (j : ℤ) (_ : Fin 1) => (j : ℚ)) Δ := by
    have h : (E.symm Δ : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) = mapDomain α.symm Δ := rfl
    rw [h, mapDomain_mapDomain']
    rfl
  refine ⟨E.symm Δ, 0, h₁, ?_, Or.inl ?_⟩
  · rw [hEΔ, ← one_def, one_mul]
  · rw [mapDomain_mapDomain']
    have h2 : mapDomain (fun j : ℤ => -j) Δ = Δ := hΔ.2.1
    nth_rewrite 2 [← h2]
    rw [mapDomain_mapDomain']
    congr 1

/-- **Every symmetrised Alexander polynomial of a knot is the normalised one up to sign.** -/
theorem exists_eq_smul_mapDomain_normalized {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial ↥K.complement Δ)
    {Δ' : AddMonoidAlgebra ℤ (Fin 1 → ℚ)} (hΔ' : K.IsSymmetrizedAlexanderPolynomial Δ') :
    ∃ ε : ℤˣ, mapDomain (fun (j : ℤ) (_ : Fin 1) => (j : ℚ)) Δ = (ε : ℤ) • Δ' := by
  have := K.pathConnectedSpace_complement_sphere
  have hne : mapDomain (fun (j : ℤ) (_ : Fin 1) => (j : ℚ)) Δ ≠ 0 := fun h => by
    have h0 : Δ = 0 := mapDomain_injective (fun i j hij => by exact_mod_cast congrFun hij 0)
      (h.trans (mapDomain_zero _).symm)
    have h1 := hΔ.2.2
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  rcases (isSymmetrizedAlexanderPolynomial_mapDomain_normalized hΔ).eq_or_eq_neg hΔ' hne with
    rfl | rfl
  · exact ⟨1, by simp⟩
  · exact ⟨-1, by simp⟩

end ComparisonTheorems.LinkGrading
