/-
The symmetry of the multivariable Alexander polynomial of a link in the 3-sphere.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Alexander.Multivariable

/-!
# The symmetry of the multivariable Alexander polynomial

A symmetrised multivariable Alexander polynomial is, by definition, unchanged up to sign by the
inversion of all the variables, and it differs from a multivariable Alexander polynomial by a
monomial.  So in a link with a symmetrised polynomial the inversion of all the variables changes
every multivariable Alexander polynomial by a unit only.

## Main result

* `Knot.Link.IsSymmetrizedAlexanderPolynomial.associated_mapDomain_neg`: a link with a symmetrised
  polynomial has symmetric multivariable Alexander polynomials.
-/

open scoped Manifold

open Metric AddMonoidAlgebra

namespace Knot

namespace Link

variable {l : ℕ} {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- If a link has a symmetrised multivariable Alexander polynomial, the inversion of all the
variables changes its multivariable Alexander polynomials by a unit only. -/
theorem IsSymmetrizedAlexanderPolynomial.associated_mapDomain_neg
    {Δs : AddMonoidAlgebra ℤ (Fin l → ℚ)} (hs : K.IsSymmetrizedAlexanderPolynomial Δs)
    {Δ : AddMonoidAlgebra ℤ (Fin l → ℤ)} (hΔ : K.IsMultivariableAlexanderPolynomial Δ) :
    Associated (mapDomain (fun v : Fin l → ℤ => -v) Δ) Δ := by
  obtain ⟨Δ₀, a, hΔ₀, hΔs⟩ := hs.exists_int
  obtain ⟨-, -, -, -, hsym⟩ := hs
  set ι : AddMonoidAlgebra ℤ (Fin l → ℤ) →+* AddMonoidAlgebra ℤ (Fin l → ℚ) :=
    mapDomainRingHom ℤ ((Int.castAddHom ℚ).compLeft (Fin l)) with hι
  set σ : AddMonoidAlgebra ℤ (Fin l → ℤ) →+* AddMonoidAlgebra ℤ (Fin l → ℤ) :=
    mapDomainRingHom ℤ (negAddMonoidHom : (Fin l → ℤ) →+ (Fin l → ℤ)) with hσ
  set σ' : AddMonoidAlgebra ℤ (Fin l → ℚ) →+* AddMonoidAlgebra ℤ (Fin l → ℚ) :=
    mapDomainRingHom ℤ (negAddMonoidHom : (Fin l → ℚ) →+ (Fin l → ℚ)) with hσ'
  have hcomm : ∀ p, σ' (ι p) = ι (σ p) := by
    intro p
    induction p using AddMonoidAlgebra.induction_on with
    | of v =>
      simp only [hι, hσ, hσ', AddMonoidAlgebra.of_apply, mapDomainRingHom_apply, mapDomain_single]
      congr 1
    | add p q hp hq => simp only [map_add, hp, hq]
    | smul c p hp => simp only [map_zsmul, hp]
  have hinj : Function.Injective ι :=
    mapDomain_injective fun u v h => funext fun i => by
      have h1 := congrFun h i
      exact Int.cast_injective h1
  -- the symmetrised polynomial, rewritten
  have hΔs' : Δs = single (fun i => (a i : ℚ) / 2) (1 : ℤ) * ι Δ₀ := hΔs
  have hneg : σ' Δs = single (-fun i => (a i : ℚ) / 2) (1 : ℤ) * ι (σ Δ₀) := by
    rw [hΔs', map_mul, hcomm]
    congr 1
    exact mapDomain_single
  have hcancel : single (fun i => (a i : ℚ) / 2) (1 : ℤ) *
      single (-fun i => (a i : ℚ) / 2) (1 : ℤ) = (1 : AddMonoidAlgebra ℤ (Fin l → ℚ)) := by
    rw [single_mul_single, add_neg_cancel, mul_one, one_def]
  have hmono : single (fun i => (a i : ℚ) / 2) (1 : ℤ) * single (fun i => (a i : ℚ) / 2) (1 : ℤ) =
      ι (single a (1 : ℤ)) := by
    rw [single_mul_single, mul_one, hι, mapDomainRingHom_apply, mapDomain_single]
    congr 1
    funext i
    simp [AddMonoidHom.compLeft]
  have hassoc : Associated (σ Δ₀) Δ₀ := by
    have hu : IsUnit (single a (1 : ℤ) : AddMonoidAlgebra ℤ (Fin l → ℤ)) :=
      IsUnit.of_mul_eq_one (single (-a) (1 : ℤ))
        (by rw [single_mul_single, add_neg_cancel, mul_one, one_def])
    rcases hsym with h | h
    · have h1 : ι (σ Δ₀) = ι (single a (1 : ℤ) * Δ₀) := by
        have h2 : σ' Δs = Δs := h
        rw [hneg, hΔs'] at h2
        rw [map_mul, ← hmono, mul_assoc, ← h2, ← mul_assoc, hcancel, one_mul]
      rw [hinj h1]
      exact associated_unit_mul_left _ _ hu
    · have h1 : ι (σ Δ₀) = ι (-single a (1 : ℤ) * Δ₀) := by
        have h2 : σ' Δs = -Δs := h
        rw [hneg, hΔs'] at h2
        rw [map_mul, map_neg, ← hmono, neg_mul, mul_assoc, ← mul_neg, ← h2, ← mul_assoc,
          hcancel, one_mul]
      rw [hinj h1]
      exact associated_unit_mul_left _ _ hu.neg
  have hΔ' : Associated Δ₀ Δ := hΔ₀.associated_sphere hΔ
  exact ((hΔ'.map σ).symm.trans hassoc).trans hΔ'

end Link

end Knot
