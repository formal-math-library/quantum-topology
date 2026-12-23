/-
The Jacobian algebra of the potential acts on the homotopy classes of maps.
-/
import Canon.Lemmas.Checks.MatrixFactorization.PartialDerivative
import Canon.MatrixFactorization.Basic

/-!
# The Jacobian algebra acts on homotopy classes

Khovanov and Rozansky show that polynomials act on the homotopy classes of maps between matrix
factorizations through the Jacobian algebra of the potential. Here this is proved for the graded
factorizations of any rank whose homotopy category is `MatrixFactorization.hmfAll`: the product of
a map with a partial derivative of the potential is homotopic to zero, and the homotopy has the
degree that `hmfAll` asks for.

## Main statements

* `Checks.JacobianAction.toHmfAll_map_eq_zero`: multiples of `∂w/∂x_i` vanish in `hmfAll`.

## See more

* M. Khovanov and L. Rozansky, section 3, Proposition 5
-/

open MatrixFactorization MvPolynomial

namespace Checks.JacobianAction

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ} {M N : GradedFactorization ι n w wt}
  (i : ι)

/-- The product of a map of factorizations, of any degree `k`, with a partial derivative of the
potential is homotopic to zero. -/
theorem exists_homotopy {k : ℤ} {g : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier}
    (hg : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg g 0 k wt)
    (hd : g ∘ₗ M.d = N.d ∘ₗ g) :
    ∃ h : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier,
      IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg h 1 (k + (n + 1 - wt i)) wt ∧
        pderiv i w • g = h ∘ₗ M.d + N.d ∘ₗ h := by
  obtain ⟨h, hh, e⟩ := Checks.MatrixFactorization.exists_homotopy_pderiv N i
  refine ⟨h ∘ₗ g, by simpa using hg.comp hh, ?_⟩
  rw [LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc,
    ← LinearMap.add_comp, ← e, LinearMap.smul_comp, LinearMap.id_comp]

/-- **The Jacobian algebra acts on homotopy classes.** A homomorphism of graded factorizations that
is a multiple of a partial derivative of the potential vanishes in the homotopy category. -/
theorem toHmfAll_map_eq_zero (f : M ⟶ N) {g : M.carrier →ₗ[MvPolynomial ι ℚ] N.carrier}
    (hg : IsGradedMap M.basis M.parity M.deg N.basis N.parity N.deg g 0 (wt i - 2 * (n + 1)) wt)
    (hd : g ∘ₗ M.d = N.d ∘ₗ g) (hf : f.1 = pderiv i w • g) : (toHmfAll ι n w wt).map f = 0 := by
  obtain ⟨h, hh, e⟩ := exists_homotopy i hg hd
  rw [← (toHmfAll ι n w wt).map_zero M N, toHmfAll_map_eq_iff]
  refine ⟨h, ?_, ?_⟩
  · rwa [show wt i - 2 * (n + 1) + (n + 1 - wt i) = -((n : ℤ) + 1) by ring] at hh
  · rw [GradedFactorization.zero_val, sub_zero, hf, e]

end Checks.JacobianAction
