/-
The horizontal line of the elliptic Hall algebra acts by multiplications.
-/
import Canon.Lemmas.FurtherTheory.EllipticHall.HorizontalRay

/-!
# The horizontal line

## Main results

* `EllipticHall.MacdonaldRepresentationTests.horizontal_line`: `v_(m,0)` multiplies by `p_m`.
-/

noncomputable section

namespace EllipticHall.MacdonaldRepresentationTests

open FurtherTheory HallAlgebra MvPolynomial SymmetricFunction

variable {K : Type*} [Field K] {r v : Kˣ}

/-- **The horizontal line multiplies**: for the images `r`, `v` of two variables and `σ = r²`,
`τ = v²` every representation takes `v_(m,0) = (q^m - 1) u_(m,0)`, `m > 0`, `q = σ⁻¹`, to the
multiplication by `p_m`. -/
theorem horizontal_line (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K)
    (hr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0)) = r)
    (hv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1)) = v)
    {σ τ : K} (hσ : σ = ((r ^ 2 : Kˣ) : K)) (hτ : τ = ((v ^ 2 : Kˣ) : K))
    {ρ : nonnegative σ τ →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation σ τ ρ) {m : ℕ} (hm : 0 < m) (x : Index)
    (he : (x : ℤ × ℤ) = ((m : ℤ), 0)) (w : nonnegative σ τ)
    (hw : (w : HallAlgebra σ τ) = (σ⁻¹ ^ m - 1) • u σ τ x) (g : MvPolynomial ℕ K) :
    ρ w g = powerSum K m * g := by
  have hx : 0 ≤ (x : ℤ × ℤ).1 := by rw [he]; exact Int.natCast_nonneg m
  rw [eq_smul_nonnegativeU hρ.not_root hx hw, map_smul, LinearMap.smul_apply,
    apply_horizontal_of_sq f hr hv hσ hτ hρ hm x hx he]

end EllipticHall.MacdonaldRepresentationTests

end
