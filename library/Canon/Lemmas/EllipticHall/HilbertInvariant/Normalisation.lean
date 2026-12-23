/-
The tilde-normalised values and the superpolynomial of a polynomial in three variables.
-/
import Canon.DAHA.TypeA.Superpolynomial
import Canon.Lemmas.DAHA.TypeA.RationalParameters
import Canon.Lemmas.EllipticHall.HilbertInvariant.Superpolynomial
import Canon.Lemmas.Supplements.DAHA.SuperpolynomialValues

/-!
# The superpolynomial of a stable family

A polynomial `D(q, t, a)` with constant term `1` gives in rank `l + 1` the tilde-normalised value
`D(q, t, -t^(l+1))`, and is the only superpolynomial of this family.

## Main results

* `EllipticHall.FixedPoint.isTildeNormalization_iff_rankSubst`: these are the normalised values.
* `EllipticHall.FixedPoint.isSuperpolynomial_rankSubst_iff`: their superpolynomial is `D`.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open MvPolynomial DAHA.TypeA

variable {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))

include hr hv

/-- A monomial times `D(q, t, -t^(l+1))` has exactly this tilde-normalisation. -/
theorem isTildeNormalization_iff_rankSubst {D : MvPolynomial (Fin 3) ℤ} (hD : coeff 0 D = 1)
    {l : ℕ} {x : FractionRing (MvPolynomial (Fin 2) ℚ)} {c d : ℤ}
    (hx : x = ((r ^ c * v ^ d : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
        FractionRing (MvPolynomial (Fin 2) ℚ)) *
      eval₂ (Int.castRingHom _) ![(r : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
        (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
        -((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (l + 1)] D)
    (p : MvPolynomial (Fin 2) ℤ) :
    IsTildeNormalization r v 2 x p ↔ p = rankSubst l D := by
  have hsub : eval₂ (Int.castRingHom _) ![((r ^ 2 : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ) :
      FractionRing (MvPolynomial (Fin 2) ℚ)), (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2]
      (rankSubst l D) = eval₂ (Int.castRingHom _)
        ![(r : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
          (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
          -((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (l + 1)] D := by
    refine RingHom.congr_fun (f := (eval₂Hom _ _).comp (rankSubst l)) (g := eval₂Hom _ _)
      (MvPolynomial.ringHom_ext (fun a => by simp [rankSubst]) fun i => ?_) D
    fin_cases i <;> simp [rankSubst]
  have hne : coeff 0 (rankSubst l D) ≠ 0 := by
    rw [coeff_zero_rankSubst, hD]; exact one_ne_zero
  rw [← hsub] at hx
  constructor
  · rintro ⟨-, -, hp, a, b, h⟩
    exact (monomial_factor_unique_of_ne_zero hr hv two_pos hne hp (hx.symm.trans h)).2.2.symm
  · rintro rfl
    exact ⟨two_pos, algebraicIndependent_of_injective (eval₂Hom_variables_injective hr hv), hne,
      c, d, hx⟩

/-- If the values `D(q, t, -t^(l+1))` are the tilde-normalised DAHA-Jones polynomials of a torus knot
in a colour, then their only superpolynomial is `D`. -/
theorem isSuperpolynomial_rankSubst_iff {m n : ℤ} {μ : YoungDiagram}
    {x : ℕ → FractionRing (MvPolynomial (Fin 2) ℚ)} {D : MvPolynomial (Fin 3) ℤ}
    (hx : ∀ l, 1 ≤ l → IsJonesPolynomial l r v m n μ (x l))
    (hT : ∀ l, 1 ≤ l → IsTildeNormalization r v 2 (x l) (rankSubst l D))
    (HD : Polynomial (LaurentPolynomial (Polynomial ℤ))) :
    IsSuperpolynomial 1 (fun l => rankSubst l D) HD ↔
      HD = aeval (R := ℤ) (![Polynomial.C (LaurentPolynomial.C Polynomial.X),
          Polynomial.C (LaurentPolynomial.T 1), Polynomial.X] :
        Fin 3 → Polynomial (LaurentPolynomial (Polynomial ℤ))) D :=
  Supplements.isSuperpolynomial_iff_eq (fun l hl =>
    Supplements.isTildeJonesPolynomial_of_isJonesPolynomial hr hv (hx l hl) (hT l hl)) (fun l _ =>
    RingHom.congr_fun (f := (Polynomial.evalRingHom _).comp (AlgHom.toRingHom (aeval (R := ℤ) _)))
      (g := qtToLaurent.comp (rankSubst l))
      (MvPolynomial.ringHom_ext (fun a => by simp [qtToLaurent, rankSubst]) fun i => by
        fin_cases i <;> simp [qtToLaurent, rankSubst, LaurentPolynomial.T_pow]) D) HD

end EllipticHall.FixedPoint

end
