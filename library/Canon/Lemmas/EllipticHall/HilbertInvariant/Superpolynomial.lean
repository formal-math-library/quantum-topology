/-
The uncoloured DAHA-Jones values of a torus knot and the polynomial that gives all of them.
-/
import Canon.Lemmas.DAHA.TypeA.BoxMacdonald
import Canon.Lemmas.DAHA.TypeA.RationalParameters
import Canon.Lemmas.DAHA.TypeA.TorusWord

/-!
# The uncoloured superpolynomial

The value of a word of the torus knot `(m, n)` at `X_1 + ⋯ + X_N` is a monomial times
`R(q, t, t^N)`, so `D(q, t, a) = R(q, t, -a)` is the one polynomial with constant term `1` that
gives all values at `a = -t^N` up to monomials.

## Main results

* `EllipticHall.FixedPoint.jonesValue_variableSum`: the values.
* `EllipticHall.FixedPoint.superpolynomial_unique`: the polynomial is unique.
-/

noncomputable section

namespace EllipticHall.FixedPoint

open MvPolynomial DAHA.TypeA

/-- The DAHA-Jones value at the sum of the variables is `v^n` times the evaluation of the image of
`X_1`. -/
theorem jonesValue_variableSum {K : Type*} [Field K] {n : ℕ} {r v : Kˣ} (hv : (v : K) ^ 2 ≠ 1)
    (hne : evalRho v (variableSum K n) ≠ 0) (g : FreeGroup (Fin 2)) :
    (evaluation n (r ^ 2) v (tauWord n r v g (ofLaurent (variableSum K n))) /
        evalRho v (variableSum K n)) =
      ((v ^ n : Kˣ) : K) * scaledEvaluation n (r ^ 2) 1 v (scalarTauWord n (r ^ 2) 1 v r g
        ((xUnit : (ScaledAlgebra n (r ^ 2) 1 v)ˣ) : ScaledAlgebra n (r ^ 2) 1 v)) := by
  rw [div_eq_iff hne]
  show scaledEvaluation n (r ^ 2) 1 v
    (scalarTauWord n (r ^ 2) 1 v r g (scaledOfLaurent (variableSum K n))) = _
  rw [variableSum, map_sum, map_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ofLaurent_mon_eps, evaluation_word_x hv (Nat.le_of_lt_succ j.2), mul_right_comm,
    show evalRho v (mon (eps j) : Laurent K n) = ((v ^ (2 * (j : ℤ) - n) : Kˣ) : K) by
      simp [evalRho, mon, rhoScalar, eps, Pi.single_apply], ← Units.val_mul,
    ← zpow_natCast v n, ← zpow_add, ← zpow_natCast]
  congr 3
  push_cast
  ring

/-- The substitution `a ↦ -t^(l+1)`. -/
def rankSubst (l : ℕ) : MvPolynomial (Fin 3) ℤ →+* MvPolynomial (Fin 2) ℤ :=
  eval₂Hom (Int.castRingHom _) ![X 0, X 1, -(X 1) ^ (l + 1)]

/-- The substitution keeps the constant term. -/
theorem coeff_zero_rankSubst (l : ℕ) (D : MvPolynomial (Fin 3) ℤ) :
    coeff 0 (rankSubst l D) = coeff 0 D := by
  rw [← constantCoeff_eq, ← constantCoeff_eq]
  refine RingHom.congr_fun (f := constantCoeff.comp (rankSubst l)) (g := constantCoeff)
    (MvPolynomial.ringHom_ext (fun a => by simp [rankSubst]) fun i => ?_) D
  fin_cases i <;> simp [rankSubst]

/-- A polynomial in `q`, `t`, `a` is determined by its values at `a = -t^(l+1)`, `l ≥ 1`. -/
theorem eq_of_rankSubst_eq {D D' : MvPolynomial (Fin 3) ℤ}
    (h : ∀ l, 1 ≤ l → rankSubst l D = rankSubst l D') : D = D' := by
  set e : MvPolynomial (Fin 3) ℤ →+* Polynomial (MvPolynomial (Fin 2) ℤ) :=
    eval₂Hom (Int.castRingHom _) ![Polynomial.C (X 0), Polynomial.C (X 1), Polynomial.X] with he
  set back : Polynomial (MvPolynomial (Fin 2) ℤ) →+* MvPolynomial (Fin 3) ℤ :=
    Polynomial.eval₂RingHom (rename ![0, 1]).toRingHom (X 2) with hback
  have hinj : Function.Injective e := Function.LeftInverse.injective (g := back) fun p =>
    RingHom.congr_fun (f := back.comp e) (g := RingHom.id _)
      (MvPolynomial.ringHom_ext (fun a => by simp [he]) fun i => by
        fin_cases i <;> simp [he, hback]) p
  have heval : ∀ l p, (e p).eval (-(X 1) ^ (l + 1)) = rankSubst l p := fun l p =>
    RingHom.congr_fun (f := (Polynomial.evalRingHom _).comp e) (g := rankSubst l)
      (MvPolynomial.ringHom_ext (fun a => by simp [he, rankSubst]) fun i => by
        fin_cases i <;> simp [he, rankSubst]) p
  refine hinj (Polynomial.eq_of_infinite_eval_eq _ _ (Set.Infinite.mono ?_
    (Set.infinite_range_of_injective
      (f := fun k : ℕ => (-(X 1) ^ (k + 1 + 1) : MvPolynomial (Fin 2) ℤ)) fun i j hij => ?_)))
  · rintro _ ⟨k, rfl⟩
    show Polynomial.eval _ _ = Polynomial.eval _ _
    rw [heval, heval, h (k + 1) (by omega)]
  · have h' := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (2 : ℤ))) hij
    simp only [map_neg, map_pow, eval_X, neg_inj] at h'
    have := pow_right_injective₀ (a := (2 : ℤ)) (by norm_num) (by norm_num) h'
    omega

variable {r v : (FractionRing (MvPolynomial (Fin 2) ℚ))ˣ}
  (hr : (r : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 0))
  (hv : (v : FractionRing (MvPolynomial (Fin 2) ℚ)) =
    algebraMap (MvPolynomial (Fin 2) ℚ) _ (X 1))

include hr hv

/-- Two polynomials with constant term `1` that give the same family up to monomials are equal. -/
theorem superpolynomial_unique {x : ℕ → FractionRing (MvPolynomial (Fin 2) ℚ)}
    {D D' : MvPolynomial (Fin 3) ℤ} (hD : coeff 0 D = 1) (hD' : coeff 0 D' = 1)
    (h : ∀ l, 1 ≤ l → ∃ c d : ℤ, x l = ((r ^ c * v ^ d : (FractionRing
        (MvPolynomial (Fin 2) ℚ))ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) *
      eval₂ (Int.castRingHom _) ![(r : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
        (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
        -((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (l + 1)] D)
    (h' : ∀ l, 1 ≤ l → ∃ c d : ℤ, x l = ((r ^ c * v ^ d : (FractionRing
        (MvPolynomial (Fin 2) ℚ))ˣ) : FractionRing (MvPolynomial (Fin 2) ℚ)) *
      eval₂ (Int.castRingHom _) ![(r : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
        (v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2,
        -((v : FractionRing (MvPolynomial (Fin 2) ℚ)) ^ 2) ^ (l + 1)] D') : D = D' := by
  set K := FractionRing (MvPolynomial (Fin 2) ℚ)
  have hsub : ∀ l p, eval₂ (Int.castRingHom K)
      ![((r ^ 2 : Kˣ) : K), (v : K) ^ 2] (rankSubst l p) =
        eval₂ (Int.castRingHom K)
          ![(r : K) ^ 2, (v : K) ^ 2, -((v : K) ^ 2) ^ (l + 1)] p := fun l p => by
    refine RingHom.congr_fun (f := (eval₂Hom _ _).comp (rankSubst l)) (g := eval₂Hom _ _)
      (MvPolynomial.ringHom_ext (fun a => by simp [rankSubst]) fun i => ?_) p
    fin_cases i <;> simp [rankSubst]
  refine eq_of_rankSubst_eq fun l hl => ?_
  obtain ⟨c, d, h1⟩ := h l hl
  obtain ⟨c', d', h2⟩ := h' l hl
  rw [h2, ← hsub, ← hsub] at h1
  exact (monomial_factor_unique hr hv two_pos (by rw [coeff_zero_rankSubst, hD'])
    (by rw [coeff_zero_rankSubst, hD]) h1).2.2.symm

end EllipticHall.FixedPoint

end
