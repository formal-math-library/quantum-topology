import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Polynomials

/-!
# The polynomials of the two Khovanov–Rozansky libraries

The divided differences given by recursions agree with those formed by dividing: both are natural
in ring homomorphisms and satisfy the defining equations, and in a polynomial ring with one
variable for each argument the divisor may be cancelled.
-/

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (powerSum powerSumDiffSum powerSumDiffProd crossCoeff
  map_powerSumDiffSum map_powerSumDiffProd map_crossCoeff sub_mul_powerSumDiffSum
  sub_mul_powerSumDiffProd crossCoeff_spec)

variable {A : Type*} [CommRing A]

/-- The power sum given by a recursion is the Dickson polynomial. -/
theorem powerSum_eq_powerSumPoly (n : ℕ) (s p : A) :
    powerSum s p (n + 1) = _root_.KhovanovRozansky.powerSumPoly n s p := by
  unfold _root_.KhovanovRozansky.powerSumPoly
  generalize n + 1 = m
  induction m using Nat.twoStepInduction with
  | zero => simp [powerSum]; norm_num
  | one => simp [powerSum]
  | more m ih ih' =>
    rw [Polynomial.dickson_add_two]
    simp [powerSum, ih, ih']

/-- Two functions of four elements that commute with ring homomorphisms are equal as soon as
their values at the four variables, times one nonzero polynomial, are equal. -/
theorem eq_of_natural_of_mul_eq (F G : (R : Type) → [CommRing R] → (Fin 4 → R) → R)
    (hF : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) x, φ (F R x) = F S (φ ∘ x))
    (hG : ∀ (R S : Type) [CommRing R] [CommRing S] (φ : R →+* S) x, φ (G R x) = G S (φ ∘ x))
    (d : MvPolynomial (Fin 4) ℤ) (hd : d ≠ 0)
    (h : F (MvPolynomial (Fin 4) ℤ) MvPolynomial.X * d = G _ MvPolynomial.X * d)
    (R : Type) [CommRing R] (x : Fin 4 → R) : F R x = G R x := by
  have hx : MvPolynomial.eval₂Hom (Int.castRingHom R) x ∘ MvPolynomial.X = x := by
    funext i
    simp
  have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) x) (mul_right_cancel₀ hd h)
  rwa [hF, hG, hx] at this

variable {R : Type} [CommRing R]

/-- The two first polynomials of a wide edge agree. -/
theorem wideEdgeFirst_eq (n : ℕ) (x₁ x₂ x₃ x₄ : R) :
    Canon.LinkHomology.KhovanovRozansky.wideEdgeFirst n x₁ x₂ x₃ x₄ =
      _root_.KhovanovRozansky.wideEdgeU₁ n x₁ x₂ x₃ x₄ := by
  refine eq_of_natural_of_mul_eq
    (fun R _ x => powerSumDiffSum (x 0 + x 1) (x 2 + x 3) (x 0 * x 1) (n + 1))
    (fun R _ x => _root_.KhovanovRozansky.wideEdgeU₁ n (x 0) (x 1) (x 2) (x 3))
    (fun R S _ _ φ x => by simp [map_powerSumDiffSum])
    (fun R S _ _ φ x => _root_.KhovanovRozansky.map_wideEdgeU₁ φ n _ _ _ _)
    (MvPolynomial.X 0 + MvPolynomial.X 1 - (MvPolynomial.X 2 + MvPolynomial.X 3)) ?_ ?_ R
    ![x₁, x₂, x₃, x₄]
  · intro h
    have := congrArg (MvPolynomial.eval ![(1 : ℤ), 0, 0, 0]) h
    simp at this
  · rw [mul_comm, sub_mul_powerSumDiffSum, _root_.KhovanovRozansky.wideEdgeU₁_mul, powerSum_eq_powerSumPoly,
      powerSum_eq_powerSumPoly]

/-- The two second polynomials of a wide edge agree. -/
theorem wideEdgeSecond_eq (n : ℕ) (x₁ x₂ x₃ x₄ : R) :
    Canon.LinkHomology.KhovanovRozansky.wideEdgeSecond n x₁ x₂ x₃ x₄ =
      _root_.KhovanovRozansky.wideEdgeU₂ n x₁ x₂ x₃ x₄ := by
  refine eq_of_natural_of_mul_eq
    (fun R _ x => powerSumDiffProd (x 2 + x 3) (x 0 * x 1) (x 2 * x 3) (n + 1))
    (fun R _ x => _root_.KhovanovRozansky.wideEdgeU₂ n (x 0) (x 1) (x 2) (x 3))
    (fun R S _ _ φ x => by simp [map_powerSumDiffProd])
    (fun R S _ _ φ x => _root_.KhovanovRozansky.map_wideEdgeU₂ φ n _ _ _ _)
    (MvPolynomial.X 0 * MvPolynomial.X 1 - MvPolynomial.X 2 * MvPolynomial.X 3) ?_ ?_ R
    ![x₁, x₂, x₃, x₄]
  · intro h
    have := congrArg (MvPolynomial.eval ![(1 : ℤ), 1, 0, 0]) h
    simp at this
  · rw [mul_comm, sub_mul_powerSumDiffProd, _root_.KhovanovRozansky.wideEdgeU₂_mul, powerSum_eq_powerSumPoly,
      powerSum_eq_powerSumPoly]

/-- The two coefficients of the maps at a crossing agree. -/
theorem crossCoeff_eq (n : ℕ) (x₁ x₂ x₃ x₄ : R) :
    crossCoeff x₁ x₂ x₃ x₄ (n + 1) =
      _root_.KhovanovRozansky.crossingQuot n x₁ x₂ x₃ x₄ := by
  refine eq_of_natural_of_mul_eq (fun R _ x => crossCoeff (x 0) (x 1) (x 2) (x 3) (n + 1))
    (fun R _ x => _root_.KhovanovRozansky.crossingQuot n (x 0) (x 1) (x 2) (x 3))
    (fun R S _ _ φ x => map_crossCoeff φ _ _ _ _ _)
    (fun R S _ _ φ x => _root_.KhovanovRozansky.map_crossingQuot φ n _ _ _ _)
    (MvPolynomial.X 0 - MvPolynomial.X 3) ?_ ?_ R ![x₁, x₂, x₃, x₄]
  · intro h
    exact absurd (MvPolynomial.X_injective (sub_eq_zero.1 h)) (by decide)
  · rw [mul_comm, crossCoeff_spec, _root_.KhovanovRozansky.crossingQuot_mul_sub,
      ← wideEdgeFirst_eq, ← wideEdgeSecond_eq]
    simp [Canon.LinkHomology.KhovanovRozansky.wideEdgeFirst,
      Canon.LinkHomology.KhovanovRozansky.wideEdgeSecond,
      Canon.LinkHomology.KhovanovRozansky.arcPolynomial, _root_.KhovanovRozansky.arcPoly]

end Canon.Bridge.KhovanovRozansky
