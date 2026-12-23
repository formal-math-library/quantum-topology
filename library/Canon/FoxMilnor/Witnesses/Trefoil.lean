/-
The trefoil knot is not topologically slice: the Fox–Milnor obstruction at work.
-/
import Canon.Lemmas.Alexander.TorusKnot
import Canon.Lemmas.FoxMilnor.SliceObstruction
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The trefoil and the Fox–Milnor obstruction

The torus knot `T(2, 3)` of the unit sphere of `ℝ⁴`, the trefoil, has the Alexander polynomial
`T ^ 2 - T + 1`, whose value at `-1` is `3`.  As `3` is not a square, this polynomial is not of
the form `± T ^ k * f(T) * f(T⁻¹)`.  This file checks, with complete proofs, that the trefoil
satisfies both hypotheses of the Fox–Milnor obstruction to concordance, and that the obstruction
applies: the trefoil is not concordant to the unknot, and it bounds no locally flat disc in the
closed unit ball.

## Main results

* `FoxMilnor.trefoil_no_factorization`: the Alexander polynomial of the trefoil is not
  `± T ^ k * f(T) * f(T⁻¹)`.
* `FoxMilnor.trefoil_not_isSquare_determinant`: the determinant `3` of the trefoil is not a
  square.
* `FoxMilnor.trefoil_not_concordant_unknot`, `FoxMilnor.trefoil_not_isTopologicallySlice`: the
  trefoil is not concordant to the unknot, and it is not topologically slice.
-/

open LaurentPolynomial Metric
open scoped Manifold

namespace FoxMilnor

/-- The Laurent polynomial `T ^ 2 - T + 1` is an Alexander polynomial of the trefoil, the torus
knot `T(2, 3)` of the unit sphere of `ℝ⁴`. -/
theorem trefoil_isAlexanderPolynomial (h : Int.gcd 2 3 = 1) :
    Alexander.IsAlexanderPolynomial ↥((Knot.torusKnot 2 3 h).carrier)ᶜ (T 2 - T 1 + 1) :=
  (Alexander.isAlexanderPolynomial_torusKnot_two_three_complement_iff h _).2 (Associated.refl _)

/-- The value at `-1` of the Alexander polynomial `T ^ 2 - T + 1` of the trefoil is `3`: the
determinant of the trefoil is `3`. -/
theorem trefoil_determinant :
    |eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (T 2 - T 1 + 1 : ℤ[T;T⁻¹])| = 3 := by
  rw [map_add, map_sub, eval₂_T, eval₂_T, map_one]
  norm_num

/-- The determinant of the trefoil is not the square of an integer: the trefoil satisfies the
hypothesis of the determinant form of the Fox–Milnor obstruction. -/
theorem trefoil_not_isSquare_determinant :
    ¬ IsSquare |eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (T 2 - T 1 + 1 : ℤ[T;T⁻¹])| := by
  rw [trefoil_determinant]
  rintro ⟨r, hr⟩
  have h1 : r.natAbs * r.natAbs = 3 := by
    have := congrArg Int.natAbs hr
    simpa [Int.natAbs_mul] using this.symm
  have h2 : r.natAbs ≤ 3 := by nlinarith
  interval_cases r.natAbs <;> omega

/-- The Alexander polynomial `T ^ 2 - T + 1` of the trefoil is not `± T ^ k * f(T) * f(T⁻¹)`
for any integer `k` and any integral Laurent polynomial `f`: the value of such a product at `-1`
is `± f(-1) ^ 2`, and `3` is not a square.  So the trefoil satisfies the hypothesis of the
Fox–Milnor obstruction. -/
theorem trefoil_no_factorization :
    ¬ ∃ (f : ℤ[T;T⁻¹]) (k : ℤ),
      (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) = T k * f * invert f ∨
        (T 2 - T 1 + 1 : ℤ[T;T⁻¹]) = -(T k * f * invert f) := by
  rintro ⟨f, k, hf⟩
  have hT : |(((-1 : ℤˣ) ^ k : ℤˣ) : ℤ)| = 1 := by
    rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ k) with h | h <;> rw [h] <;> simp
  have key : |eval₂ (RingHom.id ℤ) (-1 : ℤˣ) (T k * f * invert f)| =
      eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f * eval₂ (RingHom.id ℤ) (-1 : ℤˣ) f := by
    rw [map_mul, map_mul, eval₂_T, eval₂_invert, inv_neg, inv_one, mul_assoc, abs_mul, hT,
      one_mul, abs_mul_self]
  refine trefoil_not_isSquare_determinant ?_
  rcases hf with hf | hf
  · rw [hf, key]
    exact ⟨_, rfl⟩
  · rw [hf, map_neg, abs_neg, key]
    exact ⟨_, rfl⟩

/-- **The trefoil is not concordant to the unknot**: its determinant `3` is not a square. -/
theorem trefoil_not_concordant_unknot (h : Int.gcd 2 3 = 1) :
    ¬ Knot.Concordant (Knot.torusKnot 2 3 h) Knot.unknot.toSphere :=
  (not_concordant_and_not_isTopologicallySlice_of_not_isSquare _
    (trefoil_isAlexanderPolynomial h) trefoil_not_isSquare_determinant).1

/-- **The trefoil is not topologically slice.**  The trefoil of the unit sphere of `ℝ⁴` bounds
no locally flat proper disc in the closed unit ball: its determinant `3` is not a square. -/
theorem trefoil_not_isTopologicallySlice (h : Int.gcd 2 3 = 1) :
    ¬ TopManifold.IsTopologicallySlice
      ({p | ∃ q ∈ (Knot.torusKnot 2 3 h).carrier, (q : EuclideanSpace ℝ (Fin 4)) = p} :
        Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
  (not_concordant_and_not_isTopologicallySlice_of_not_isSquare _
    (trefoil_isAlexanderPolynomial h) trefoil_not_isSquare_determinant).2

end FoxMilnor
