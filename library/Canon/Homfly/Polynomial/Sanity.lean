/-
Tests for the HOMFLY polynomial of an oriented link of the 3-sphere.
-/
import Canon.Homfly.Invariant.Sanity
import Canon.Homfly.Polynomial
import Canon.Homfly.Witnesses.HopfValue
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PolynomialExists
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the HOMFLY polynomial `P_L(l, m)`

The function `Homfly.polynomial` is a HOMFLY polynomial with the parameters `l⁻¹` and `m`, and
every such function equals it, so the choice in its definition is harmless.  The tests state the
invariance, the normalisation and the skein relation in the variables `l` and `m`, for skein
triples in a ball and for skein triples of diagrams; identify the polynomial of a link with the
value on its diagrams of the invariants of diagrams `LinkPoly.IsHomflyPT`; compute the
polynomial of the trivial links, of the left-handed trefoil and of the Hopf link and its mirror
image; show that it tells the trefoil from the unknot and the Hopf link from its mirror image;
and show that it becomes `1` on every link when `m` is given the value `l⁻¹ - l`.

In the statements `l` is `C (T 1)`, its inverse is `C (T (-1))`, and `m` is `T 1`.
-/

namespace Homfly.PolynomialSanity

open scoped Manifold

open Knot LaurentPolynomial

/-- The value of the unit `laurentV⁻¹` is `l⁻¹`. -/
theorem val_laurentV_inv :
    ((laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) = C (T (-1)) :=
  rfl

/-- The variable `m` is not a zero divisor. -/
theorem isLeftRegular_T :
    IsLeftRegular (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) :=
  (isUnit_T 1).isRegular.left

/-- The element `δ = (l⁻¹ - l) m⁻¹` satisfies `m δ = l⁻¹ - l`. -/
theorem T_mul_delta :
    (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * (C (T (-1) - T 1) * T (-1)) =
      ((laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ)) -
        (((laurentV⁻¹)⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
          LaurentPolynomial (LaurentPolynomial ℤ)) := by
  have hz : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) * T (-1) = 1 := by
    rw [← T_add, add_neg_cancel, T_zero]
  rw [inv_inv, val_laurentV_inv, map_sub]
  show _ = C (T (-1)) - C (T 1)
  linear_combination (C (T (-1)) - C (T 1)) * hz

/-! ### The characterisation, and uniqueness -/

/-- The function `polynomial` is a HOMFLY polynomial with the parameters `l⁻¹` and `m`. -/
theorem isHomflyPolynomial :
    IsHomflyPolynomial laurentV⁻¹ (T 1)
      (fun (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) =>
        polynomial L) :=
  Classical.choose_spec exists_isHomflyPolynomial_laurent

/-- A HOMFLY polynomial with the parameters `l⁻¹` and `m` takes the value `polynomial L` on
every link `L`: nothing depends on the choice made in the definition. -/
theorem eq_polynomial
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      LaurentPolynomial (LaurentPolynomial ℤ)}
    (h : IsHomflyPolynomial laurentV⁻¹ (T 1) P) (n : ℕ)
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    P n L = polynomial L :=
  congrFun (congrFun (h.ext isHomflyPolynomial) n) L

/-- Equivalent oriented links have the same HOMFLY polynomial. -/
theorem polynomial_eq_of_equivalent {n : ℕ}
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : L.Equivalent L') : polynomial L = polynomial L' :=
  isHomflyPolynomial.1 n L L' h

/-- The HOMFLY polynomial of the unknot is `1`. -/
theorem polynomial_unknot : polynomial unknot.toSphere = 1 :=
  isHomflyPolynomial.2.1

/-- The skein relation `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` for three links that form a skein
triple of diagrams. -/
theorem polynomial_skein_of_isLinkSkeinTriple {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Diagram.IsLinkSkeinTriple Kp Km K0) :
    C (T (-1)) * polynomial Kp - C (T 1) * polynomial Km = T 1 * polynomial K0 := by
  have h1 := isHomflyPolynomial.linkSkein h
  rw [inv_inv] at h1
  exact h1

/-- The skein relation `l⁻¹ P(L₊) - l P(L₋) = m P(L₀)` for three links that agree outside a
coordinate ball of the 3-sphere and are a positive crossing, a negative crossing and the
smoothing that respects the orientations inside it. -/
theorem polynomial_skein {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Knot.IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0) :
    C (T (-1)) * polynomial Kp - C (T 1) * polynomial Km = T 1 * polynomial K0 := by
  have h1 := isHomflyPolynomial.2.2.1 n m Kp Km K0 h
  rw [inv_inv] at h1
  exact h1

/-- The polynomial of a link is the value, on every oriented diagram of the link, of every
function on oriented diagrams that satisfies `LinkPoly.IsHomflyPT` with the parameters `l⁻¹`
and `m`. -/
theorem polynomial_eq_of_isHomflyPT
    {F : (Σ D : Diagram.PD, D.Orientation) → LaurentPolynomial (LaurentPolynomial ℤ)}
    (hF : LinkPoly.IsHomflyPT laurentV⁻¹ (T 1) F) {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
    (D : Σ D : Diagram.PD, D.Orientation) (hD : D.1.IsDiagramOfSphere D.2 L) :
    polynomial L = F D :=
  InvariantSanity.eq_of_isHomflyPT isHomflyPolynomial hF n L D hD

/-! ### Values -/

/-- The trivial link with `n + 1` components has the HOMFLY polynomial `((l⁻¹ - l) m⁻¹) ^ n`. -/
theorem polynomial_unlink (n : ℕ) :
    polynomial (unlink (n + 1)).toSphere = (C (T (-1) - T 1) * T (-1)) ^ n := by
  have h1 := InvariantSanity.unlink_value isHomflyPolynomial n
  rw [inv_inv, val_laurentV_inv] at h1
  have hz : (T 1 : LaurentPolynomial (LaurentPolynomial ℤ)) ^ n * T (-1) ^ n = 1 := by
    rw [← mul_pow, ← T_add, add_neg_cancel, T_zero, one_pow]
  have h2 : (C (T (-1)) - C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) ^ n =
      T 1 ^ n * polynomial (unlink (n + 1)).toSphere := h1.symm
  rw [mul_pow, map_sub, h2]
  linear_combination (-polynomial (unlink (n + 1)).toSphere) * hz

/-- The trivial link with two components has the HOMFLY polynomial `(l⁻¹ - l) m⁻¹`. -/
theorem polynomial_unlink_two :
    polynomial (unlink 2).toSphere = C (T (-1) - T 1) * T (-1) := by
  rw [polynomial_unlink 1, pow_one]

/-- A function with `Homfly.IsHomflyPolynomial` takes the value `(2 a² - a⁴) + a² z²` on the
left-handed trefoil, when `z` divides `a - a⁻¹`. -/
theorem leftTrefoil_value {R : Type} [CommRing R] {a : Rˣ} {z δ : R}
    (hδ : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R))
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (h : IsHomflyPolynomial a z P) :
    P 0 leftTrefoil.toSphere = 2 * (a : R) ^ 2 - (a : R) ^ 4 + (a : R) ^ 2 * z ^ 2 := by
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z δ hδ
  rw [InvariantSanity.eq_of_isHomflyPT h hF 0 _ ⟨_, _⟩
    Diagram.PD.PresentsSanity.isDiagramOfSphere_leftTrefoil]
  exact LinkPoly.HomflySanity.trefoilLeft_value hF

/-- The left-handed trefoil has the HOMFLY polynomial `2 l⁻² - l⁻⁴ + l⁻² m²`. -/
theorem polynomial_leftTrefoil :
    polynomial leftTrefoil.toSphere = C (2 * T (-2) - T (-4)) + C (T (-2)) * T 2 := by
  rw [leftTrefoil_value T_mul_delta isHomflyPolynomial,
    val_laurentV_inv]
  simp only [map_sub, map_mul, map_ofNat, ← map_pow, T_pow]
  norm_num

/-- The standard Hopf link, whose linking number is `-1`, has the HOMFLY polynomial
`(l⁻³ - l⁻¹) m⁻¹ - l⁻¹ m`. -/
theorem polynomial_hopfLink :
    polynomial hopfLink.toSphere = C (T (-3) - T (-1)) * T (-1) - C (T (-1)) * T 1 := by
  rw [hopfLink_value T_mul_delta isHomflyPolynomial, val_laurentV_inv]
  simp only [map_sub, ← map_pow, T_pow, ← mul_assoc, ← map_mul, ← T_add, mul_sub]
  norm_num

/-- The mirror image of the standard Hopf link, whose linking number is `1`, has the HOMFLY
polynomial `l m + (l - l³) m⁻¹`. -/
theorem polynomial_hopfLink_mirror :
    polynomial hopfLink.mirror.toSphere = C (T 1) * T 1 + C (T 1 - T 3) * T (-1) := by
  rw [hopfLink_mirror_value T_mul_delta isHomflyPolynomial, inv_inv]
  show C (T 1) * T 1 + C (T 1) ^ 2 * (C (T (-1) - T 1) * T (-1)) = _
  simp only [map_sub, ← map_pow, T_pow, ← mul_assoc, ← map_mul, ← T_add, mul_sub]
  norm_num

/-! ### What the polynomial tells apart, and a specialisation -/

/-- The HOMFLY polynomial tells the left-handed trefoil from the unknot. -/
theorem polynomial_leftTrefoil_ne_unknot :
    polynomial leftTrefoil.toSphere ≠ polynomial unknot.toSphere := by
  rw [polynomial_leftTrefoil, polynomial_unknot]
  intro h
  have := congrArg laurentEval h
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one, laurentEval_C_T, laurentEval_T] at this
  norm_num at this

/-- The HOMFLY polynomial tells the Hopf link from its mirror image. -/
theorem polynomial_hopfLink_ne_mirror :
    polynomial hopfLink.toSphere ≠ polynomial hopfLink.mirror.toSphere := by
  rw [polynomial_hopfLink, polynomial_hopfLink_mirror]
  intro h
  have := congrArg laurentEval h
  simp only [map_add, map_sub, map_mul, laurentEval_C_T, laurentEval_T] at this
  norm_num at this

/-- The left-handed trefoil does not have the polynomial `2 l² - l⁴ + l² m²`, the expression
with `l` in the place of `l⁻¹`, which belongs to the right-handed trefoil. -/
theorem polynomial_leftTrefoil_ne :
    polynomial leftTrefoil.toSphere ≠ C (2 * T 2 - T 4) + C (T 2) * T 2 := by
  rw [polynomial_leftTrefoil]
  intro h
  have := congrArg laurentEval h
  simp only [map_add, map_sub, map_mul, map_ofNat, laurentEval_C_T, laurentEval_T] at this
  norm_num at this

/-- The specialisation `m = l⁻¹ - l`: a ring homomorphism to a commutative ring that sends `m`
to the image of `l⁻¹ - l` sends the HOMFLY polynomial of every link to `1`. -/
theorem map_polynomial_eq_one {S : Type*} [CommRing S]
    (f : LaurentPolynomial (LaurentPolynomial ℤ) →+* S)
    (hf : f (T 1) = f (C (T (-1))) - f (C (T 1))) {n : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    f (polynomial L) = 1 := by
  have hreg : IsLeftRegular (f (T 1)) := ((isUnit_T 1).map f).isRegular.left
  have h1 := InvariantSanity.isHomflyPolynomial_map f isHomflyPolynomial hreg
  have e : f (T 1) =
      ((Units.map (f : LaurentPolynomial (LaurentPolynomial ℤ) →* S) laurentV⁻¹ : Sˣ) : S) -
        (((Units.map (f : LaurentPolynomial (LaurentPolynomial ℤ) →* S) laurentV⁻¹)⁻¹ : Sˣ) :
          S) := by
    rw [← map_inv, inv_inv]
    exact hf
  rw [e] at h1 hreg
  exact InvariantSanity.isHomflyPolynomial_unique h1
    (InvariantSanity.isHomflyPolynomial_one _ hreg) n L

end Homfly.PolynomialSanity
