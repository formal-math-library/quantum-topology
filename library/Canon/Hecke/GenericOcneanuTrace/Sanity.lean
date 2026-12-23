import Canon.Hecke.BraidHom.Sanity
import Canon.Hecke.GenericOcneanuTrace
import Canon.Hecke.IsOcneanuTrace.Sanity
import Canon.Hecke.OcneanuTrace.Sanity
import Canon.Lemmas.Hecke.GenericRing
import Canon.Lemmas.Hecke.LimitTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the Ocneanu trace on the union of the tower over `ℤ[q, q⁻¹, z]`

The functional `HeckeAlgebraB.genericOcneanuTrace` has the three properties by which it is
defined, and a functional on the limit with these properties equals it, so the choice in its
definition is harmless.  Its restrictions to the stages of the tower are the functionals
`HeckeAlgebraB.ocneanuTrace` for the parameters `a = q - 1`, `b = q` and `z`.  The tests give
its values on scalars, on every generator, on the square and the inverse of a generator, on the
product of the first two generators, and on the cube of the first generator, the element of the
trefoil.  On the images of braids it is invariant under conjugation and is multiplied by `z`
and by `q⁻¹ z + q⁻¹ - 1` when a strand is added with a positive and with a negative crossing,
the two properties through which a suitably rescaled trace gives an invariant of the closures of
braids, and the values on three braids that differ at one crossing satisfy the skein relation of
the HOMFLY-PT polynomial.  It is not multiplicative, and the functional induced by the
one-dimensional representation `g ↦ q`, which has the first two of the three properties, is
another functional.

In the values `q` is written out as `Polynomial.C (LaurentPolynomial.T 1)`, its inverse as
`Polynomial.C (LaurentPolynomial.T (-1))`, and `z` is `Polynomial.X`.
-/

namespace HeckeAlgebraB.GenericOcneanuTraceSanity

/-! ### The ring and the quadratic relation -/

/-- The element `genericQ` is invertible, with inverse the Laurent monomial of exponent `-1`,
and the evaluation at the rational point `q = 2`, `z = 3` sends it to `2`. -/
theorem genericQ_mul_inv :
    genericQ * Polynomial.C (LaurentPolynomial.T (-1)) = 1 ∧ genericEval genericQ = 2 := by
  refine ⟨?_, ?_⟩
  · rw [genericQ, ← Polynomial.C_mul, ← LaurentPolynomial.T_add]
    simp
  · rw [genericQ, genericEval_q]

/-- In the algebras on which `genericOcneanuTrace` is defined every generator `g` satisfies
`g ^ 2 = (q - 1) g + q`. -/
theorem T_mul_self (n : ℕ) (i : Fin (n - 1)) :
    T (genericQ - 1) genericQ i * T (genericQ - 1) genericQ i =
      (Polynomial.C (LaurentPolynomial.T 1) - 1 : Polynomial (LaurentPolynomial ℤ)) •
          T (genericQ - 1) genericQ i +
        algebraMap (Polynomial (LaurentPolynomial ℤ)) (HeckeAlgebraB _ (genericQ - 1) genericQ n)
          (Polynomial.C (LaurentPolynomial.T 1)) := by
  rw [HeckeAlgebraB.T_mul_self, genericQ]

/-! ### The three properties, and uniqueness -/

/-- The value at `1` is `1`. -/
theorem apply_one : genericOcneanuTrace 1 = 1 :=
  (Classical.choose_spec exists_genericOcneanuTrace).1

/-- The functional is a trace on the union of the tower. -/
theorem apply_mul_comm (x y : Limit _ _ _) :
    genericOcneanuTrace (x * y) = genericOcneanuTrace (y * x) :=
  (Classical.choose_spec exists_genericOcneanuTrace).2.1 x y

/-- The Markov property: for `x` from the algebra on `n + 1` strands and `g` the last generator
of the algebra on `n + 2` strands, the value at `x * g` is `z` times the value at `x`. -/
theorem apply_mul_T (n : ℕ) (x : HeckeAlgebraB _ _ _ (n + 1)) :
    genericOcneanuTrace
        (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n))) =
      Polynomial.X * genericOcneanuTrace (toLimit _ _ (n + 1) x) :=
  (Classical.choose_spec exists_genericOcneanuTrace).2.2 n x

/-- A linear functional on the union of the tower with the three properties is the functional
`genericOcneanuTrace`: nothing depends on the choice made in the definition. -/
theorem eq_genericOcneanuTrace
    {Tr : Limit (Polynomial (LaurentPolynomial ℤ)) (genericQ - 1) genericQ →ₗ[Polynomial
      (LaurentPolynomial ℤ)] Polynomial (LaurentPolynomial ℤ)}
    (h1 : Tr 1 = 1) (h2 : ∀ x y, Tr (x * y) = Tr (y * x))
    (h3 : ∀ (n : ℕ) (x : HeckeAlgebraB _ _ _ (n + 1)),
      Tr (toLimit _ _ (n + 1) x * toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n))) =
        Polynomial.X * Tr (toLimit _ _ (n + 1) x)) :
    Tr = genericOcneanuTrace :=
  limit_trace_unique h1 h2 h3 apply_one apply_mul_comm apply_mul_T

/-! ### The restrictions to the stages of the tower -/

/-- The value on the image of the algebra on `n` strands is the value of the functional
`ocneanuTrace` on `n` strands for the parameters `a = q - 1`, `b = q` and `z`. -/
theorem apply_toLimit (n : ℕ) (x : HeckeAlgebraB _ _ _ n) :
    genericOcneanuTrace (toLimit _ _ n x) = ocneanuTrace (genericQ - 1) genericQ Polynomial.X n x :=
  limit_trace_apply_toLimit apply_one apply_mul_comm apply_mul_T n x

/-- The restrictions to the stages of the tower form an Ocneanu trace with parameter `z` in the
sense of `IsOcneanuTrace`: a compatible family of traces with the two-sided Markov property. -/
theorem isOcneanuTrace_restrict :
    IsOcneanuTrace (genericQ - 1) genericQ Polynomial.X
      (fun n => genericOcneanuTrace ∘ₗ (toLimit _ _ n).toLinearMap) :=
  isOcneanuTrace_of_limit_trace apply_one apply_mul_comm apply_mul_T

/-- The two-sided Markov property: for `u`, `v` from the algebra on `n + 1` strands and `g` the
last generator of the algebra on `n + 2` strands, the value at `u * g * v` is `z` times the value
at `u * v`. -/
theorem apply_mul_T_mul (n : ℕ) (u v : HeckeAlgebraB _ _ _ (n + 1)) :
    genericOcneanuTrace (toLimit _ _ (n + 1) u *
        toLimit _ _ (n + 2) (T _ _ (n := n + 2) (Fin.last n)) * toLimit _ _ (n + 1) v) =
      Polynomial.X * genericOcneanuTrace (toLimit _ _ (n + 1) (u * v)) := by
  rw [apply_mul_comm, ← mul_assoc, ← map_mul (toLimit _ _ (n + 1)), apply_mul_T,
    map_mul (toLimit _ _ (n + 1)) v u, apply_mul_comm, ← map_mul (toLimit _ _ (n + 1))]

/-! ### Values -/

/-- The value at a scalar is the scalar. -/
theorem apply_algebraMap (r : Polynomial (LaurentPolynomial ℤ)) :
    genericOcneanuTrace (algebraMap _ (Limit _ _ _) r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, apply_one, smul_eq_mul, mul_one]

/-- The value on every generator, at every stage of the tower, is `z`. -/
theorem apply_T (n : ℕ) (i : Fin (n - 1)) :
    genericOcneanuTrace (toLimit _ _ n (T _ _ i)) = Polynomial.X := by
  rw [apply_toLimit, OcneanuTraceSanity.apply_T]

/-- The value on the square of a generator is `(q - 1) z + q`. -/
theorem apply_T_mul_self (n : ℕ) (i : Fin (n - 1)) :
    genericOcneanuTrace (toLimit _ _ n (T _ _ i * T _ _ i)) =
      (Polynomial.C (LaurentPolynomial.T 1) - 1) * Polynomial.X +
        Polynomial.C (LaurentPolynomial.T 1) := by
  rw [apply_toLimit, OcneanuTraceSanity.apply_T_mul_self, genericQ]

/-- The value on the product of the two generators of the algebra on three strands is `z ^ 2`. -/
theorem apply_T_mul_T :
    genericOcneanuTrace (toLimit _ _ 3 (T _ _ (n := 3) 0 * T _ _ (n := 3) 1)) =
      Polynomial.X ^ 2 := by
  rw [apply_toLimit, OcneanuTraceSanity.apply_T_mul_T, sq]

/-- The value on the cube of the generator of the algebra on two strands, the element that
belongs to the trefoil as the closure of a braid on two strands, is
`(q ^ 2 - q + 1) z + q (q - 1)`. -/
theorem apply_trefoil :
    genericOcneanuTrace (toLimit _ _ 2 (T _ _ (n := 2) 0 ^ 3)) =
      (Polynomial.C (LaurentPolynomial.T 1) ^ 2 - Polynomial.C (LaurentPolynomial.T 1) + 1) *
          Polynomial.X +
        Polynomial.C (LaurentPolynomial.T 1) * (Polynomial.C (LaurentPolynomial.T 1) - 1) := by
  rw [apply_toLimit, OcneanuTraceSanity.apply_trefoil, genericQ]

/-- Every generator `g` has an inverse, and the value on it is `q⁻¹ z + q⁻¹ - 1`: the inverse is
`q⁻¹ (g - (q - 1))`. -/
theorem apply_T_inverse (n : ℕ) (i : Fin (n - 1)) :
    ∃ y : HeckeAlgebraB _ _ _ n, T _ _ i * y = 1 ∧ y * T _ _ i = 1 ∧
      genericOcneanuTrace (toLimit _ _ n y) =
        Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X +
          Polynomial.C (LaurentPolynomial.T (-1)) - 1 := by
  have hq : Polynomial.C (LaurentPolynomial.T (-1)) * genericQ = 1 :=
    (mul_comm _ _).trans genericQ_mul_inv.1
  let _ : Invertible genericQ :=
    ⟨Polynomial.C (LaurentPolynomial.T (-1)), hq, (mul_comm _ _).trans hq⟩
  refine ⟨_, T_mul_inv _ _ i, inv_mul_T _ _ i, ?_⟩
  rw [apply_toLimit, map_smul, map_sub, map_smul, OcneanuTraceSanity.apply_T,
    OcneanuTraceSanity.apply_one, smul_eq_mul, smul_eq_mul]
  show Polynomial.C (LaurentPolynomial.T (-1)) * (Polynomial.X - (genericQ - 1) * 1) = _
  linear_combination (-1 : Polynomial (LaurentPolynomial ℤ)) * hq

/-! ### Braids and the Markov moves -/

/-- The functional takes the same value on the images of conjugate braids. -/
theorem apply_braidHom_conj [Invertible genericQ] (n : ℕ) (α β : Braid.BraidGroup n) :
    genericOcneanuTrace (toLimit _ _ n (braidHom (genericQ - 1) genericQ n (α * β * α⁻¹))) =
      genericOcneanuTrace (toLimit _ _ n (braidHom (genericQ - 1) genericQ n β)) :=
  Sanity.BraidHom.isOcneanuTrace_apply_conj isOcneanuTrace_restrict α β

/-- Adding a strand to a braid on `n + 1` strands, with a positive crossing of the last two
strands, multiplies the value on the image of the braid by `z`. -/
theorem apply_braidHom_mul_σ [Invertible genericQ] (n : ℕ) (β : Braid.BraidGroup (n + 1)) :
    genericOcneanuTrace (toLimit _ _ (n + 2) (braidHom (genericQ - 1) genericQ (n + 2)
        (Braid.BraidGroup.inclSucc (n + 1) β * Braid.BraidGroup.σ (n := n + 2) (Fin.last n)))) =
      Polynomial.X *
        genericOcneanuTrace (toLimit _ _ (n + 1) (braidHom (genericQ - 1) genericQ (n + 1) β)) :=
  Sanity.BraidHom.isOcneanuTrace_apply_mul_σ isOcneanuTrace_restrict n β

/-- Adding a strand to a braid on `n + 1` strands, with a negative crossing of the last two
strands, multiplies the value on the image of the braid by `q⁻¹ z + q⁻¹ - 1`. -/
theorem apply_braidHom_mul_σ_inv [Invertible genericQ] (n : ℕ) (β : Braid.BraidGroup (n + 1)) :
    genericOcneanuTrace (toLimit _ _ (n + 2) (braidHom (genericQ - 1) genericQ (n + 2)
        (Braid.BraidGroup.inclSucc (n + 1) β *
          (Braid.BraidGroup.σ (n := n + 2) (Fin.last n))⁻¹))) =
      (Polynomial.C (LaurentPolynomial.T (-1)) * Polynomial.X +
          Polynomial.C (LaurentPolynomial.T (-1)) - 1) *
        genericOcneanuTrace (toLimit _ _ (n + 1) (braidHom (genericQ - 1) genericQ (n + 1) β)) := by
  have h := Sanity.BraidHom.isOcneanuTrace_apply_mul_σ_inv isOcneanuTrace_restrict n β
  have hq : ⅟genericQ = Polynomial.C (LaurentPolynomial.T (-1)) :=
    invOf_eq_right_inv genericQ_mul_inv.1
  rw [hq] at h
  refine h.trans ?_
  congr 1
  linear_combination (-1 : Polynomial (LaurentPolynomial ℤ)) * genericQ_mul_inv.1

/-- The value on the image of the braid `σ₀ ^ 3` on two strands, whose closure is a trefoil, is
`(q ^ 2 - q + 1) z + q (q - 1)`. -/
theorem apply_braidHom_σ_pow_three [Invertible genericQ] :
    genericOcneanuTrace (toLimit _ _ 2 (braidHom (genericQ - 1) genericQ 2
        (Braid.BraidGroup.σ (n := 2) 0 ^ 3))) =
      (Polynomial.C (LaurentPolynomial.T 1) ^ 2 - Polynomial.C (LaurentPolynomial.T 1) + 1) *
          Polynomial.X +
        Polynomial.C (LaurentPolynomial.T 1) * (Polynomial.C (LaurentPolynomial.T 1) - 1) := by
  rw [map_pow, Sanity.BraidHom.apply_σ, apply_trefoil]

/-- The skein relation of the HOMFLY-PT polynomial, for the values on the images of braids:
replacing a crossing `σ i` of a braid by no crossing and by the opposite crossing gives three
braids whose values satisfy `tr (x σᵢ y) = (q - 1) tr (x y) + q tr (x σᵢ⁻¹ y)`. -/
theorem apply_braidHom_skein [Invertible genericQ] (n : ℕ) (x y : Braid.BraidGroup n)
    (i : Fin (n - 1)) :
    genericOcneanuTrace (toLimit _ _ n (braidHom (genericQ - 1) genericQ n
        (x * Braid.BraidGroup.σ i * y))) =
      (Polynomial.C (LaurentPolynomial.T 1) - 1) *
          genericOcneanuTrace (toLimit _ _ n (braidHom (genericQ - 1) genericQ n (x * y))) +
        Polynomial.C (LaurentPolynomial.T 1) *
          genericOcneanuTrace (toLimit _ _ n (braidHom (genericQ - 1) genericQ n
            (x * (Braid.BraidGroup.σ i)⁻¹ * y))) := by
  rw [Sanity.BraidHom.apply_skein, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]
  rfl

/-! ### What the functional is not -/

/-- The functional is not multiplicative: the value on the square of the generator on two
strands is not the square of the value on the generator. -/
theorem not_multiplicative :
    genericOcneanuTrace (toLimit _ _ 2 (T _ _ (n := 2) 0 * T _ _ (n := 2) 0)) ≠
      genericOcneanuTrace (toLimit _ _ 2 (T _ _ (n := 2) 0)) *
        genericOcneanuTrace (toLimit _ _ 2 (T _ _ (n := 2) 0)) := by
  rw [apply_T_mul_self, apply_T]
  intro h
  have := congrArg genericEval h
  simp only [map_add, map_mul, map_sub, map_one, genericEval_X, genericEval_q] at this
  norm_num at this

/-- The one-dimensional representation `g ↦ q` induces a linear functional on the union of the
tower that takes the value `1` at `1` and is a trace, but it is not the Ocneanu trace: its
value on the generator on two strands is `q`, not `z`. -/
theorem exists_trace_ne :
    ∃ χ : Limit (Polynomial (LaurentPolynomial ℤ)) (genericQ - 1) genericQ →ₗ[Polynomial
        (LaurentPolynomial ℤ)] Polynomial (LaurentPolynomial ℤ),
      χ 1 = 1 ∧ (∀ x y, χ (x * y) = χ (y * x)) ∧ χ ≠ genericOcneanuTrace := by
  have hr : genericQ * genericQ = (genericQ - 1) * genericQ + genericQ := by ring
  have hχ := IsOcneanuTraceSanity.character_isOcneanuTrace genericQ hr
  refine ⟨Limit.liftLinear _ _ (fun n => (character _ _ _ hr n).toLinearMap) hχ.map_incl, ?_,
    fun x y => ?_, fun h => ?_⟩
  · rw [← map_one (toLimit _ _ 0), Limit.liftLinear_toLimit, hχ.map_one]
  · obtain ⟨n, x', y', rfl, rfl⟩ := exists_toLimit_eq₂ _ _ x y
    rw [← map_mul, ← map_mul, Limit.liftLinear_toLimit, Limit.liftLinear_toLimit,
      hχ.map_mul_comm]
  · have h1 := congrArg (fun f : Limit (Polynomial (LaurentPolynomial ℤ)) _ _ →ₗ[_] _ =>
      f (toLimit _ _ 2 (T _ _ (n := 2) 0))) h
    simp only [Limit.liftLinear_toLimit] at h1
    rw [apply_T] at h1
    have h2 : (character _ _ _ hr 2).toLinearMap (T _ _ (n := 2) 0) = genericQ := hχ.apply_T 0
    have := congrArg genericEval (h2.symm.trans h1)
    rw [genericEval_X, genericQ_mul_inv.2] at this
    norm_num at this

end HeckeAlgebraB.GenericOcneanuTraceSanity
