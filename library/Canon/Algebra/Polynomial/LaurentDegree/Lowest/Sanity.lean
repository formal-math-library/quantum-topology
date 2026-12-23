import Canon.Algebra.Polynomial.LaurentDegree.Lowest

open LaurentPolynomial

namespace LaurentPolynomial.LowestDegreeSanity

/-- The support of a sum of two distinct monomials `T m + T n` is `{m, n}`. -/
theorem support_T_add_T {m n : ℤ} (h : m ≠ n) :
    (T m + T n : ℤ[T;T⁻¹]).coeff.support = {m, n} := by
  rw [T, T, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single]
  exact Finsupp.support_single_add_single h one_ne_zero one_ne_zero

/-- The support of the monomial `T n` is `{n}`. -/
theorem support_T (n : ℤ) : (T n : ℤ[T;T⁻¹]).coeff.support = {n} := by
  rw [T, AddMonoidAlgebra.coeff_single]
  exact Finsupp.support_single n one_ne_zero

/-- The lowest degree of `T (-2) + T 3` over `ℤ` is `-2` (support `{-2, 3}`,
minimum `-2`). Catches definitions that read `3`, `2`, `-1` or `⊤` here.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem lowestDegree_T_neg_two_add_T_three :
    lowestDegree (T (-2) + T 3 : ℤ[T;T⁻¹]) = ((-2 : ℤ) : WithTop ℤ) := by
  rw [lowestDegree, support_T_add_T (by decide), Finset.min_insert, Finset.min_singleton,
    ← WithTop.coe_min]
  rfl

/-- Non-example: the lowest degree of `T (-2) + T 3` over `ℤ` is not
`3`, the highest exponent.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem lowestDegree_T_neg_two_add_T_three_ne_three :
    lowestDegree (T (-2) + T 3 : ℤ[T;T⁻¹]) ≠ ((3 : ℤ) : WithTop ℤ) := by
  rw [lowestDegree_T_neg_two_add_T_three]
  exact WithTop.coe_injective.ne (by decide)

/-- The degenerate case: the lowest degree of the zero Laurent polynomial over `ℤ` is `⊤`.
Catches a definition with a junk `0`.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem lowestDegree_zero : lowestDegree (0 : ℤ[T;T⁻¹]) = ⊤ := by
  rw [lowestDegree, AddMonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.min_empty]

/-- For every integer `n`, the lowest degree of the monomial `T n` over `ℤ` is `n`.
Catches a definition that reads `-1` at `n = 1`, one that reads `1` at `n = -1`, and one that reads `n + 1`.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem lowestDegree_T (n : ℤ) : lowestDegree (T n : ℤ[T;T⁻¹]) = (n : WithTop ℤ) := by
  rw [lowestDegree, support_T, Finset.min_singleton]

/-- The lowest degree of a Laurent polynomial over `ℤ` is `⊤` exactly at `0`.
Catches a definition that fails at `0` and one that fails at `T 0`.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem lowestDegree_eq_top_iff (f : ℤ[T;T⁻¹]) : lowestDegree f = ⊤ ↔ f = 0 :=
  (Finset.min_eq_top.trans Finset.max_eq_bot.symm).trans degree_eq_bot_iff

/-- Mirroring Futer–Kalfagianni–Purcell, pdf p. 5 (`q` replaced with `q^{−1}`): for a Laurent
polynomial `f` over `ℤ` whose lowest degree is not `⊤` and such that `invert f` has highest degree
not `⊥`, the lowest degree of `f` is minus the highest degree of `invert f`, as integers. No
negation on `WithBot ℤ` is used. Catches definitions that shift or reflect the value.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem untop_lowestDegree_eq_neg_unbot_degree_invert (f : ℤ[T;T⁻¹])
    (h : lowestDegree f ≠ ⊤) (h' : (invert f).degree ≠ ⊥) :
    (lowestDegree f).untop h = -((invert f).degree.unbot h') := by
  have ha : f.coeff.support.min = (((lowestDegree f).untop h : ℤ) : WithTop ℤ) :=
    (WithTop.coe_untop _ h).symm
  have hc : (invert f).coeff.support.max = (((invert f).degree.unbot h' : ℤ) : WithBot ℤ) :=
    (WithBot.coe_unbot _ h').symm
  generalize (lowestDegree f).untop h = a at ha ⊢
  generalize (invert f).degree.unbot h' = c at hc ⊢
  have mem_invert (n : ℤ) : n ∈ (invert f).coeff.support ↔ -n ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff, Finsupp.mem_support_iff, invert_apply]
  have h1 : -a ≤ c := by
    have hle := Finset.le_max ((mem_invert (-a)).mpr (by rw [neg_neg]; exact Finset.mem_of_min ha))
    rw [hc] at hle
    exact WithBot.coe_le_coe.mp hle
  have h2 : a ≤ -c := by
    have hle := Finset.min_le ((mem_invert c).mp (Finset.mem_of_max hc))
    rw [ha] at hle
    exact WithTop.coe_le_coe.mp hle
  omega

/-- Mathlib's highest degree of the zero Laurent
polynomial over `ℤ` is `⊥`, and the lowest degree of `T (-1) + T 4` over `ℤ` is `-1` (support
`{-1, 4}`, minimum `-1`), a value other than the fallback `⊤`. The second conjunct needs the
definition: the largest exponent reads `4`, the minimum of the negated support reads `-4`.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem degree_zero_agreement : LaurentPolynomial.degree (0 : ℤ[T;T⁻¹]) = ⊥ ∧
    lowestDegree (T (-1) + T 4 : ℤ[T;T⁻¹]) = ((-1 : ℤ) : WithTop ℤ) := by
  refine ⟨degree_zero, ?_⟩
  rw [lowestDegree, support_T_add_T (by decide), Finset.min_insert, Finset.min_singleton,
    ← WithTop.coe_min]
  rfl

/-- Agreement: Mathlib's highest degree of `T (-2) + T 3` over `ℤ` is `3`.
This statement does not concern `lowestDegree`.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem degree_T_neg_two_add_T_three :
    LaurentPolynomial.degree (T (-2) + T 3 : ℤ[T;T⁻¹]) = ((3 : ℤ) : WithBot ℤ) := by
  rw [LaurentPolynomial.degree, support_T_add_T (by decide), Finset.max_insert,
    Finset.max_singleton, ← WithBot.coe_max]
  rfl

/-- Agreement: for every integer `n`, Mathlib's highest degree of `T n` over `ℤ` is `n`.
This statement does not mention `lowestDegree`.
Catalogue: qt-def-highest-and-lowest-degree-of-a-laurent-polynomial. -/
theorem degree_T_agreement (n : ℤ) : LaurentPolynomial.degree (T n : ℤ[T;T⁻¹]) = n :=
  degree_T n

end LaurentPolynomial.LowestDegreeSanity
