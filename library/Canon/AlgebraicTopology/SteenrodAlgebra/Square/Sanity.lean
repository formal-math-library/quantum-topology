import Canon.AlgebraicTopology.SteenrodAlgebra.Square
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open CategoryTheory Simplicial AlgebraicTopology SteenrodAlgebra

namespace SteenrodAlgebra.SquareSanity

/-- `Sq^{(1,2)} = Sq¹Sq² = Sq³` (Adem relation; `Sq²Sq¹` is not `Sq³`).
Catalogue: ht-not-multi-index-notation-sq-i-for-monomials-in-the-steenrod-alge. -/
theorem sqMonomial_one_two : sqMonomial [1, 2] = power 2 3 := by
  have h0 : RingQuot.mkAlgHom (ZMod 2) (AdemRel 2) (FreeAlgebra.ι (ZMod 2) (.power 0)) = 1 := by
    rw [RingQuot.mkAlgHom_rel (ZMod 2) AdemRel.power_zero, map_one]
  simp only [sqMonomial, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, power]
  rw [← map_mul, RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.adem_two 1 2 rfl one_pos (by norm_num))]
  simp [h0]

/-- `Sq^{IJ} = Sq^I Sq^J`: the monomial of a concatenation is the product, in order.
Catalogue: ht-not-multi-index-notation-sq-i-for-monomials-in-the-steenrod-alge. -/
theorem sqMonomial_append (I J : List ℕ) : sqMonomial (I ++ J) = sqMonomial I * sqMonomial J := by
  simp [sqMonomial, List.prod_append]

/-- At `p = 2` the monomial `β⁰P^{i₁}β⁰P^{i₂} ⋯` is `Sq^I`.
Catalogue: ht-not-multi-index-notation-sq-i-for-monomials-in-the-steenrod-alge. -/
theorem powerMonomial_two (I : List ℕ) :
    powerMonomial 2 (I.map fun i => (false, i)) = sqMonomial I := by
  simp [powerMonomial, sqMonomial, Function.comp_def]

/-- The entry `(true, 0)` is the monomial `βP⁰ = β`.
Catalogue: ht-not-multi-index-notation-sq-i-for-monomials-in-the-steenrod-alge. -/
theorem powerMonomial_bockstein (p : ℕ) [Fact p.Prime] :
    powerMonomial p [(true, 0)] = bockstein p := by
  have h0 : power p 0 = 1 := by
    rw [power, RingQuot.mkAlgHom_rel (ZMod p) AdemRel.power_zero, map_one]
  simp [powerMonomial, h0]

/-- At `p = 2`, the entry `(true, 2)` is `βSq² = Sq¹Sq² = Sq³`: `β` precedes `P` in each entry.
Catalogue: ht-not-multi-index-notation-sq-i-for-monomials-in-the-steenrod-alge. -/
theorem powerMonomial_two_bockstein : powerMonomial 2 [(true, 2)] = power 2 3 := by
  have hβ : bockstein 2 = power 2 1 := by
    rw [bockstein, power, RingQuot.mkAlgHom_rel (ZMod 2) (AdemRel.bockstein_two rfl)]
  rw [← sqMonomial_one_two]
  simp [powerMonomial, sqMonomial, hβ]

/-- `Sq^{2ᵏ}` alone is admissible.
Catalogue: ht-def-admissible-monomial. -/
theorem isAdmissible_two_pow (k : ℕ) : IsAdmissible [2 ^ k] :=
  List.IsChain.singleton _

/-- `Sq⁴Sq²Sq¹` and `Sq²Sq¹` are admissible (the bound `iⱼ ≥ 2iⱼ₊₁` is attained).
Catalogue: ht-def-admissible-monomial. -/
theorem isAdmissible_four_two_one : IsAdmissible [4, 2, 1] ∧ IsAdmissible [2, 1] := by
  unfold IsAdmissible; decide

/-- `Sq¹Sq¹` and `Sq¹Sq²` are not admissible (Adem relations apply).
Catalogue: ht-def-admissible-monomial. -/
theorem not_isAdmissible_one_one : ¬ IsAdmissible [1, 1] ∧ ¬ IsAdmissible [1, 2] := by
  unfold IsAdmissible; decide

/-- At `p = 3`, `P⁴βP¹` is admissible and `P³βP¹` is not (`3 < ε₂ + 3·1`).
Catalogue: ht-def-admissible-monomial. -/
theorem isOddAdmissible_three :
    IsOddAdmissible 3 [(false, 4), (true, 1)] ∧ ¬ IsOddAdmissible 3 [(false, 3), (true, 1)] := by
  unfold IsOddAdmissible; decide

/-- `e(2, 1) = 1`, `e(4, 2, 1) = 1`, `e(∅) = 0`.
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem excess_values : excess [2, 1] = 1 ∧ excess [4, 2, 1] = 1 ∧ excess [] = 0 := by
  norm_num [excess]

/-- `e(I) = 2i₁ - |I|`, `|I| = i₁ + ⋯ + iₖ` the degree of `Sq^I`.
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem excess_cons (i : ℕ) (I : List ℕ) :
    excess (i :: I) = 2 * (i : ℤ) - ((i :: I).sum : ℕ) := by
  induction I generalizing i with
  | nil => simp only [excess, List.sum_cons, List.sum_nil]; push_cast; ring
  | cons b l ih => simp only [excess, ih, List.sum_cons]; push_cast; ring

/-- An admissible sequence has excess `≥ 0`.
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem excess_nonneg (I : List ℕ) (h : IsAdmissible I) : 0 ≤ excess I := by
  induction I with
  | nil => exact le_refl _
  | cons a l ih =>
    cases l with
    | nil => simp [excess]
    | cons b l =>
      rw [IsAdmissible, List.isChain_cons_cons] at h
      have := ih h.2
      simp only [excess]
      omega

/-- At `p = 3`, `e(P⁴βP¹) = (8 - 6 - 1) + 2 = 3` (the naive `Σ (iⱼ - p iⱼ₊₁ - εⱼ₊₁)` is `1`), and
`e(βP¹) = 2` (the leading `β` does not count).
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem oddExcess_values :
    oddExcess 3 [(false, 4), (true, 1)] = 3 ∧ oddExcess 3 [(true, 1)] = 2 := by
  norm_num [oddExcess]

/-- For odd `p` the excess of `β^ε₁ P^i₁ β^ε₂ P^i₂ ⋯` is `2i₁` less the degree of
`β^ε₂ P^i₂ β^ε₃ P^i₃ ⋯`. On a class of degree `n` a monomial of excess `n` thus begins with a `p`-th
power `P^i₁`, whatever `ε₁` is.
Catalogue: ht-def-excess-of-an-admissible-monomial. -/
theorem oddExcess_cons (p : ℕ) (e : Bool × ℕ) (I : List (Bool × ℕ)) :
    oddExcess p (e :: I) =
      2 * (e.2 : ℤ) - (I.map fun b => (b.1.toNat : ℤ) + 2 * (p - 1) * b.2).sum := by
  induction I generalizing e with
  | nil => simp [oddExcess]
  | cons b l ih => simp only [oddExcess, ih, List.map_cons, List.sum_cons]; ring

universe u

/-- The transport of a singular cochain along the degree equality `rfl : p = p` is the identity.
Catalogue: ht-con-steenrod-squares. -/
@[simp]
theorem singularCochainCast_rfl {X : TopCat.{u}} {M : Type u} {p : ℕ}
    (c : (TopCat.toSSet.obj X) _⦋p⦌ → M) : singularCochainCast rfl c = c := rfl

/-- Along any degree equality `h : p = q`, the transported cochain takes at a `q`-simplex `σ` the
value of `c` at `σ` read back as a `p`-simplex: the transport changes no values.
Catalogue: ht-con-steenrod-squares. -/
theorem singularCochainCast_apply {X : TopCat.{u}} {M : Type u} {p q : ℕ} (h : p = q)
    (c : (TopCat.toSSet.obj X) _⦋p⦌ → M) (σ : (TopCat.toSSet.obj X) _⦋q⦌) :
    singularCochainCast h c σ = c (h.symm ▸ σ) := by
  subst h
  rfl

end SteenrodAlgebra.SquareSanity
