/-
Constants and derivations of a weighted algebra that generate the translations.
-/
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Basic

/-!
# Constants and derivations that generate the translations

In the theory of a weighted algebra the bracket with a constant of degree zero and weight minus one
is a multiple of the derivative in the first coordinate, and the commutator of the linear bracket
with a derivation `D` of degree minus one is `∑ D e_j ∂_j`.  Together they can generate all
translations.

## Main definitions

* `BVTheory.WeightedAlgebra.TranslationGhosts`: such constants and derivations.
-/

namespace BVTheory.WeightedAlgebra

variable {n : ℕ}

/-- Constants `g i` of degree zero and derivations `D i` of degree minus one with
`g i ∂₀ + ∑ j, D i (e j) ∂_j = ∂_i`. -/
structure TranslationGhosts (A : WeightedAlgebra (n + 1)) where
  /-- The coordinates of the constants. -/
  ghost : Fin (n + 1) → Fin A.size → ℝ
  /-- The coefficient `der i b a` of `a` in the derivation `i` of `b`. -/
  der : Fin (n + 1) → Fin A.size → Fin A.size → ℝ
  degree_ghost : ∀ i a, ghost i a ≠ 0 → A.degree a = 0
  weight_ghost : ∀ i a, ghost i a ≠ 0 → A.weight a = -1
  degree_der : ∀ i b a, der i b a ≠ 0 → A.degree a + 1 = A.degree b
  weight_der : ∀ i b a, der i b a ≠ 0 → A.weight a = A.weight b
  der_mul : ∀ i b c a, ∑ e, A.mul b c e * der i e a =
    ∑ e, der i b e * A.mul e c a + A.parity b * ∑ e, der i c e * A.mul b e a
  der_ghost : ∀ i j a, ∑ b, ghost i b * der j b a = 0
  der_der : ∀ i j b a, ∑ e, der i b e * der j e a + ∑ e, der j b e * der i e a = 0
  ghost_add_der : ∀ i j a, (if j = 0 then ghost i a else 0) + ∑ b, A.gen j b * der i b a =
    if i = j then A.one a else 0

end BVTheory.WeightedAlgebra
