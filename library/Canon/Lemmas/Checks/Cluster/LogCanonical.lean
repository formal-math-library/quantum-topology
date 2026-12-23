/-
Log-canonical families: the coefficients are skew-symmetric by themselves.
-/
import Canon.Cluster.LogCanonical

/-!
# Log-canonical functions and their coefficient matrix

Gekhtman, Shapiro and Vainshtein call functions `g_i` log-canonical for a Poisson bracket when
`{g_i, g_j} = p_ij g_i g_j` with constants `p_ij`, and remark that the matrix of the `p_ij` is then
skew-symmetric.  The library asks for this skew symmetry.  For nonzero elements of a domain over a
field the two conditions are the same.

## Main results

* `isLogCanonicalWith_iff`: a matrix of constants is the coefficient matrix as soon as the brackets
  are these multiples of the products.
* `isLogCanonical_iff`: the condition of the source, one pair at a time.
-/

namespace Checks.LogCanonical

open PoissonAlgebra

variable {k A ι : Type*} [Field k] [CommRing A] [IsDomain A] [Algebra k A]

/-- A matrix of constants with `{x i, x j} = Ω i j x i x j` is skew-symmetric when the members of
the family are not zero, so it is the coefficient matrix of the bracket. -/
theorem isLogCanonicalWith_iff (P : PoissonAlgebra k A) {x : ι → A} (hx : ∀ i, x i ≠ 0)
    (Ω : Matrix ι ι k) :
    P.IsLogCanonicalWith x Ω ↔ ∀ i j, P.bracket (x i) (x j) = Ω i j • (x i * x j) := by
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  ext i j
  have hs : P.bracket (x i) (x j) + P.bracket (x j) (x i) = 0 := by
    have := P.bracket_self (x i + x j)
    simpa [P.bracket_self] using this
  rw [h i j, h j i, mul_comm (x j) (x i), ← add_smul, Algebra.smul_def] at hs
  have h0 := (mul_eq_zero.1 hs).resolve_right (mul_ne_zero (hx i) (hx j))
  rw [map_eq_zero_iff _ (algebraMap k A).injective] at h0
  rw [Matrix.transpose_apply, Matrix.neg_apply]
  exact eq_neg_of_add_eq_zero_right h0

/-- **The condition of the source.**  Nonzero functions are log-canonical exactly when the bracket
of any two of them is a constant multiple of their product. -/
theorem isLogCanonical_iff (P : PoissonAlgebra k A) {x : ι → A} (hx : ∀ i, x i ≠ 0) :
    P.IsLogCanonical x ↔ ∀ i j, ∃ p : k, P.bracket (x i) (x j) = p • (x i * x j) := by
  refine ⟨fun ⟨Ω, h⟩ i j => ⟨Ω i j, h.2 i j⟩, fun h => ?_⟩
  choose p hp using h
  exact ⟨Matrix.of p, (isLogCanonicalWith_iff P hx _).2 hp⟩

end Checks.LogCanonical
