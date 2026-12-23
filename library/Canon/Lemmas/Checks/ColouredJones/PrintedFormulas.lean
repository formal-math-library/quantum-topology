import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.MurakamiPolynomial
import Canon.Lemmas.ColoredJones.OfLink

/-!
# The coloured Jones polynomials and the formulas printed in the sources

Garoufalidis and Lê say of the operators by which they define the coloured Jones function that they
are the braiding operators of the simple modules of quantum `sl₂`, by the formula of the R-matrix.
Murakami defines the coloured Jones polynomial of a link by an explicit R-matrix with Turaev's
trace.  This file states both facts for the library's definitions.

* `braidMatrix_generator_eq_sum`: the operator of the generator on two strands is the R-matrix
  `∑ (-1)ᵏ v^(-k(k-1)/2) (v - v⁻¹)ᵏ [k]! F^(k) ⊗ E^(k)` after the exchange of the two factors and
  the power of `v` that belongs to the product of their weights.
* `coloredJonesPolynomial_eq_eval₂_ofLink`: the polynomial that the R-matrix and the trace of
  Murakami give for a braid word is the library's polynomial of every link that the word presents.
-/

open ColoredJones LaurentPolynomial QuantumGroup
open scoped Manifold

namespace Checks.ColouredJones

/-- **The operator of the generator is the braiding given by the R-matrix.**  On the simple module
of quantum `sl₂` with the basis `e₀, …, e_n` let `F^(k)` and `E^(k)` be the divided powers
`Fᵏ / [k]!` and `Eᵏ / [k]!`.  The operator of the generator on two strands sends `e_a ⊗ e_b` to the
image of `e_b ⊗ e_a` under `∑ (-1)ᵏ v^(-k(k-1)/2) (v - v⁻¹)ᵏ [k]! F^(k) ⊗ E^(k)`, times the power
`v^(-(n - 2 a)(n - 2 b)/2)` for the weights `n - 2 a` and `n - 2 b` of the two factors. -/
theorem braidMatrix_generator_eq_sum (n : ℕ) (a b c d : Fin (n + 1)) :
    braidMatrix (n + 1) 2 [(0, true)] ![c, d] ![a, b] =
      (∑ k ∈ Finset.range (n + 1),
        (-1) ^ k * T (-((k : ℤ) * ((k : ℤ) - 1))) * (T 2 - T (-2)) ^ k * qFactorial v k *
          (Sl2Weyl.FDiv v n k c b * Sl2Weyl.EDiv v n k d a)) *
        T (-(((n : ℤ) - 2 * ((a : ℕ) : ℤ)) * ((n : ℤ) - 2 * ((b : ℕ) : ℤ)))) := by
  have h : braidMatrix (n + 1) 2 [(0, true)] ![c, d] ![a, b] = rPlus (n + 1) (c, d) (a, b) := by
    simp [braidMatrix, YangBaxter.wordMatrix, YangBaxter.letterMatrix]
  have hT : (T (-(n : ℤ) ^ 2) : LaurentPolynomial ℤ) * T (2 * ((n : ℤ) *
      (((a : ℕ) : ℤ) + ((b : ℕ) : ℤ)) - 2 * ((a : ℕ) : ℤ) * ((b : ℕ) : ℤ))) =
      T (-(((n : ℤ) - 2 * ((a : ℕ) : ℤ)) * ((n : ℤ) - 2 * ((b : ℕ) : ℤ)))) := by
    rw [← T_add]
    congr 1
    ring
  rw [h, rPlus_succ, Matrix.smul_apply, smul_eq_mul, Sl2RMatrix.braidingPair, Matrix.of_apply,
    Sl2RMatrix.cartanFun, val_v_zpow, ← hT]
  simp only [dcoeff_v, mul_comm (Sl2Weyl.EDiv v n _ _ _)]
  ring

/-- **The polynomial of a link by the R-matrix of Murakami.**  Let `w` be a braid word on `m`
strands that presents a link `L` of the 3-sphere, and `N ≥ 1`.  The element
`ColoredJones.coloredJonesPolynomial N m w` of `ℚ(r)`, which is Turaev's trace of the word for the
R-matrix of formula (2.2) and the diagonal matrix `μ`, with the factor `{1} / {N}` and with
`q = r⁴`, is the library's polynomial `ColoredJones.ofLink L N` with `r` in place of `T`. -/
theorem coloredJonesPolynomial_eq_eval₂_ofLink {k : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (k + 1)}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (k + 1)} {m : ℕ}
    {w : List (Fin (m - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB L) {N : ℕ} (hN : N ≠ 0) :
    coloredJonesPolynomial N m w =
      eval₂ (Int.castRingHom (RatFunc ℚ))
        (Units.mk0 RatFunc.X RatFunc.X_ne_zero : (RatFunc ℚ)ˣ) (ofLink L N) := by
  rw [coloredJonesPolynomial_eq_eval₂_normalized N m hN
      (Nat.one_le_iff_ne_zero.1 (one_le_of_isClosure h)),
    ofLink_eq_invert_normalized h hL, eval₂_invert]

end Checks.ColouredJones

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
