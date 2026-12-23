/-
The correspondence of knots and quivers: statements.
-/
import Canon.Homfly.SymmetricColoured
import Canon.Knot.RationalLink
import Canon.KnotsQuivers.DonaldsonThomas
import Canon.KnotsQuivers.LMOV
import Canon.KnotsQuivers.Specialization
import Mathlib.Algebra.Order.Antidiag.Finsupp

/-!
# Knots and quivers: statements

* `KnotsQuivers.lmov_eq_motivicDT`: LMOV invariants of a knot as combinations of the
  Donaldson–Thomas invariants of a matching quiver.
* `KnotsQuivers.exists_quiver_rationalLink`: every rational link has a matching quiver.
-/

noncomputable section

namespace KnotsQuivers

open Homfly Homfly.AQField
open scoped Manifold

/-- Let the series of the unreduced coloured invariants of the knot `K` be the motivic series of
the symmetric quiver `C` at `x_i = a ^ (α i) q ^ (l i) x`. Then the motivic Donaldson–Thomas
invariants `q ^ |d| Ω_d` of the quiver and the LMOV functions `f` of `K` exist and are unique,
and for `r ≥ 1` the function `(q⁻¹ - q) f r` is `∑_{|d| = r} a ^ (α · d) q ^ (l · d) Ω_d(q)`: it
is a Laurent polynomial, and the negative `N_{r,i,j}` of the LMOV invariant of `f r` is the integer
`∑_{|d| = r, α · d = i} Ω_{d, j - l · d}`, with `Ω_{d,j}` the coefficient of `q ^ j` in `Ω_d`.

Catalogue: qt-thm-w-lmov-invariants-of-a-knot-are-dt-invariants-of-a
Convention: as `motivicSeries C` at `x` is `∑ (-q) ^ (d·C·d) x^d / (q²;q²)_d` at `q x`, the text's `Ω_d` are `q ^ (-|d|)` times those of `IsMotivicDT`; its `f_r` are `q⁻¹ - q` times those of `IsLMOVFamily`, whose expansion has denominator `q - q⁻¹`, so its `N` are the negatives of those of `IsLMOVInvariants`.
First proved or stated (we believe): Kucharski, Reineke, Stošić, Sułkowski (2017), BPS states, knots and quivers; and Knots-quivers correspondence. -/
theorem lmov_eq_motivicDT {m : ℕ} (C : Matrix (Fin m) (Fin m) ℕ) (hC : C.IsSymm)
    (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) (P : ℕ → AQField)
    (hP : IsSymmetricColouredHomfly K P) (α l : Fin m → ℤ)
    (h : specializedSeries (C.map Nat.cast)
        (fun i => ((a ^ α i * q ^ l i : AQFieldˣ) : AQField)) = PowerSeries.mk P) :
    (∃! Ω : (Fin m →₀ ℕ) → LaurentPolynomial ℤ,
      IsMotivicDT (C.map Nat.cast : Matrix (Fin m) (Fin m) ℤ)
        (fun d => LaurentPolynomial.T (d.degree : ℤ) * Ω d)) ∧
      (∃! f, IsLMOVFamily (PowerSeries.mk P) f) ∧
      ∀ (Ω : (Fin m →₀ ℕ) → LaurentPolynomial ℤ) (f : ℕ → AQField),
        IsMotivicDT (C.map Nat.cast : Matrix (Fin m) (Fin m) ℤ)
          (fun d => LaurentPolynomial.T (d.degree : ℤ) * Ω d) →
        IsLMOVFamily (PowerSeries.mk P) f → ∀ r : ℕ, 1 ≤ r →
          (((q : AQField)⁻¹ - q) * f r = ∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag r,
            ((a ^ (∑ i, α i * d i) * q ^ (∑ i, l i * d i) : AQFieldˣ) : AQField) *
              LaurentPolynomial.eval₂ (Int.castRingHom AQField) q (Ω d)) ∧
          (∃ N, IsLMOVInvariants (f r) (-N)) ∧
          ∀ N, IsLMOVInvariants (f r) (-N) → ∀ i j : ℤ,
            N (i, j) = ((∑ d ∈ (Finset.univ : Finset (Fin m)).finsuppAntidiag r with
              ∑ k, α k * d k = i, (Ω d).coeff (j - ∑ k, l k * d k) : ℤ) : ℚ) := sorry

/-- For every oriented rational link `L` there are framings `f` of its components, a symmetric
quiver `C`, signs `σ` and integers `α`, `l` such that the series of the reduced invariants
coloured by `S^r` in the framing `f`, `P_r ∏_j ((-1) ^ r a ^ r q ^ (r (r - 1))) ^ (f j)`, is the
motivic series of `C` at `y_i = (-1) ^ (σ i) a ^ (α i) q ^ (l i) x`; such invariants exist.

Catalogue: qt-thm-w-knotsquivers-correspondence-for-rational-links-s
First proved or stated (we believe): Stošić, Wedrich (2017), Rational links and DT invariants of quivers. -/
theorem exists_quiver_rationalLink {c : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) c)
    (hL : Knot.IsRationalLink L) :
    (∃ P, IsReducedSymmetricColouredHomfly L P) ∧
      ∀ P, IsReducedSymmetricColouredHomfly L P →
        ∃ (f : Fin c → ℤ) (m : ℕ) (C : Matrix (Fin m) (Fin m) ℕ) (σ : Fin m → Fin 2)
          (α l : Fin m → ℤ), C.IsSymm ∧
          specializedSeries (C.map Nat.cast)
              (fun i => (((-1) ^ (σ i : ℕ) * a ^ α i * q ^ l i : AQFieldˣ) : AQField)) =
            PowerSeries.mk fun r => P r * ∏ j,
              ((((-1) ^ r * a ^ r * q ^ (r * (r - 1)) : AQFieldˣ) ^ f j : AQFieldˣ) : AQField) :=
  sorry

end KnotsQuivers
