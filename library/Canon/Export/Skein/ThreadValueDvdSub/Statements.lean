/-
Coloured brackets at a root of unity depend on the colours only up to a polynomial.
-/
import Canon.Export.Skein.ColouredLink
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# Colours modulo the Chebyshev polynomial of degree `r - 1`

The statement that the Kauffman bracket of a coloured framed link of space at a `4 r`-th root of
unity sees each colour only modulo `S_(r-1)`.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

/-- **Colours modulo `S_(r-1)`.**  Let `r ≥ 1` and let `A` be a non-zero complex number with
`A ^ (4 r) = 1` and `A ^ 2 ≠ A ^ (-2)`.  If the colours `P c` and `P' c` of each component of a
framed link of space differ by a multiple of the Chebyshev polynomial `S_(r-1)` of the second
kind, then the two coloured links have the same Kauffman bracket at `A`, that is, they are the
same element of the skein module of space, which is the line through the empty link.

Catalogue: qt-thm-w-export-threadvalue-eq-of-dvd-sub -/
theorem threadValue_eq_of_dvd_sub {r : ℕ} (hr : 1 ≤ r) {A : ℂˣ} (hA : A ^ (4 * r) = 1)
    (hA2 : ((A ^ (2 : ℤ) : ℂˣ) : ℂ) ≠ ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) {n : ℕ}
    {L : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandParametrisation L b) {P P' : Fin n → ℂ[X]}
    (h : ∀ c, Chebyshev.S ℂ ((r : ℤ) - 1) ∣ P c - P' c) :
    colouredLink (Manifold.Orientation.euclidean 3) A P b =
      colouredLink (Manifold.Orientation.euclidean 3) A P' b :=
  sorry

end Export
