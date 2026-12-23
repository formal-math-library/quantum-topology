/-
The reflection symmetry of colours at a root of unity.
-/
import Canon.Export.Skein.ColouredLink
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Reflection of colours

The statement that, at a primitive root of unity of order `2 (2 M + 1)`, the colours `j` and
`2 M - 1 - j` of a component of a framed link of space give the same Kauffman bracket.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace Export

/-- **Colour reflection.**  Let `M ≥ 1` and let the complex number `A` be a primitive root of
unity of order `2 (2 M + 1)`.  Colour the components of a framed link of space by complex
polynomials.  Changing the colour of the component `i` from `S_j` to `S_(2 M - 1 - j)`, for an
integer `j` and with the other colours fixed, does not change the Kauffman bracket at `A`, that
is, the element of the skein module of space.  Here `S_(-1) = 0`, `S_0 = 1`, `S_1 = x` and
`S_(k+1) = x S_k - S_(k-1)` for all integers.

Catalogue: qt-thm-w-export-threadvalue-colour-reflect
Convention: the condition tying `A` to `M` is `M ≥ 1` and `A` a primitive root of unity of order `2(2M+1)`, without which the equality is false. -/
theorem threadValue_colour_reflect {M : ℕ} (hM : 1 ≤ M) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1))) {n : ℕ}
    {L : Skein.FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hb : IsBandParametrisation L b)
    (P : Fin n → ℂ[X]) (i : Fin n) (j : ℤ) :
    colouredLink (Manifold.Orientation.euclidean 3) A
        (Function.update P i (Chebyshev.S ℂ (2 * (M : ℤ) - 1 - j))) b =
      colouredLink (Manifold.Orientation.euclidean 3) A
        (Function.update P i (Chebyshev.S ℂ j)) b :=
  sorry

end Export
