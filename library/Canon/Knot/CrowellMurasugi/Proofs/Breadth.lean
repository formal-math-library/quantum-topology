/-
The breadth of the Alexander polynomial of an alternating link: proof.
-/
import Canon.Knot.CrowellMurasugi.Proofs.Basic

/-!
# The breadth of the Alexander polynomial of an alternating link

The breadth of the Alexander polynomial of a non-split alternating link detects its genus.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial

namespace Knot

/-- **The breadth of the Alexander polynomial detects the genus.**

Route: for an alternating diagram Crowell's tree sum gives the breadth `c - s + 1`, for every
Seifert matrix at once (`Knot.CrowellMurasugi.exists_coeff_seifertAlexander`), so that the
independence of the polynomial from the matrix is not needed.  This number is `2 g(L) + n - 1`:
Seifert's algorithm (`Knot.exists_isOrientedSurface_seifertCircles`) bounds the genus from above,
and the bound of the breadth by the size of a Seifert matrix, the source's first proposition
(`Knot.CrowellMurasugi.coeff_seifertAlexander_eq_zero`), from below.  Departure: in place of the
tree sum the source shows that the Seifert matrix of that surface is invertible; its proposition on
invertible matrices, its lemma on definite checkerboard surfaces and its lemma on Murasugi sums are
not used. -/
theorem breadth_seifertAlexander_of_isAlternating_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) :
    (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
        V.seifertAlexander ≠ 0 ∧
          LaurentPolynomial.breadth V.seifertAlexander =
            ((2 * L.genus + n - 1 : ℕ) : WithBot ℕ) := by
  have hmat := exists_isSeifertMatrix_of_isAlternating hn hs hL
  obtain ⟨D, o, hD, ha⟩ := hL
  obtain ⟨-, hg, hcoeff⟩ := two_mul_genus_add_card_circle_eq hn hs hD ha
  refine ⟨hmat, fun r V hV => ?_⟩
  obtain ⟨a, d, hd, h1, h2, h3, -⟩ := hcoeff r V hV
  refine ⟨fun h => h1 (by rw [h]; rfl), ?_⟩
  rw [breadth_eq_of_forall_coeff_eq_zero h1 h2 h3]
  congr 1
  omega

end Knot
