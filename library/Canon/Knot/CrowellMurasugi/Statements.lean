/-
Genus, Alexander polynomial and fibredness of alternating links: statements.
-/
import Canon.Algebra.LaurentBreadth
import Canon.Diagram.Circle
import Canon.Diagram.Reduced
import Canon.Diagram.SeifertResolution
import Canon.Knot.Alternating
import Canon.Knot.FibredLink
import Canon.Knot.LinkGenus
import Canon.Knot.SeifertAlexander
import Canon.Knot.Sphere
import Canon.Knot.SplitLink

/-!
# The theorems of Crowell and Murasugi on alternating links

For a non-split alternating link, Seifert's algorithm applied to a reduced alternating diagram
gives a surface of least genus, the Alexander polynomial has alternating coefficients and a
breadth fixed by the genus, and the link is fibred exactly when this polynomial is monic.

Links lie in `ℝ³`, the 3-sphere minus a point; fibredness is that of the image in the 3-sphere.
-/

open scoped Manifold LaurentPolynomial

namespace Knot

/-- **Seifert's algorithm attains the genus.**  Let `L` be a non-split alternating link with
`n ≥ 1` components and `(D, o)` a reduced alternating diagram of `L`.  Then `D` is connected and,
with `c` the number of its crossings and `s` the number of its Seifert circles, so that Seifert's
algorithm yields a surface of genus `(c - s - n + 2) / 2`, the genus of `L` is that number:
`2 g(L) = c - s - n + 2`.

Catalogue: qt-thm-w-seifert-s-construction-attains-the-genus-of-an-a
First proved or stated (we believe): Murasugi (1958), On the genus of the alternating knot I, II; Crowell (1959), Genus of alternating link types. -/
theorem isConnected_and_two_mul_genus_eq_of_isAlternating {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L)
    (ha : D.IsAlternating) (hr : D.IsReduced) :
    D.IsConnected ∧
      2 * (L.genus : ℤ) =
        (D.numCrossings : ℤ) - Fintype.card (D.Circle (D.seifertResolution o)) - n + 2 :=
  sorry

/-- **The breadth of the Alexander polynomial detects the genus.**  A non-split alternating link
`L` with `n ≥ 1` components has a Seifert matrix, and for every Seifert matrix `V` of `L` the
polynomial `det (V - t Vᵀ)` is nonzero, of breadth `2 g(L) + n - 1`.

Catalogue: qt-thm-w-alexander-polynomial-breadth-detects-the-genus-o
First proved or stated (we believe): Murasugi (1958), On the genus of the alternating knot I, II; Crowell (1959), Genus of alternating link types. -/
theorem breadth_seifertAlexander_of_isAlternating {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) :
    (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
        V.seifertAlexander ≠ 0 ∧
          LaurentPolynomial.breadth V.seifertAlexander = ((2 * L.genus + n - 1 : ℕ) : WithBot ℕ) :=
  sorry

/-- **Alexander polynomials of alternating links have alternating coefficients.**  A non-split
alternating link `L` with `n ≥ 1` components has a Seifert matrix, and for every Seifert matrix
`V` of `L` the polynomial `det (V - t Vᵀ)` is nonzero and equals
`t ^ m (a₀ + a₁ t + ⋯ + a_d t ^ d)` with `a₀` and `a_d` nonzero and `aᵢ aᵢ₊₁ < 0` for every
`i < d`; in particular no coefficient between the extreme ones is zero.

Catalogue: qt-thm-w-crowellmurasugi-alexander-polynomials-of-non-spl
First proved or stated (we believe): Murasugi (1958), On the Alexander polynomial of the alternating knot; Crowell (1959), Genus of alternating link types. -/
theorem coeff_mul_coeff_succ_neg_of_isAlternating {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) :
    (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
        V.seifertAlexander ≠ 0 ∧
          ∃ (m : ℤ) (d : ℕ), V.seifertAlexander.coeff m ≠ 0 ∧
            V.seifertAlexander.coeff (m + d) ≠ 0 ∧
            (∀ k : ℤ, k < m ∨ m + d < k → V.seifertAlexander.coeff k = 0) ∧
            ∀ i : ℕ, i < d →
              V.seifertAlexander.coeff (m + i) * V.seifertAlexander.coeff (m + i + 1) < 0 :=
  sorry

/-- **Murasugi's criterion for fibredness.**  A non-split alternating link `L` with `n ≥ 1`
components has a Seifert matrix, and for every Seifert matrix `V` of `L` the link is fibred in the
3-sphere if and only if `det (V - t Vᵀ)` is nonzero with highest coefficient `1` or `-1`.

Catalogue: qt-thm-w-murasugi-s-fibredness-criterion-for-alternating
First proved or stated (we believe): Murasugi (1963), On a certain subgroup of the group of an alternating link [kernel free of finite rank]; Stallings (1962), On fibering certain 3-manifolds [fibration]; Rapaport (1960), On the commutator subgroup of a knot group [converse, for knots]. -/
theorem isFibred_iff_isMonic_seifertAlexander_of_isAlternating {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) :
    (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
        (L.toSphere.IsFibred ↔
          V.seifertAlexander ≠ 0 ∧ LaurentPolynomial.IsMonic V.seifertAlexander) :=
  sorry

end Knot
