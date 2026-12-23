/-
The coefficients of the Alexander polynomial of an alternating link: proof.
-/
import Canon.Knot.CrowellMurasugi.Proofs.Basic

/-!
# The coefficients of the Alexander polynomial of an alternating link

The Alexander polynomial of a non-split alternating link has alternating coefficients.
-/

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial

namespace Knot

/-- **Alexander polynomials of alternating links have alternating coefficients.**

Route: Crowell's proof: the colouring matrix of an alternating diagram reduces to the Laplacian of
a digraph with edges of weights `1` and `-t` (`Knot.CrowellMurasugi.exists_det_cutMatrix`), whose
minor is the sum over the trees (`Knot.CrowellMurasugi.exists_coeff_det_cutMatrix`) by the
matrix-tree theorem of Bott and Mayberry (`OutTree.det_submatrix_laplacian`). No coefficient in
between vanishes, because two trees are joined by changing one edge at a time
(`OutTree.coeff_mul_coeff_succ_neg`). Departure: the Alexander polynomial is that of a Seifert
matrix instead of a minor of the Jacobian of Fox; the determinant of the colouring matrix is the
symmetrised Conway polynomial by their skein relation
(`Knot.CrowellMurasugi.exists_det_cutMatrix_eq_symmetrizedAlexander`), which is `det (V - t Vᵀ)` up
to a unit for every Seifert matrix `V` (`Knot.IsSeifertMatrix.mapDomain_seifertAlexander`). -/
theorem coeff_mul_coeff_succ_neg_of_isAlternating_proved {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (hn : 0 < n) (hs : ¬L.IsSplitLink)
    (hL : L.IsAlternating) :
    (∃ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V) ∧
      ∀ (r : ℕ) (V : Matrix (Fin r) (Fin r) ℤ), IsSeifertMatrix L V →
        V.seifertAlexander ≠ 0 ∧
          ∃ (m : ℤ) (d : ℕ), V.seifertAlexander.coeff m ≠ 0 ∧
            V.seifertAlexander.coeff (m + d) ≠ 0 ∧
            (∀ k : ℤ, k < m ∨ m + d < k → V.seifertAlexander.coeff k = 0) ∧
            ∀ i : ℕ, i < d →
              V.seifertAlexander.coeff (m + i) * V.seifertAlexander.coeff (m + i + 1) < 0 := by
  have hmat := exists_isSeifertMatrix_of_isAlternating hn hs hL
  obtain ⟨D, o, hD, ha⟩ := hL
  obtain ⟨-, -, hcoeff⟩ := two_mul_genus_add_card_circle_eq hn hs hD ha
  refine ⟨hmat, fun r V hV => ?_⟩
  obtain ⟨a, d, -, h1, h2, h3, h4⟩ := hcoeff r V hV
  exact ⟨fun h => h1 (by rw [h]; rfl), a, d, h1, h2, h3, h4⟩

end Knot
