import Canon.Knot.Determinant.Statements
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.LinkPoly.JonesAlexanderNegOne
import Canon.Lemmas.LinkPoly.JonesLink
import Canon.Lemmas.LinkPoly.JonesNegOne

/-!
# The Jones polynomial at `t = -1` and the determinant: proof
-/

open scoped Manifold LaurentPolynomial

namespace LinkPoly

/-- The absolute value of the Jones polynomial of a link at `t = -1` is the determinant of the
link, which is also the absolute value of its Alexander polynomial at `t = -1`.

Route: both sides are read off a
closed braid.  By Alexander's theorem the link is isotopic to the image of the closed braid `L₀`
of a non-empty word `w`, whose closure diagram is a diagram of the same link as `(P, o)`
(`Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram`).  At a square root of `-1` the skein
relation of the Jones polynomial is Conway's, so on the closure diagram the absolute value of the
Jones polynomial is that of the Alexander determinant of the Burau matrix of the braid at `t = -1`
(`LinkPoly.norm_jonesAt_closureDiagram_of_sq_eq_neg_one`, `LinkPoly.jonesAt_eq_of_isDiagramOf`),
and the Alexander polynomial in Conway's normalisation at one square root of `-1` is the Jones
polynomial at the other, its complex conjugate
(`LinkPoly.norm_eval₂_symmetrizedAlexander_eq_norm_eval₂_jones`).  The closed braid has a Seifert
matrix (`Braid.IsClosedBraid.exists_isSeifertMatrix_of_word`), which gives the existence of a
determinant.  A Seifert matrix `A` of any link of `ℝ³` whose image is isotopic to the given link
is a Seifert matrix of `L₀`, since isotopies of the sphere come from isotopies of `ℝ³`
(`Knot.Link.isotopic_toSphere_iff`) and carry Seifert surfaces along
(`Knot.exists_seifertSurface_of_isotopic`), and then `|det (A + Aᵀ)|` is the absolute value of the
same Alexander determinant (`Braid.IsClosedBraidFrom.natAbs_det_add_transpose_eq_natAbs_alex`).
Departure: the determinant is not compared with the Alexander polynomial through the formula
`det (t^(1/2) A - t^(-1/2) Aᵀ)` for links; both `|det (A + Aᵀ)|` and the Alexander determinant of
the braid are shown to be the order of the abelianised group of the double covering of the
complement, filled along the squares of the meridians (the Alexander module of the Seifert
surface modulo `T + 1` on one side, the colouring group of the braid on the other), the value
zero corresponding to an infinite group. -/
theorem norm_eval_jones_neg_one_eq_determinant_proved {n : ℕ} (hn : 0 < n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K)
    (x : ℂˣ) (hx : (x : ℂ) ^ 2 = -1) :
    (∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ),
        K.IsotopicB L.toSphere ∧ Knot.IsDeterminant L d) ∧
      ∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (d : ℕ),
        K.IsotopicB L.toSphere → Knot.IsDeterminant L d →
        ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)‖ = d ∧
          ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (symmetrizedAlexander P o)‖ = d := by
  obtain ⟨N, w, L₀, hw, ⟨f, hf⟩, hK, hPL, hQ⟩ :=
    Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram (by omega) hP
  have hV : ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x (jones P o)‖ =
      ((Burau.alex (-1 : ℤˣ) 1
        (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w))).natAbs : ℝ) := by
    rw [eval₂_jones, jonesAt_eq_of_isDiagramOf x hPL hQ,
      norm_jonesAt_closureDiagram_of_sq_eq_neg_one w x hx]
  obtain ⟨n, rfl⟩ : ∃ n', n = n'.succ := ⟨n - 1, by omega⟩
  have hΔ := norm_eval₂_symmetrizedAlexander_eq_norm_eval₂_jones x hx hP
  refine ⟨?_, fun L d hKL hd => ?_⟩
  · -- a determinant of the closed braid
    obtain ⟨r, A, hA⟩ := Braid.IsClosedBraid.exists_isSeifertMatrix_of_word N.succ_pos ⟨f, hf⟩
    exact ⟨L₀, _, hK, r, A, hA, rfl⟩
  · -- every Seifert matrix of the link is a Seifert matrix of the closed braid
    obtain ⟨r, A, ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩, rfl⟩ := hd
    have hiso : L.IsotopicB L₀ := Knot.Link.isotopic_toSphere_iff.1 (hKL.symm.trans hK)
    have hA₀ : Knot.IsSeifertMatrix L₀ A :=
      Knot.exists_seifertSurface_of_isotopic hiso hF hint hedge hν h1 ho hon
    have key := hf.natAbs_det_add_transpose_eq_natAbs_alex hw hA₀
    have hd : (Knot.IsDeterminant.seifertMatrixDeterminant A : ℝ) =
        ((Burau.alex (-1 : ℤˣ) 1
          (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w))).natAbs : ℝ) := by
      rw [← key]
      rfl
    exact ⟨by rw [hV, hd], by rw [hΔ, hV, hd]⟩

end LinkPoly
