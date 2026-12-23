import Canon.Knot.Arf.Statements
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Khovanov.JonesStateSum
import Canon.Lemmas.Knot.JonesSeifertMatrix
import Canon.Lemmas.LinkPoly.JonesFourthRootLink
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.QuadraticForm.ArfSignedCount
import Canon.Lemmas.QuadraticForm.SignedCountDeterminant
import Canon.Knot.SeifertMatrix

/-!
# The Jones polynomial at `t = i` and the Arf invariant: proof
-/

open scoped Manifold

namespace LinkPoly

open Diagram

/-- The value at `t = i` of the Jones polynomial of a link with `n ≥ 1` components is
`(-√2) ^ (n - 1) (-1) ^ e` when the element `e` of `ZMod 2` is an Arf invariant of the link, and
`0` when the link has no Arf invariant in `ZMod 2`.

Route: the source states the formula as a remark and attributes it to H. Murakami, with no proof.
Here both cases are read off one identity for every Seifert matrix `S` with `r` rows of a link of
`ℝ³` with the diagram `(P, o)`: `V (√2) ^ r = (-1) ^ (n - 1) G`, where `V` is the value of the
Jones polynomial and `G` is the number of zeros minus the number of ones of the quadratic form of
`S` modulo `2` (`Knot.IsSeifertMatrix.jonesAt_mul_eq_signedCount`).  Murakami compares the skein
relation of the polynomial with a recursion of the Arf invariant; here they are
`LinkPoly.jonesAt_add_jonesAt_of_isSkeinTriple` and, for the signed counts `G`,
`QuadraticForm.signedCount_toQuadraticForm'_reindex_bordered_add`.  As a departure, the recursion
goes only down to knots, which have the identity by their values at `t = -1`
(`Knot.IsSeifertMatrix.jonesAt_mul_eq_signedCount_of_knot`).  The Arf invariant of the
form is the class of the sign of `G` (`QuadraticForm.majority_eq_signClass`).  If it is an
element `e` of `ZMod 2`, then `V` is a real number of the sign `(-1) ^ (n - 1) (-1) ^ e`, it is
not zero, and its square is `2 ^ (n - 1)` (`LinkPoly.normSq_jonesAt_exp_quarter_eq_zero_or`); the
link `L` whose matrix is used has the diagram `(P, o)`, because isotopies of the sphere come from
isotopies of `ℝ³` (`Knot.Link.isotopic_toSphere_iff`).  If no link of `ℝ³` representing the
given link has an Arf invariant in `ZMod 2`, the link is isotopic to the image of a closed braid
with the same diagram (`Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram`), the closed
braid has a Seifert matrix (`Braid.IsClosedBraid.exists_isSeifertMatrix_of_word`), the Arf
invariant of its form is `⊤`, so `G = 0` and `V = 0`. -/
theorem eval_jones_I_proved {n : ℕ} (hn : 1 ≤ n)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (P : Diagram.PD) (o : P.Orientation) (hP : P.IsDiagramOfSphere o K) :
    (∀ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e : ZMod 2),
        K.IsotopicB L.toSphere → Knot.IsArfInvariant L e →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
          (jones P o) = (-(Real.sqrt 2 : ℂ)) ^ (n - 1) * (-1) ^ e.val) ∧
      ((¬ ∃ (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (e : ZMod 2),
          K.IsotopicB L.toSphere ∧ Knot.IsArfInvariant L e) →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ)
          (Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _))
          (jones P o) = 0) := by
  set x : ℂˣ :=
    Units.mk0 (Complex.exp (Real.pi * Complex.I / 4)) (Complex.exp_ne_zero _) with hxdef
  have hx : (x : ℂ) = Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) := by
    rw [hxdef, Units.val_mk0]
    congr 1
    push_cast
    ring
  rw [eval₂_jones]
  refine ⟨fun L e hKL ⟨r, S, hS, hArf⟩ => ?_, fun hno => ?_⟩
  · -- the diagram is a diagram of `L`
    obtain ⟨L₁, hKL₁, hPL₁⟩ := hP
    have hPL : P.IsDiagramOf o L :=
      hPL₁.of_isotopic (Knot.Link.isotopic_toSphere_iff.1 (hKL₁.symm.trans hKL))
    exact Complex.eq_neg_sqrt_two_pow_mul_of_mul_eq (hS.jonesAt_mul_eq_signedCount hn hPL x hx)
      ((normSq_jonesAt_exp_quarter_eq_zero_or hn hPL x hx).imp_left Complex.normSq_eq_zero.1)
      (QuadraticForm.signedCount_mul_pos_of_arfInvariant_eq _ e hArf)
  · -- a Seifert matrix of a closed braid of the link; its form is not proper
    obtain ⟨N, w, L₀, -, hbr, hK, hPL, -⟩ :=
      Knot.Link.exists_isClosedBraid_isDiagramOf_closureDiagram (by omega) hP
    obtain ⟨r, A, hA⟩ := Braid.IsClosedBraid.exists_isSeifertMatrix_of_word N.succ_pos hbr
    have htop : Knot.IsArfInvariant.seifertMatrixArf A = ⊤ := by
      by_contra hne
      obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.1 hne
      exact hno ⟨L₀, e, hK, r, A, hA, he.symm⟩
    have hG := QuadraticForm.signedCount_eq_zero_of_arfInvariant_eq_top _ htop
    have hM := hA.jonesAt_mul_eq_signedCount hn hPL x hx
    rw [hG, Int.cast_zero, mul_zero] at hM
    have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ^ r ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne')
    exact (mul_eq_zero.1 hM).resolve_right h0

end LinkPoly
