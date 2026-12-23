/-
The Århus integral of a rational homology sphere computed with a rational associator.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.ClosedInput
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.TwistedCircleValue
import Canon.Lemmas.Manifold.Orientation.HomeomorphInterior

/-!
# The Århus integral with a rational associator

The Kontsevich integral of a link can be computed over the rational numbers, from a diagram with
brackets and a group-like associator `Φ`.  The surgery formula then has a rational series as its
value.  This series does not depend on `Φ`, on the link or on its diagram: it is the Århus integral
of the surgered manifold, which is defined by the Kontsevich integral over the complex numbers.

## Main results

* `Aarhus.exists_isSurgeryValue`: every regular framed link has a diagram on which the formula for
  `Φ` has a value.
* `Aarhus.isValue_iff_of_isSurgeryValue`: **every such value is the Århus integral.**
-/

open FiniteTypeFoundations Jacobi StrandChord
open Kontsevich (ParenthesizedDiagram)
open scoped Manifold

noncomputable section

namespace Aarhus

variable {Φ : CompletedChordAlgebra ℚ (Fin 3)} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}

/-- Every framed link with invertible linking matrix has a diagram with brackets on which the
surgery formula for the associator `Φ` has a value. -/
theorem exists_isSurgeryValue (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    (hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0) :
    ∃ (P : ParenthesizedDiagram m) (D : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin m))
      (z : JacobiSeries ℚ (ArcIndex 0 0)), P.Presents L ∧ D.levels = P.slices ∧ D.top = 1 ∧
        (∀ i, D.walk (Sum.inr i) = P.walk i) ∧
        IsSurgeryValue Φ D (L.toSphere.toLink.linkingMatrix L.framing) z := by
  obtain ⟨S, F, Lk, c⟩ := RelativeKirby.exists_isCentred L
  obtain ⟨T, hT, hTL⟩ := TangleB.exists_isMorse_closesTo L.toLink
  obtain ⟨B, D, y, -, hD, ht, hb, hz, -⟩ := exists_isSurgeryValue_of_isCentred hΦ hG c hdet hT hTL
  have hLk := c.isCircleLinkingMatrix
  obtain ⟨P, hl, hw, hf, T', L', hP, hL', hiso⟩ :=
    QTangleDecomposition.exists_parenthesizedDiagram_presents hD ht hb hLk
  have hmat : L.toSphere.toLink.linkingMatrix L.framing = Lk := by
    rw [← hLk.linkingMatrix_eq,
      show circleFramedLink3 S Lk = ⟨(circleFramedLink3 S Lk).toLink, L.framing⟩ from
        congrArg (Knot.IntFramedLink.mk _) c.framing]
    exact (linkingMatrix_eq_of_isotopicB c.isotopicB).symm
  exact ⟨P, D, _, ⟨fun i => (congrFun c.framing i).symm.trans (hf i), T', L', hP, hL',
    c.isotopicB.trans hiso⟩, hl.symm, ht, fun i => (hw i).symm, hmat ▸ hz⟩

/-- **The Århus integral computed with a rational associator.**  Let surgery on the framed link `L`
give the manifold `M`.  A value of the surgery formula for a group-like associator `Φ` with rational
coefficients, on any diagram of `L` with brackets, is a series of trivalent graphs with rational
coefficients, and over the complex numbers this series is the only value of the Århus integral of
`M`. -/
theorem isValue_iff_of_isSurgeryValue (hΦ : IsAssociator ℚ Φ) (hG : IsGroupLike Φ)
    {M : BordismB.ClosedOrientedManifold 3}
    (hM : Kirby.IsSurgery L.toSphere M.carrier M.orientation) {P : ParenthesizedDiagram m}
    (hP : P.Presents L) {D : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin m)}
    (hl : D.levels = P.slices) (ht : D.top = 1) (hw : ∀ i, D.walk (Sum.inr i) = P.walk i)
    {z : JacobiSeries ℚ (ArcIndex 0 0)}
    (hz : IsSurgeryValue Φ D (L.toSphere.toLink.linkingMatrix L.framing) z) :
    ∃ y, z = JacobiSeries.ofClosed _ y ∧
      ∀ x, IsValue M x ↔ x = Space.Completed.baseChange (algebraMap ℚ ℂ) y := by
  obtain ⟨T, hT, hTL⟩ := TangleB.exists_isMorse_closesTo L.toLink
  obtain ⟨y, hy, hyL⟩ := exists_eq_ofClosed_of_isSurgeryValue hΦ hG hz hl ht hw hP rfl hT hTL
  have hdet : (L.toSphere.toLink.linkingMatrix L.framing).det ≠ 0 := fun h => hz.1 <| by
    rw [← Int.cast_det, h, Int.cast_zero]
  refine ⟨y, hy, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨n, L', T', hdet', hM', hT', hTL', rfl⟩
    rw [hyL]
    exact integral_eq_of_homeomorph hΦ hG (fun ε hε => integratesTwistedCircle hΦ hG hε) hdet' hdet
      hM' hM ⟨_, Manifold.Orientation.homeomorphPreserves_id _⟩ hT' hTL' hT hTL
  · rintro rfl
    exact ⟨m, L, T, hdet, hM, hT, hTL, hyL.symm⟩

end Aarhus

end
