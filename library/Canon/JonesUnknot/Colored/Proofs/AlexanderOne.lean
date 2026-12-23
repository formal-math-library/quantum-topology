/-
A knot with the coloured Jones polynomials of the unknot has Alexander polynomial one.
-/
import Canon.Bridge.Proofs.KnotPolynomial.ColoredJones
import Canon.Bridge.Proofs.KnotPolynomial.DiagramOfLink
import Canon.Burau.Alexander
import Canon.JonesUnknot.Colored.Statements
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Burau.Values
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.MelvinMorton.AlexanderConway
import Canon.Lemmas.MelvinMorton.KnotSeries

/-!
# The coloured Jones polynomials of the unknot force the Alexander polynomial one

By Melvin and Morton the top coefficients of the expansion of the coloured Jones polynomials are
inverse to the Alexander–Conway series.  So a knot with the coloured Jones polynomials of the
unknot has the Alexander polynomial `1`, and the last clause of
`JonesUnknot.isotopic_unknot_iff_coloredJones_eq` holds for knots with another Alexander
polynomial, as its hypothesis fails for them.  This is a partial result, not a proof of it.
-/

open scoped Manifold
open LaurentPolynomial

namespace ConjectureProofs.JonesUnknot

open MelvinMorton

/-- The coloured Jones polynomials of a diagram of a knot are those of a braid word of it. -/
theorem coloredJones_eq_invert_unnormalized
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : K.IsotopicB L.toSphere) {m : ℕ} {w : List (Fin (m - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L)
    {P : Diagram.PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K) (n : ℕ) :
    LinkPoly.coloredJones P o n = invert (ColoredJones.unnormalized n m w) := by
  have hcard := P.card_component.trans hP.numComponents_eq
  obtain ⟨M, hKM, hPM⟩ := hP
  have hPL : P.IsDiagramOf o L :=
    hPM.of_isotopic (Knot.Link.isotopic_of_isotopic_toSphere (hKM.symm.trans hL))
  rw [← LinkPoly.coloredJones_toLinkDiagram P o hcard]
  exact ColoredJones.coloredJones_eq_invert_unnormalized_of_isClosure hw
    (Diagram.PD.isDiagramOf_iff_represents.1 hPL) n

/-- **A knot with the coloured Jones polynomials of the unknot has Alexander polynomial one.** -/
theorem alexander_eq_one_of_coloredJones_eq
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : K.IsotopicB L.toSphere)
    (h : ∀ N : ℕ, 1 ≤ N → ∃ (P : Diagram.PD) (o : P.Orientation) (P' : Diagram.PD)
      (o' : P'.Orientation), P.IsDiagramOfSphere o K ∧
        P'.IsDiagramOfSphere o' Knot.unknot.toSphere ∧
          LinkPoly.coloredJones P o N = LinkPoly.coloredJones P' o' N)
    {m : ℕ} [NeZero m] {w : List (Fin (m - 1) × Bool)}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L) :
    Burau.alexander (Braid.BraidGroup.mk m (FreeGroup.mk w)) = 1 := by
  have hu : Braid.IsClosure (Braid.BraidGroup.mk 1 (FreeGroup.mk [])) Knot.unknot := by
    rw [← FreeGroup.one_eq_mk, map_one]
    exact Braid.ClosedBraid.isClosure_one_unknot
  have hjones : ∀ k, 1 ≤ k → ColoredJones.unnormalized k m w =
      ColoredJones.unnormalized k 1 [] := fun k hk => by
    obtain ⟨P, o, P', o', hP, hP', he⟩ := h k hk
    rw [coloredJones_eq_invert_unnormalized hL hw hP,
      coloredJones_eq_invert_unnormalized (Knot.Link.IsotopicB.refl _) hu hP'] at he
    exact invert.injective he
  have hseries : series L = series Knot.unknot := by
    refine PowerSeries.ext fun n => ?_
    rw [series, series, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
    refine eq_of_forall_sum_mul_pow_eq (n := n) (fun k hk => ?_) le_rfl
    rw [← coeff_unnormalized_div_eq_sum_expansionCoeff hw n k hk,
      ← coeff_unnormalized_div_eq_sum_expansionCoeff hu n k hk, hjones k hk]
  have hw' : series L * alexanderConwaySeries (Braid.BraidGroup.mk m (FreeGroup.mk w)) = 1 := by
    rw [series_eq_highestOrderPart hw, highestOrderPart_mul_alexanderConwaySeries hw]
  have hu' : series L * alexanderConwaySeries (Braid.BraidGroup.mk 1 (FreeGroup.mk [])) = 1 := by
    rw [hseries, series_eq_highestOrderPart hu, highestOrderPart_mul_alexanderConwaySeries hu]
  have hA := left_inv_eq_right_inv (by rw [mul_comm]; exact hw') hu'
  rw [alexanderConwaySeries_eq_of_isClosure w L hw,
    alexanderConwaySeries_eq_of_isClosure _ Knot.unknot hu] at hA
  have hu0 : hDivExpHalfSub ≠ 0 := fun h0 => by
    have := constantCoeff_hDivExpHalfSub
    simp [h0] at this
  have := expExpansion_injective one_ne_zero (mul_left_cancel₀ hu0 hA)
  rw [this, ← FreeGroup.one_eq_mk, map_one, Burau.alexander_eq, Burau.alex_one_strand, map_one]
  simp

end ConjectureProofs.JonesUnknot
