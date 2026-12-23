/-
The first limit of the coloured Jones polynomials of an alternating link as a Nahm sum: proof.
-/
import Canon.ColoredJones.Tail.Proofs.Armond
import Canon.ColoredJones.Tail.Statements
import Canon.Lemmas.ColoredJones.Tail.BracketTail
import Canon.Lemmas.ColoredJones.Tail.ConnectedDiagram
import Canon.Lemmas.ColoredJones.Tail.LowestNormalisation
import Canon.Lemmas.ColoredJones.Tail.NahmLimit

/-!
# The tail of an alternating link as a Nahm sum

The first limit of the centred state sum of a reduced alternating code is the Nahm sum of its Tait
graph.

## Main results

* `ColoredJones.tail_eq_nahmSum_proved`
-/

open scoped Manifold

namespace ColoredJones

/-- Proof of `ColoredJones.tail_eq_nahmSum`.

Route: as in the published proof, the polynomials are sums over centred states,
`Diagram.PD.vertexTail_eq_centredSum`, whose weights are at least their loads,
`Diagram.PD.weight_dvd_and_load_le`, so that the zeroth limit is `(q)_∞ ^ c` times the sum over all
centred states, `ColoredJones.Tail.Centred.exists_zeroLimit`.  These are the states of the
labellings of the Tait graph, `Diagram.PD.exists_labelState` and `Diagram.PD.labelState_injOn`, with
the same quadratic and linear forms, `Diagram.PD.nahmA_eq_pairing` and
`Diagram.PD.centredLinear_labelState`.  A reduced alternating diagram is `A`-adequate by
`Diagram.PD.IsReduced.isAdequate_of_isAlternating`.  Departure: the state sum is that of the
vertices of the diagram, `Diagram.PD.multiBracketAt_chebyshevS_eq_vertexSum`, and not the
R-matrix sum of a downward diagram; a centred state is the sum of the level sets of its potential,
`Diagram.PD.exists_potential`, and no Hilbert basis is needed; the finite products are compared with
the infinite one directly, `ColoredJones.Tail.Centred.dvd_weightPowerSeries_sub`, and Euler's
expansions are not used. -/
theorem tail_eq_nahmSum_proved {k : ℕ}
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) k)
    (hns : ¬ L.IsSplitLink) (D : Diagram.PD) (o : D.Orientation) (hD : D.IsDiagramOf o L)
    (ha : D.IsAlternating) (hr : D.IsReduced) (hc : 1 ≤ D.numCrossings) :
    ∃ (J : ℕ → Polynomial ℤ) (Φ : PowerSeries ℤ),
      (∀ (D' : Diagram.PD) (o' : D'.Orientation), D'.IsDiagramOf o' L → ∀ n : ℕ,
        LinkPoly.IsLowestNormalisation
          (LinkPoly.toRatFunc (LinkPoly.coloredJones D' o' (n + 1))) (J n)) ∧
      (∀ n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣ (J n : PowerSeries ℤ) - Φ) ∧
      (∀ Φ' : PowerSeries ℤ,
        (∀ n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣ (J n : PowerSeries ℤ) - Φ') →
          Φ' = Φ) ∧
      Nonempty D.TaitFace ∧
      ∀ p₀ : D.TaitFace,
        (∀ l ∈ D.nahmLattice p₀, 2 ∣ D.nahmA l + D.nahmTwiceB l) ∧
        (∀ N : ℤ, {l | l ∈ D.nahmLattice p₀ ∧ D.nahmA l + D.nahmTwiceB l ≤ 2 * N}.Finite) ∧
        (∀ d : ℕ, D.nahmSumCoeff p₀ d = PowerSeries.coeff d Φ) ∧
        ∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0 := by
  have hk : 1 ≤ k := by
    obtain ⟨P, ⟨comp, par, hm⟩, -⟩ := hD
    exact (comp (⟨0, hc⟩, 0)).pos
  have hconn := D.isConnected_iff_numPieces_add_loops.1 (hD.isConnected_of_not_isSplitLink hk hns)
  have hne : D.numPieces ≠ 0 := by
    have : Nonempty D.Crossing := ⟨⟨0, hc⟩⟩
    rw [Diagram.PD.numPieces, Ne, Finset.card_eq_zero, Finset.image_eq_empty]
    exact Finset.univ_nonempty.ne_empty
  have hP : D.numPieces = 1 := by omega
  have hl : D.loops = 0 := by omega
  have hA : D.IsAAdequate := (hr.isAdequate_of_isAlternating ha).1
  obtain ⟨τ₀, hτ₀⟩ := D.exists_isTurning
  choose J hJ using Diagram.PD.exists_coe_eq_vertexTail o τ₀
  have hlim : ∀ p₀ : D.TaitFace, ∃ S : PowerSeries ℤ,
      (∀ d : ℕ, D.nahmSumCoeff p₀ d = PowerSeries.coeff d S) ∧
      (∀ d : ℤ, d < 0 → D.nahmSumCoeff p₀ d = 0) ∧
      ∀ n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣
        (J n : PowerSeries ℤ) - S := by
    intro p₀
    obtain ⟨-, -, τ, hτ, S, h1, h2, h3⟩ := Diagram.PD.exists_nahmSum_limit ha hA hP hl p₀
    exact ⟨S, h1, h2, fun n => by
      rw [hJ, Diagram.PD.vertexTail_eq_vertexTail hτ₀ hτ hA]
      exact h3 n⟩
  have huniq : ∀ Φ Φ' : PowerSeries ℤ,
      (∀ n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣ (J n : PowerSeries ℤ) - Φ) →
      (∀ n : ℕ, (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) ∣ (J n : PowerSeries ℤ) - Φ') →
      Φ' = Φ := fun Φ Φ' h h' => by
    ext d
    have h1 := PowerSeries.X_pow_dvd_iff.1 (dvd_sub (h d) (h' d)) d d.lt_succ_self
    rw [sub_sub_sub_cancel_left, map_sub, sub_eq_zero] at h1
    exact h1
  obtain ⟨p₁⟩ := Diagram.PD.nonempty_taitFace hc
  obtain ⟨S₁, -, -, hS₁⟩ := hlim p₁
  refine ⟨J, _, fun D' o' hD' n => ?_, hS₁, fun Φ' => huniq _ Φ' hS₁, ⟨p₁⟩, fun p₀ => ?_⟩
  · refine LinkPoly.isLowestNormalisation_of_topNormalised ?_ ?_
    · rw [LinkPoly.topNormalised_coloredJones,
        LinkPoly.topNormalised_decoratedBracket_eq hD' hD,
        Diagram.PD.topNormalised_decoratedBracket hτ₀ hA, hJ]
    · rw [← Polynomial.coeff_coe, hJ, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        Diagram.PD.constantCoeff_vertexTail (Diagram.PD.IsStateTurning.of_isTurning D hτ₀) hA]
  · obtain ⟨h1, h2, -⟩ := Diagram.PD.exists_nahmSum_limit ha hA hP hl p₀
    obtain ⟨S, hS, hneg, hdvd⟩ := hlim p₀
    obtain rfl := huniq _ _ hS₁ hdvd
    exact ⟨h1, h2, hS, hneg⟩

end ColoredJones
