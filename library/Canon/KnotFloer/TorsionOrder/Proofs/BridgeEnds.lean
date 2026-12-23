/-
From the movie of a bridge position to the bound of the torsion order by the bridge number.
-/
import Canon.Knot.BridgeNumber
import Canon.KnotFloer.TorsionOrder.Proofs.SummandBound
import Canon.Lemmas.Grid.LinkExamples
import Canon.Lemmas.Grid.MarkedMinusHomology
import Canon.Lemmas.Grid.Torsion.KnotMinus
import Canon.Lemmas.Grid.TwoGridSign
import Canon.Lemmas.Knot.BridgeMovie
import Canon.Lemmas.Knot.BridgeNumberValues
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.KnotFloer.TorsionDistance

/-!
# The bridge bound from the ends of a movie

A knot with bridge number `b` has a connected sum with its reversed mirror image that is the top
of a ribbon movie from an unknot with at most `b - 1` saddles.  If the ends of such a movie are
related as for a ribbon concordance, the torsion order of the sum is at most `b - 1`, that of the
unknot being zero, and so is that of the knot, a summand.

## Main results

* `KnotFloer.torsionOrder_unknot_eq_zero`: the unknot has torsion order zero.
* `KnotFloer.torsionOrder_le_bridgeNumber_sub_one_of_forall`: the bound from the input.
-/

open scoped Manifold

namespace KnotFloer

/-- The unknot has torsion order zero. -/
theorem torsionOrder_unknot_eq_zero : torsionOrder Knot.unknot.toSphere = 0 := by
  have h : Grid.Diagram.unknotTwo.PresentsAt ![0] Knot.unknot.toSphere :=
    (Grid.Diagram.presentsAt_toSphere Grid.Diagram.unknotTwo_bijective
      (Grid.Diagram.isGridCurve_gridLink _ _ Grid.Diagram.unknotTwo_injective)).of_isotopic
      Grid.Diagram.isotopic_gridLink_unknotTwo.toSphere
  obtain ⟨e⟩ := Grid.Diagram.unknotTwo_nonempty_markedMinusHomology_linearEquiv (k := ZMod 2)
    Grid.TwoGrid.lowerRowSign 0
  have heq : Grid.Diagram.unknotTwo.markedMinusHomology (ZMod 2) (fun _ => 1) ![0] =
      Grid.Diagram.unknotTwo.markedMinusHomology (ZMod 2) Grid.TwoGrid.lowerRowSign.sign ![0] := by
    unfold Grid.Diagram.markedMinusHomology
    rw [Grid.Diagram.unknotTwo.minusHomology_eq_of_two_eq_zero (k := ZMod 2) (by decide)
      (fun _ => 1) Grid.TwoGrid.lowerRowSign.sign]
  rw [torsionOrder_eq_of_presentsAt h, heq, Module.powTorsionOrder_congr_linearEquiv e]
  exact Module.powTorsionOrder_eq_zero_of_isTorsionFree

/-- **The bridge bound from the ends of a movie.** -/
theorem torsionOrder_le_bridgeNumber_sub_one_of_forall
    (hends : ∀ (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1)
      (j j' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {n n' : ℕ} (G : Grid.Diagram n)
      (G' : Grid.Diagram n') (c : Fin n) (c' : Fin n'),
      M.level 0 = ⟨1, D₀⟩ → M.level (Fin.last M.length) = ⟨1, D₁⟩ →
      D₀.IsDiagramOf j → D₁.IsDiagramOf j' → M.euler = 0 →
      (∀ i a, ∃ b, (M.step i).Rel a b) →
      G.PresentsAt ![c] j.toSphere → G'.PresentsAt ![c'] j'.toSphere →
      ∃ b ≤ Nat.card {i // (M.step i).euler = -1},
        ∃ (Φ : G.collapsedHomology ![c] →ₗ[ZMod 2] G'.collapsedHomology ![c'])
          (E : G'.collapsedHomology ![c'] →ₗ[ZMod 2] G.collapsedHomology ![c]),
          (∀ x, Φ (G.collapsedVar ![c] x) = G'.collapsedVar ![c'] (Φ x)) ∧
          (∀ y, E (G'.collapsedVar ![c'] y) = G.collapsedVar ![c] (E y)) ∧
          (∀ x, (G.collapsedVar ![c] ^ b) (E (Φ x)) = (G.collapsedVar ![c] ^ b) x) ∧
          (∀ y, (G'.collapsedVar ![c'] ^ b) (Φ (E y)) = (G'.collapsedVar ![c'] ^ b) y))
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    (∃ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K'.toSphere.IsotopicB K) ∧
      ∀ K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, K'.toSphere.IsotopicB K →
        torsionOrder K ≤ ((Knot.bridgeNumber K' - 1 : ℕ) : ℕ∞) := by
  refine ⟨?_, fun K' hK' => ?_⟩
  · obtain ⟨k, hk⟩ := Knot.Link.exists_isotopic_toSphere K
    exact ⟨k, hk.symm⟩
  obtain ⟨L, hL, hLM, hn⟩ := Knot.exists_isMorse_encard_eq_bridgeNumber K'
  obtain ⟨U, S, M, D₀, D₁, hU, hS, h0, h1, hD₀, hD₁, heuler, -, hrel, hk⟩ :=
    Knot.exists_planeMovie_of_heightMaxima L hLM hn
  have hdist : torsionDistance U.toSphere S.toSphere ≤ ((Knot.bridgeNumber K' - 1 : ℕ) : ℕ∞) := by
    obtain ⟨n, G, c, hG⟩ := exists_presentsAt U.toSphere
    obtain ⟨n', G', c', hG'⟩ := exists_presentsAt S.toSphere
    obtain ⟨b, hb, Φ, E, hΦ, hE, hEΦ, hΦE⟩ := hends M D₀ D₁ U S G G' c c' h0 h1 hD₀ hD₁ heuler
      hrel hG hG'
    rw [torsionDistance_eq_of_presentsAt hG hG']
    exact (G.powRangeDistance_markedMinusHomology_le _ G' _ b Φ E hΦ hE hEΦ hΦE).trans
      (by exact_mod_cast hb.trans hk)
  have hSle : torsionOrder S.toSphere ≤ ((Knot.bridgeNumber K' - 1 : ℕ) : ℕ∞) := by
    by_cases hne : torsionOrder U.toSphere = torsionOrder S.toSphere
    · obtain ⟨n, G, c, hG⟩ := exists_presentsAt U.toSphere
      rw [← hne, torsionOrder_eq_of_presentsAt hG,
        ← torsionOrder_eq_of_presentsAt (hG.of_isotopic hU.toSphere), torsionOrder_unknot_eq_zero]
      exact zero_le
    · exact (le_max_right _ _).trans ((max_torsionOrder_le_torsionDistance hne).trans hdist)
  obtain ⟨n, G, c, hG⟩ := exists_presentsAt L.toSphere
  rw [torsionOrder_eq_of_presentsAt (hG.of_isotopic (hL.toSphere.symm.trans hK')),
    ← torsionOrder_eq_of_presentsAt hG]
  exact (torsionOrder_le_of_isConnectedSum hS).trans hSle

end KnotFloer
