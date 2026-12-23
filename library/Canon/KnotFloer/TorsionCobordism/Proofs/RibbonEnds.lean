/-
From the two ends of a ribbon movie to the torsion distance of the ends of a ribbon concordance.
-/
import Canon.Lemmas.Grid.Torsion.KnotMinus
import Canon.Lemmas.Knot.RibbonMovie
import Canon.Lemmas.KnotFloer.TorsionDistance

/-!
# The ends of a ribbon concordance

A ribbon concordance gives a movie without deaths with no more saddle steps than saddles.  If the
collapsed homologies of presentations of the ends of such a movie are related by two maps that
are inverse up to what `v ^ b` kills, `b` being at most the number of saddle steps, the torsion
distance of the two knots is at most that number.

## Main results

* `KnotFloer.torsionDistance_le_of_forall_movie`: the reduction of one ribbon concordance to the
  ends of a movie.
-/

open scoped Manifold

namespace KnotFloer

/-- **One ribbon concordance, from the ends of its movie.** -/
theorem torsionDistance_le_of_forall_movie
    (hends : ∀ (M : Diagram.PlaneMovie) (D₀ D₁ : Diagram.PlaneDiagram 1)
      (j j' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {n n' : ℕ} (G : Grid.Diagram n)
      (G' : Grid.Diagram n') (c : Fin n) (c' : Fin n'),
      M.level 0 = ⟨1, D₀⟩ → M.level (Fin.last M.length) = ⟨1, D₁⟩ →
      D₀.IsDiagramOf j → D₁.IsDiagramOf j' → M.euler = 0 →
      (∀ i a, ∃ b, (M.step i).Rel a b) →
      G.PresentsAt ![c] j.toSphere → G'.PresentsAt ![c'] j'.toSphere →
      ∃ b ≤ Nat.card {i // (M.step i).euler = -1}, ∃ (Φ : G.collapsedHomology ![c] →ₗ[ZMod 2] G'.collapsedHomology ![c'])
        (E : G'.collapsedHomology ![c'] →ₗ[ZMod 2] G.collapsedHomology ![c]),
        (∀ x, Φ (G.collapsedVar ![c] x) = G'.collapsedVar ![c'] (Φ x)) ∧
        (∀ y, E (G'.collapsedVar ![c'] y) = G.collapsedVar ![c] (E y)) ∧
        (∀ x, (G.collapsedVar ![c] ^ b) (E (Φ x)) = (G.collapsedVar ![c] ^ b) x) ∧
        (∀ y, (G'.collapsedVar ![c'] ^ b) (Φ (E y)) = (G'.collapsedVar ![c'] ^ b) y))
    {L L' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {F : ℝ × ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × ℝ} {k : ℕ}
    (h : Knot.IsRibbonConcordanceWith L L' F k) : torsionDistance L L' ≤ k := by
  obtain ⟨j, j', M, D₀, D₁, hj, hj', h0, h1, hD₀, hD₁, heuler, -, hrel, hk⟩ :=
    h.exists_planeMovie
  obtain ⟨n, G, c, hG⟩ := exists_presentsAt j.toSphere
  obtain ⟨n', G', c', hG'⟩ := exists_presentsAt j'.toSphere
  obtain ⟨b, hb, Φ, E, hΦ, hE, hEΦ, hΦE⟩ := hends M D₀ D₁ j j' G G' c c' h0 h1 hD₀ hD₁ heuler
    hrel hG hG'
  rw [torsionDistance_eq_of_presentsAt (hG.of_isotopic hj.symm) (hG'.of_isotopic hj'.symm)]
  exact (G.powRangeDistance_markedMinusHomology_le _ G' _ b Φ E hΦ hE hEΦ hΦE).trans
    (by exact_mod_cast hb.trans hk)

end KnotFloer
