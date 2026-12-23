/-
From the two ends of the movie of a cobordism to the torsion orders of its ends.
-/
import Canon.Lemmas.Grid.Torsion.KnotMinus
import Canon.Lemmas.KnotFloer.TorsionDistance

/-!
# The ends of a knot cobordism

Call a class of collapsed homology torsion if a power of the variable `v` kills it.  If, whenever
`v ^ N` kills the torsion of a presentation of the second end, `v ^ (max N a + b)` kills that of
a presentation of the first, `a` being at most `d`, the torsion order of the first knot is at
most the larger of `d` and that of the second, plus `b`.

## Main results

* `KnotFloer.torsionOrder_le_max_add_of_forall`: the bound.
-/

open scoped Manifold

namespace KnotFloer

/-- **The torsion orders of the ends, from their presentations.** -/
theorem torsionOrder_le_max_add_of_forall
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {j j' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hj : K.IsotopicB j.toSphere) (hj' : K'.IsotopicB j'.toSphere) {d : ℕ∞} {b : ℕ}
    (hkill : ∀ {n n' : ℕ} (G : Grid.Diagram n) (G' : Grid.Diagram n') (c : Fin n) (c' : Fin n'),
      G.PresentsAt ![c] j.toSphere → G'.PresentsAt ![c'] j'.toSphere →
      ∃ a : ℕ, (a : ℕ∞) ≤ d ∧ ∀ N : ℕ,
        (∀ y, (∃ T, (G'.collapsedVar ![c'] ^ T) y = 0) → (G'.collapsedVar ![c'] ^ N) y = 0) →
        ∀ x, (∃ T, (G.collapsedVar ![c] ^ T) x = 0) →
          (G.collapsedVar ![c] ^ (max N a + b)) x = 0) :
    torsionOrder K ≤ max d (torsionOrder K') + b := by
  obtain ⟨n, G, c, hG⟩ := exists_presentsAt j.toSphere
  obtain ⟨n', G', c', hG'⟩ := exists_presentsAt j'.toSphere
  obtain ⟨a, ha, h⟩ := hkill G G' c c' hG hG'
  rw [torsionOrder_eq_of_presentsAt (hG.of_isotopic hj.symm),
    torsionOrder_eq_of_presentsAt (hG'.of_isotopic hj'.symm)]
  refine (G.powTorsionOrder_markedMinusHomology_le _ G' _ h).trans ?_
  gcongr

end KnotFloer
