/-
The invariant τ of closures of positive braids: proof.
-/
import Canon.GridConcordance.PositiveBraid.Statements
import Canon.KnotFloer.Tau.Proofs.PositiveBraidClosure

/-!
# Proof of the value of `τ` on closures of positive braids

A positive word of the braid gives the bounds of `τ` by inserted letters and, through its closure
diagram, the two genera.

## Main results

* `GridConcordance.isGridTau_closure_positiveBraid_proved`
-/

namespace GridConcordance

open scoped Manifold
open Metric

-- The statement is elaborated without `TopCat.of.chartedSpace` in scope; with it the manifold
-- structure of Euclidean space over itself is found by another path.
attribute [local instance 2000] chartedSpaceSelf

/-- **`τ` of closures of positive braids.**

Route: as in Livingston's corollary, the knot is compared with a torus knot whose surface
contains the surface of the braid.  The four-ball genus bound enters as the bound by inserted
letters (`Grid.Diagram.hasHatCycle_of_sublist`): from a word of the unknot inside the word it
gives `τ ≤ g`, from a torus braid word around it `g ≤ τ`, both in
`isGridTau_of_isClosedBraid_positive`.  The value on torus knots, cited there from Ozsváth and
Szabó, is `Grid.exists_le_hasHatCycle_torusKnot`, a grid computation.
Departures: the inclusion of Seifert surfaces is an inclusion of words, and the genera are
`two_mul_genus_of_isClosedBraid_positive` and `fourBallGenus_eq_genus_of_isClosedBraid_positive`,
from Rasmussen's invariant of positive diagrams
(`KhovanovB.rasmussenS_eq_of_isPositive_of_isDiagramOfSphere`).  These are joined to `τ` in
`isGridTau_genus_of_isClosure_positive`; the torus braid's closure is
`exists_isClosure_torusBraid_torusKnot`. -/
theorem isGridTau_closure_positiveBraid_proved :
    (∀ (n : ℕ) (w : List (Fin (n - 1)))
        (k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
        (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1),
        Braid.IsClosure (w.map Braid.BraidGroup.σ).prod k → K.IsotopicB k.toSphere →
          ∃ g : ℕ, 2 * (g : ℤ) = w.length - n + 1 ∧ KnotFloer.IsGridTau K g ∧
            (∀ m : ℤ, KnotFloer.IsGridTau K m → m = g) ∧
            Knot.fourBallGenus K = g ∧ Knot.genus K = g) ∧
      ∀ (p q : ℕ), 0 < p → 0 < q → ∀ h : Int.gcd (p : ℤ) (q : ℤ) = 1,
        (∃ k : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
            Braid.IsClosure (Braid.torusBraid p q) k ∧
              (Knot.torusKnot p q h).IsotopicB k.toSphere) ∧
          (∃! m : ℤ, KnotFloer.IsGridTau (Knot.torusKnot p q h) m) ∧
          (∀ m : ℤ, KnotFloer.IsGridTau (Knot.torusKnot p q h) m →
            2 * m = ((p : ℤ) - 1) * ((q : ℤ) - 1)) ∧
          (p = 1 ∨ q = 1 → (Knot.torusKnot p q h).IsotopicB Knot.unknot.toSphere ∧
            KnotFloer.IsGridTau (Knot.torusKnot p q h) 0) := by
  refine ⟨fun n w k K hk hK => ?_, fun p q hp hq h => ?_⟩
  · rw [← Braid.mk_map_true_eq_prod] at hk
    have hw : ∀ a ∈ w.map fun i => (i, true), a.2 = true := fun a ha => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      rfl
    obtain ⟨ht, h4, hg⟩ := isGridTau_genus_of_isClosure_positive hw hk hK.symm
    rw [List.length_map] at hg
    exact ⟨Knot.genus K, hg, ht, fun m hm => isGridTau_unique hm ht, h4, rfl⟩
  · obtain ⟨k, hk, hkT⟩ := exists_isClosure_torusBraid_torusKnot p q hp hq h
    obtain ⟨g, hg, h2⟩ := exists_isGridTau_torusKnot p q hp hq h
    refine ⟨⟨k, hk, hkT.symm⟩, ⟨g, hg, fun m hm => isGridTau_unique hm hg⟩,
      fun m hm => by rw [isGridTau_unique hm hg]; exact h2, fun h1 => ⟨?_, ?_⟩⟩
    · exact torusKnot_isotopic_unknot_of_eq_one p q h (by exact_mod_cast h1)
    · have hg0 : g = 0 := by
        rcases h1 with rfl | rfl <;> simpa using h2
      exact_mod_cast hg0 ▸ hg

end GridConcordance
