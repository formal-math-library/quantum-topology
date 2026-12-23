/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ChordDiagram.Completion
import Canon.Lemmas.RingTheory.GradedCompletionExtension

/-!
# The connected sum of series of chord diagrams, by continuity

The connected sum of chord diagrams extends in only one way to a continuous bilinear map of series
of chord diagrams, the connected sum of series.

## Main results

* `ChordDiagram.Completed.eq_connectedSum_iff`, `ChordDiagram.Space.Completed.eq_connectedSum_iff`
-/

namespace ChordDiagram

variable {k : ℕ} {R : Type*} [CommRing R] (i : Fin k)

/-- The connected sum of series of unframed chord diagrams along the `i`-th circle is the only
continuous bilinear map of series which on homogeneous elements is the connected sum, for the
product topology of the discrete spaces of diagrams with a given number of chords. -/
theorem Completed.eq_connectedSum_iff [∀ d, TopologicalSpace (ReducedSpace.degree R 1 d)]
    [∀ d, DiscreteTopology (ReducedSpace.degree R 1 d)]
    [∀ d, TopologicalSpace (ReducedSpace.degree R k d)]
    [∀ d, DiscreteTopology (ReducedSpace.degree R k d)]
    {F : Completed R 1 →ₗ[R] Completed R k →ₗ[R] Completed R k} :
    F = Completed.connectedSum i ↔
      @Continuous (((d : ℕ) → ReducedSpace.degree R 1 d) × ((d : ℕ) → ReducedSpace.degree R k d))
        ((d : ℕ) → ReducedSpace.degree R k d) _ _ (fun z => F z.1 z.2) ∧
      ∀ p q (a : ReducedSpace.degree R 1 p) (x : ReducedSpace.degree R k q),
        F (Pi.single p a) (Pi.single q x) = Pi.single (p + q)
          ⟨ReducedSpace.connectedSum i a x, ReducedSpace.connectedSum_mem_degree i a.2 x.2⟩ :=
  GradedBilin.eq_extend_iff

/-- The connected sum of series of framed chord diagrams along the `i`-th circle is the only
continuous bilinear map of series which on homogeneous elements is the connected sum, for the
product topology of the discrete spaces of diagrams with a given number of chords. -/
theorem Space.Completed.eq_connectedSum_iff [∀ d, TopologicalSpace (Space.degree R 1 d)]
    [∀ d, DiscreteTopology (Space.degree R 1 d)] [∀ d, TopologicalSpace (Space.degree R k d)]
    [∀ d, DiscreteTopology (Space.degree R k d)]
    {F : Space.Completed R 1 →ₗ[R] Space.Completed R k →ₗ[R] Space.Completed R k} :
    F = Space.Completed.connectedSum i ↔
      @Continuous (((d : ℕ) → Space.degree R 1 d) × ((d : ℕ) → Space.degree R k d))
        ((d : ℕ) → Space.degree R k d) _ _ (fun z => F z.1 z.2) ∧
      ∀ p q (a : Space.degree R 1 p) (x : Space.degree R k q),
        F (Pi.single p a) (Pi.single q x) =
          Pi.single (p + q) ⟨Space.connectedSum i a x, Space.connectedSum_mem_degree i a.2 x.2⟩ :=
  GradedBilin.eq_extend_iff

end ChordDiagram
