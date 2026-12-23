/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FiniteTypeFoundations.QTangleIntegral.ChordMap
import Canon.Lemmas.Jacobi.StrandResolution.Bijective
import Canon.Lemmas.StrandChord.Completed

/-!
# Series of chord diagrams as series of Jacobi diagrams

A chord diagram on strands is read as the Jacobi diagram on a skeleton that has an edge for every
chord, and every formal series of Jacobi diagrams on the skeleton arises from chord diagrams.

## Main results

* `FiniteTypeFoundations.completedChordsToJacobi_ofDiagram`: the series of one chord diagram.
* `FiniteTypeFoundations.completedChordsToJacobi_surjective`: chord diagrams give all series.
-/

noncomputable section

namespace FiniteTypeFoundations

open StrandChord Jacobi

variable {X : Type} [DecidableEq X] (R : Type*) [CommRing R] (closed : X → Bool)

/-- **The series of one chord diagram** lives in the degree of the diagram. It is a Jacobi diagram
without trivalent vertices whose legs are the end points of the chords: the edges are the chords,
and along each component the legs follow each other by height. -/
theorem completedChordsToJacobi_ofDiagram (D : StrandChord.Diagram X) :
    ∃ (E : TangleDiagram X) (p : E.L ≃ {z // z ∈ Raw.points D.chords}), IsEmpty E.V ∧
      (∀ l m, E.graph.pair (Sum.inr l) = Sum.inr m ↔ s((p l).1, (p m).1) ∈ D.chords) ∧
      (∀ x l, l ∈ E.legs x ↔ (p l).1.1 = x) ∧
      (∀ x, (E.legs x).Pairwise fun l m => (p l).1.2 < (p m).1.2) ∧
      ∀ d, (completedChordsToJacobi R closed (CompletedChordAlgebra.ofDiagram R D)).1 d =
        if d = D.degree then TangleSpace.of R (skeletonKinds closed) E else 0 := by
  refine ⟨chordTangle D, Equiv.refl _, inferInstanceAs (IsEmpty (Fin 0)), fun z w =>
    Sum.inr_injective.eq_iff.trans ⟨fun h => ?_, fun h => partner_eq D.isValid_chords h⟩,
    fun x l => mem_sortByHeight _, fun x => ?_, fun d => ?_⟩
  · subst h
    exact mk_partner_mem z
  · exact pairwise_sortByHeight Subtype.val_injective x
  · rw [completedChordsToJacobi_apply, CompletedChordAlgebra.component_ofDiagram]
    split_ifs
    · rw [chordsToJacobi_of]
    · rw [map_zero]

/-- **Chord diagrams give all series**: every formal series of Jacobi diagrams on the skeleton comes
from one of chord diagrams on its strands. -/
theorem completedChordsToJacobi_surjective :
    Function.Surjective (completedChordsToJacobi R closed) := by
  intro y
  have key : ∀ d, y.1 d ∈ (ChordAlgebra.degreePart R X d).map (chordsToJacobi R closed) := by
    intro d
    refine Submodule.span_le.mpr ?_ (y.2 d)
    rintro _ ⟨D, rfl, rfl⟩
    refine Submodule.span_le.mpr ?_
      (TangleSpace.of_mem_span_isEmpty_degree (skeletonKinds_interval_or_circle closed) D)
    rintro _ ⟨E, hE, hdeg, rfl⟩
    obtain ⟨C, hC, hiso⟩ := StrandResolution.exists_chordTangle_iso E (skeletonKinds closed)
    refine ⟨ChordAlgebra.of R X C, Submodule.subset_span ⟨C, hC.trans hdeg, rfl⟩, ?_⟩
    rw [chordsToJacobi_of, TangleSpace.of_iso hiso]
  choose a ha hay using key
  refine ⟨⟨PowerSeries.mk a, fun d => by rw [PowerSeries.coeff_mk]; exact ha d⟩,
    Subtype.ext (funext fun d => ?_)⟩
  rw [completedChordsToJacobi_apply, ← hay d]
  exact congrArg _ (PowerSeries.coeff_mk d a)

end FiniteTypeFoundations

end
