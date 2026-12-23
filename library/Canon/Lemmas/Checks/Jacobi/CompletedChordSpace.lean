import Canon.Jacobi.ChordSpace
import Canon.Lemmas.Jacobi.ChordDegreeSpan
import Canon.Lemmas.Jacobi.Resolution.Bijective

/-!
# Series of chord diagrams and series of closed diagrams

The map `λ` identifies the chord diagrams of each order, modulo the four-term relations, with the
closed diagrams of the same degree. Hence the map that it induces on formal series is an
isomorphism too: every series of closed Jacobi diagrams is the series of exactly one series of
framed chord diagrams.

## Main results

* `Checks.ChordSeries.map_degree`: the chord diagrams of order `n` give the whole part of degree
  `n` of the space of closed diagrams.
* `Checks.ChordSeries.comap_degreePart`: a class of chord diagrams whose image has degree `n` has
  order `n`.
* `Checks.ChordSeries.ofCompletedChordSpace_bijective`: the map on series is a bijection.
-/

open ChordDiagram Jacobi

namespace Checks.ChordSeries

variable (k : Type*) [CommRing k]

/-- The map `λ` carries the chord diagrams of order `n` onto the part of degree `n` of the space of
closed diagrams. -/
theorem map_degree (n : ℕ) : (ChordDiagram.Space.degree k 1 n).map (ofChordSpace k) =
    TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n := by
  refine le_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact ofChordSpace_mem_degreePart k n x hx
  · obtain ⟨c, rfl⟩ := exists_finsupp_ofChordDiagram_eq k hy
    refine Submodule.sum_mem _ fun D _ => Submodule.smul_mem _ _
      ⟨ChordDiagram.Space.of k D.1, ?_, ofChordSpace_of k D.1⟩
    have h := ChordDiagram.Space.of_mem_degree k D.1
    rwa [D.2] at h

/-- A class of chord diagrams whose image under `λ` has degree `n` is a combination of chord
diagrams of order `n`. -/
theorem comap_degreePart (n : ℕ) :
    (TangleSpace.degreePart k (fun _ : Unit => SiteKind.circle) n).comap (ofChordSpace k) =
      ChordDiagram.Space.degree k 1 n := by
  rw [← map_degree, Submodule.comap_map_eq_of_injective (ofChordSpace_injective k)]

/-- The map that `λ` induces on formal series is a bijection between the series of framed chord
diagrams and the series of closed Jacobi diagrams. -/
theorem ofCompletedChordSpace_bijective [Invertible (2 : k)] :
    Function.Bijective (ofCompletedChordSpace k) := by
  have key (x : ChordDiagram.Space.Completed k 1) (d : ℕ) :
      GradedCompletion.component _ d (ofCompletedChordSpace k x) = ofChordSpace k (x.term d) :=
    PowerSeries.coeff_mk d fun d => ofChordSpace k (x.term d)
  refine ⟨fun x y h => funext fun d => Subtype.ext (ofChordSpace_injective k ?_), fun y => ?_⟩
  · exact (key x d).symm.trans ((congrArg (GradedCompletion.component _ d) h).trans (key y d))
  · have hy (d : ℕ) : ∃ x : ChordDiagram.Space.degree k 1 d,
        ofChordSpace k x = GradedCompletion.component _ d y := by
      have h : GradedCompletion.component _ d y ∈
          (ChordDiagram.Space.degree k 1 d).map (ofChordSpace k) := map_degree k d ▸ y.2 d
      obtain ⟨x, hx, e⟩ := h
      exact ⟨⟨x, hx⟩, e⟩
    choose x hx using hy
    exact ⟨x, GradedCompletion.ext fun d => (key x d).trans (hx d)⟩

end Checks.ChordSeries
