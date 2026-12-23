import Canon.Lemmas.ComplementaryLemmas.OpenCellular.Disc

/-!
# The surface of a Riemann surface with holes

A compact Riemann surface of genus `g` from which `n` coordinate discs are removed is the standard
surface of genus `g` with `n` holes.  In particular, what is left of the Riemann sphere when one
disc is removed is the standard surface of genus zero with one hole, a closed disc.

## Main results

* `ComplementaryLemmas.BorderedDisc.exists_borderedSurface`: the standard surface with holes.
* `ComplementaryLemmas.BorderedDisc.exists_borderedSurface_disc`: the closed disc.
-/

open Set Topology
open Canon.Skein (ClosedSurface BorderedSurface Disc)

namespace ComplementaryLemmas.BorderedDisc

/-- A Riemann surface homeomorphic to the standard surface of genus `g`, without `n` coordinate
discs, is the standard surface of genus `g` with `n` holes. -/
theorem exists_borderedSurface {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {g n : ℕ}
    (e : ClosedSurface g ≃ₜ X) (c : BoundaryCoordinates X n) :
    ∃ B : BorderedSurface, B.genus = g ∧ B.holes = n ∧ Nonempty (c.surface ≃ₜ B.Carrier) := by
  have hemb (i : Fin n) : IsEmbedding fun z : Disc => (c.coord i).symm z :=
    IsEmbedding.subtypeVal.comp ((c.coord i).toHomeomorphSourceTarget.symm.isEmbedding.comp
      (IsEmbedding.inclusion (c.closedBall_subset i)))
  refine ⟨⟨g, n, fun i z => e.symm ((c.coord i).symm z), fun i => e.symm.isEmbedding.comp (hemb i),
    fun i j hij => ?_⟩, rfl, rfl, ⟨e.symm.subtype fun x => ?_⟩⟩
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact Set.disjoint_left.1 (c.pairwise_disjoint hij) ⟨z, z.2, rfl⟩
      ⟨w, w.2, e.symm.injective hw⟩
  · constructor
    · rintro hx i z hz h
      exact hx i ⟨z, mem_ball_zero_iff.2 hz, e.symm.injective h⟩
    · rintro hx i ⟨z, hz, h⟩
      exact hx i ⟨z, Metric.ball_subset_closedBall hz⟩ (mem_ball_zero_iff.1 hz)
        (congrArg e.symm h)

open Canon.Models.RiemannSphereOnePoint in
attribute [local instance] sphereChartedSpace in
/-- What is left of the Riemann sphere without a coordinate disc is the standard surface of genus
zero with one hole. -/
theorem exists_borderedSurface_disc : ∃ B : BorderedSurface, B.genus = 0 ∧ B.holes = 1 ∧
    Nonempty (DiscSurface.coords.surface ≃ₜ B.Carrier) :=
  exists_borderedSurface surfaceZeroHomeomorph DiscSurface.coords

end ComplementaryLemmas.BorderedDisc
