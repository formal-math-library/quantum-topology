/-
The mutation from the Conway knot to the Kinoshita–Terasaka knot is positive.
-/
import Canon.Lemmas.Knot.ConwayKnotMutant

/-!
# Positive mutation between the Conway knot and the Kinoshita–Terasaka knot

Cut an oriented knot along a sphere that it meets in four points and turn one of the two parts by
a half turn.  The result is a positive mutant when the two parts, each with the orientation that
it has in the first knot, fit together to an oriented knot.  The Conway knot and the
Kinoshita–Terasaka knot are positive mutants.

## Main results

* `Checks.PositiveMutants.exists_isCylinderTurn`
-/

open Diagram Knot Knot.ConwayKnotMutant
open scoped Manifold

namespace Checks.PositiveMutants

/-- **Positive mutation from the Conway knot to the Kinoshita–Terasaka knot.**  Placed in space,
the oriented Conway knot meets a vertical cylinder in four points, and the Kinoshita–Terasaka
knot, in one of its two directions, is the same oriented curve outside the cylinder and the
oriented curve turned by a half turn inside: on both sides the velocities are those of the Conway
knot. -/
theorem exists_isCylinderTurn
    {C KT : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hC : IsConwayKnot C) (hKT : IsKinoshitaTerasakaKnot KT) :
    ∃ M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      C.IsotopicB M.toSphere ∧ M.IsCylinderTurn M' 0 ∧
        (KT.IsotopicB M'.toSphere ∨ KT.reverse.IsotopicB M'.toSphere) := by
  obtain ⟨L, L', ⟨p, hp⟩, ⟨q, hq⟩, hturn⟩ :=
    IntPolygon.exists_turnedRoundings inDisc keepsNeighbours draws draws_turned
  obtain ⟨o, ho⟩ := hC
  obtain ⟨o', ho'⟩ := hKT
  have hK := exists_isotopicB kinoshitaTerasaka_reaches ho' hq
  have hrev : ∀ {N : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1},
      KT.IsotopicB N.reverse.toSphere → KT.reverse.IsotopicB N.toSphere := fun h => by
    have h' := h.reverse
    rwa [Link.toSphere_reverse, Link.reverse_reverse] at h'
  rcases exists_isotopicB conway_reaches ho hp with h | h
  · exact ⟨L, L', h, hturn, hK.imp_right hrev⟩
  · refine ⟨L.reverse, L'.reverse, h, hturn.reverse, hK.symm.imp_right fun h' => hrev ?_⟩
    rwa [Link.reverse_reverse]

end Checks.PositiveMutants
