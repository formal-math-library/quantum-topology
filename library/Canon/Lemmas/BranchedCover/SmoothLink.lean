/-
Smooth links of the 3-sphere are links in the sense of branched coverings.
-/
import Canon.Lemmas.Knot.TameOfTube
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Topology.Knot.BranchedCover.Basic

/-!
# Smooth links of the 3-sphere

Each component of a smooth link of the 3-sphere has a tubular neighbourhood, so it is a tame knot.

## Main results

* `Knot.Link.isTame_range`: the components of a smooth link are tame.
* `Knot.Link.isClassicalLink_carrier`: the image of a smooth link is a link.
-/

open Set Metric Topology
open scoped Manifold

namespace Knot.Link

variable {n : ℕ} (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)

/-- The components of a smooth link of the 3-sphere are tame knots. -/
theorem isTame_range (i : Fin n) : IsTame (range (L i)) := by
  obtain ⟨T⟩ := Tube.nonempty_sphere L
  refine IsTame.of_isEmbedding (ν := fun p => T.solidTorusMap i (p.2, p.1))
    ((T.isClosedEmbedding_solidTorusMap i).isEmbedding.comp
      (Homeomorph.prodComm _ _).isEmbedding) ?_
  ext x
  constructor
  · rintro ⟨⟨v, w⟩, hw, rfl⟩
    refine ⟨Complex.arg (v : ℂ), ?_⟩
    have hw' : (w : ℂ) = 0 := hw
    rw [← T.core]
    simp [Tube.solidTorusMap, hw']
  · rintro ⟨t, rfl⟩
    refine ⟨(Circle.exp t, ⟨0, mem_closedBall_self zero_le_one⟩), rfl, ?_⟩
    rw [← T.core]
    exact T.solidTorusMap_exp i _ t

/-- The image of a smooth link of the 3-sphere is a link. -/
theorem isClassicalLink_carrier : IsClassicalLink L.carrier := ⟨n, L, rfl⟩

end Knot.Link
