/-
Smooth links of the 3-sphere that are topologically equivalent are smoothly equivalent.
-/
import Canon.Bridge.Proofs.Kirby.SphereDiffeo
import Canon.Bridge.Proofs.Knot.CoreStraightening.LinkRegular
import Canon.Bridge.Proofs.Knot.HomeomorphEquivalenceComparison
import Canon.Bridge.Proofs.Manifold.HomotopicOrientation
import Canon.Bridge.Proofs.Manifold.SphereOrientation

/-!
# Topologically equivalent smooth links of the 3-sphere

An orientation-preserving homeomorphism of the 3-sphere that carries one smooth link onto another
may be replaced by an orientation-preserving diffeomorphism.  Hence the links are isotopic up to
the order and the directions of their components.

Route: the homeomorphism is replaced by a homotopic diffeomorphism that carries the one link onto
the other (`Knot.Link.exists_diffeomorph_image_carrier_homotopic`), and homotopic homeomorphisms
of the sphere preserve orientation alike.

## Main results

* `Knot.Link.exists_diffeomorph_image_carrier_of_orientationPreservingEquivalent`
* `Knot.Link.eq_of_orientationPreservingEquivalent`
* `Knot.Link.unorientedEquivalent_of_orientationPreservingEquivalent`
-/

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff

namespace Knot.Link

open Manifold (sphereOrientation)

private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

attribute [local instance] finrank_real_complex_fact'

variable {n n' : ℕ}

/-- **Topologically equivalent smooth links of the sphere are diffeomorphic**, by a diffeomorphism
of the sphere that preserves its orientation. -/
theorem exists_diffeomorph_image_carrier_of_orientationPreservingEquivalent
    (L : Link (𝓡 3) S3 n) (L' : Link (𝓡 3) S3 n')
    (h : OrientationPreservingEquivalent L.carrier L'.carrier) :
    ∃ D : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3, (sphereOrientation 3).Preserves (sphereOrientation 3) D ∧
      D '' L.carrier = L'.carrier := by
  obtain ⟨g, hgo, hg⟩ := h
  obtain ⟨B⟩ := Tube.nonempty_sphere L
  obtain ⟨A⟩ := Tube.nonempty_sphere L'
  obtain ⟨D, hD, hDh⟩ := exists_diffeomorph_image_carrier_homotopic B A g hg
  refine ⟨D, ?_, hD⟩
  have : ConnectedSpace S3 := Subtype.connectedSpace
    (isConnected_sphere (by
      rw [← Module.finrank_eq_rank]
      exact_mod_cast (by simp : 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))) 0 zero_le_one)
  have hDo := ((sphereOrientation 3).homeomorphPreserves_toOther_iff _ D.toHomeomorph).2
    ((homeomorphPreserves_iff_preservesSphereOrientation.2 hgo).of_homotopic (m := 2) one_le_two
      hDh.symm)
  refine ((sphereOrientation 3).preserves_toOther_iff _ _).1 fun x => ?_
  exact hDo.preservesOrientation (D.mdifferentiable (by simp) x)
    (D.mfderivToContinuousLinearEquiv (by simp) x).bijective

/-- Topologically equivalent smooth links of the sphere have the same number of components. -/
theorem eq_of_orientationPreservingEquivalent (L : Link (𝓡 3) S3 n) (L' : Link (𝓡 3) S3 n')
    (h : OrientationPreservingEquivalent L.carrier L'.carrier) : n = n' := by
  obtain ⟨D, -, hD⟩ := exists_diffeomorph_image_carrier_of_orientationPreservingEquivalent L L' h
  exact (L.mapDiffeo D).eq_of_carrier_eq L' ((L.carrier_mapDiffeo D).trans hD)

/-- **Topologically equivalent smooth links of the sphere are isotopic** up to the order and the
directions of their components. -/
theorem unorientedEquivalent_of_orientationPreservingEquivalent (L L' : Link (𝓡 3) S3 n)
    (h : OrientationPreservingEquivalent L.carrier L'.carrier) : L.UnorientedEquivalent L' := by
  obtain ⟨D, hDo, hD⟩ := exists_diffeomorph_image_carrier_of_orientationPreservingEquivalent L L' h
  exact (L.isotopicB_mapDiffeo_sphere D hDo).symm.equivalent.unorientedEquivalent.trans
    (unorientedEquivalent_of_carrier_eq_sphere _ L' ((L.carrier_mapDiffeo D).trans hD))

end Knot.Link

end
