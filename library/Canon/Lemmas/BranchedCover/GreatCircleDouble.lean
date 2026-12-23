import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.BranchedCover.Sphere
import Canon.Manifold3.BranchedCover

/-!
# The angle-doubling covering of the 3-sphere is a double branched covering

The map `(z, w) ↦ (z, w² / |w|)` of the 3-sphere is a double covering branched along the great
circle `w = 0`: around a point of the circle it is the angle-doubling map in the coordinates
`(w, Im (ū z))` of `BranchedCover.axisChart`.
-/

open Metric Set Topology Knot.OpenBook Manifold3 Sphere3

noncomputable section

namespace BranchedCover

/-- The first complex coordinate is not changed by `polarCover`. -/
theorem z₁_polarCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    z₁ (polarCover x : EuclideanSpace ℝ (Fin 4)) = z₁ (x : EuclideanSpace ℝ (Fin 4)) :=
  rfl

/-- The second complex coordinate is doubled in angle by `polarCover`. -/
theorem z₂_polarCover (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    z₂ (polarCover x : EuclideanSpace ℝ (Fin 4)) =
      polarDouble (z₂ (x : EuclideanSpace ℝ (Fin 4))) := by
  have h : z₂ (x : EuclideanSpace ℝ (Fin 4)) = ⟨x.1 2, x.1 3⟩ := by
    simp [z₂, Complex.ext_iff]
  rw [h]
  apply Complex.ext <;> simp [z₂, polarCover]

/-- The great circle is where the second complex coordinate vanishes. -/
theorem mem_greatCircle_iff_z₂ (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    x ∈ Sphere3.greatCircle ↔ z₂ (x : EuclideanSpace ℝ (Fin 4)) = 0 := by
  simp [Sphere3.greatCircle, z₂, Complex.ext_iff]

/-- The map `(z, w) ↦ (z, w² / |w|)` of the 3-sphere is a double covering branched along the
great circle `w = 0`. -/
theorem isDoubleBranchedCover_polarCover :
    IsDoubleBranchedCover polarCover Sphere3.greatCircle := by
  refine ⟨fun y hy => ?_, fun b hb => ?_⟩
  · obtain ⟨x, rfl⟩ := polarCover_surjective y
    have hx : halfTurn x ≠ x := fun h =>
      hy ((polarCover_mem_greatCircle_iff x).2 ((halfTurn_eq_self_iff x).1 h))
    have hq : IsQuotientMap polarCover :=
      continuous_polarCover.isClosedMap.isQuotientMap continuous_polarCover polarCover_surjective
    exact isEvenlyCovered_fin_two_of_involution hq continuous_halfTurn halfTurn_halfTurn
      polarCover_eq_iff hx
  · rw [mem_greatCircle_iff_z₂] at hb
    have hu : ‖z₁ (b : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
      have h := sq_add_sq_of_mem_sphere b
      rw [hb, norm_zero] at h
      nlinarith [norm_nonneg (z₁ (b : EuclideanSpace ℝ (Fin 4)))]
    refine ⟨axisChart _ hu, axisChart _ hu, ?_, ?_, ?_, fun y _ => ?_, fun x _ => ?_⟩
    · change 0 < (starRingEnd ℂ (z₁ (b : EuclideanSpace ℝ (Fin 4))) *
        z₁ (b : EuclideanSpace ℝ (Fin 4))).re
      rw [conj_mul_self_of_norm_eq_one hu]
      simp
    · ext y
      simp only [axisChart_source, mem_preimage, mem_ofPred_eq, z₁_polarCover]
    · ext q
      simp only [axisChart_target, mem_preimage, mem_ofPred_eq]
      rw [show (angleDoubling q).1 = polarDouble q.1 from rfl,
        show (angleDoubling q).2 = q.2 from rfl, norm_polarDouble]
    · rw [axisChart_apply, axisChart_apply, z₁_polarCover, z₂_polarCover]
      rfl
    · rw [axisChart_apply]
      exact mem_greatCircle_iff_z₂ x

end BranchedCover
