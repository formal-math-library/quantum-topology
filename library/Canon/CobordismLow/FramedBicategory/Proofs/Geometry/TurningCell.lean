import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.ArcClasses
import Canon.Lemmas.CobordismLow.CurveFraming

/-!
# The oriented class of a turning cell

Two framed 1-bordisms of one length on one curve with an angle of the change of frame have the same
oriented bordism, and the interpolation between their framings is a class of 2-bordisms whose
oriented class is the identification of the oriented bordisms.

## Main results

* `CobordismLow.FramedBordism.IsTurningAngle.oriented_eq`.
* `CobordismLow.FramedBordism.IsTurningAngle.exists_hom`: the class of the interpolation.
* `CobordismLow.FramedBordism.IsTurningAngle.exists_iso`: over arcs it is an isomorphism.
-/

open Set CategoryTheory
open scoped ContDiff

noncomputable section

namespace CobordismLow

namespace FramedBordism

variable {X Y : FramedPoints} {M N : FramedBordism X Y} {ψ : ℝ × Ambient → ℝ}

/-- Every interpolated surface has the orientation of the first bordism. -/
theorem IsTurningAngle.orientation_blendSurface (h : IsTurningAngle M N ψ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hσ' : ∀ s, σ s ∈ Icc (0 : ℝ) 1) :
    (blendSurface h σ hσ hσ').orientation = M.toSurface.orientation := by
  refine FramedSurface.orientation_eq rfl fun q hq ↦ ?_
  have hq' : q ∈ M.toSurface.carrier := hq
  have hpos := h.det_blend_pos (σ q.1) hq'
  have hdet : (Matrix.of (blend M N ψ (σ q.1) q)).det = det2 (blend M N ψ (σ q.1) q) := by
    rw [Matrix.det_fin_two]; rfl
  exact ⟨hq', Matrix.of (blend M N ψ (σ q.1) q), by rw [hdet]; exact hpos.ne', rfl,
    by rw [hdet, detSign_of_pos hpos]⟩

/-- Bordisms of one length with a turning angle between them have one oriented bordism. -/
theorem IsTurningAngle.oriented_eq (h : IsTurningAngle M N ψ) (hL : M.length = N.length) :
    M.oriented = N.oriented := by
  refine Canon.MooreBordism.ext hL (eq_of_cylinder_eq ?_)
  have hone : blendSurface h (fun _ ↦ 1) contDiff_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩) =
      N.toSurface :=
    FramedSurface.eq_of_agreeOn_univ (agreeOn_blendSurface_one h _ _ fun _ _ ↦ rfl)
  rw [M.cylinder_oriented, N.cylinder_oriented]
  exact (h.orientation_blendSurface _ _).symm.trans (congrArg FramedSurface.orientation hone)

/-- The interpolation between the two framings is a class whose oriented class is the
identification of the oriented bordisms. -/
theorem IsTurningAngle.exists_hom (h : IsTurningAngle M N ψ) (hL : M.length = N.length) :
    ∃ x : M ⟶ N, FramedTwoCell.oriented x = eqToHom (h.oriented_eq hL) := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hσI : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let S : FramedTwoBordism M N := blendBordism h hσ hσI
    ⟨0, agreeOn_blendSurface_zero h hσ hσI fun q hq ↦
      Real.smoothTransition.zero_of_nonpos (le_of_lt hq)⟩
    ⟨1, agreeOn_blendSurface_one h hσ hσI fun q hq ↦
      Real.smoothTransition.one_of_one_le (le_of_lt hq)⟩
  exact ⟨FramedTwoCell.mk S,
    FramedTwoCell.oriented_mk_eq_eqToHom _ (h.orientation_blendSurface hσ hσI)⟩

/-- Over arcs the interpolation is an isomorphism. -/
theorem IsTurningAngle.exists_iso (h : IsTurningAngle M N ψ) (hL : M.length = N.length)
    (hM : M.toSurface.ReachesEnds) :
    ∃ e : M ≅ N, FramedTwoCell.oriented e.hom = eqToHom (h.oriented_eq hL) := by
  obtain ⟨x, hx⟩ := h.exists_hom hL
  have := FramedTwoCell.isIso_of_oriented_eq_eqToHom hM x (h.oriented_eq hL) hx
  exact ⟨asIso x, hx⟩

end FramedBordism

end CobordismLow
