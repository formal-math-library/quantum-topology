/-
The change of time between the collar profiles of the two parts of the library.
-/
import Canon.Bridge.Proofs.Manifold.IntervalOrientation
import Canon.Lemmas.Bordism.CylinderReparam
import Canon.Lemmas.Skein.VerticalArcParam
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation

/-!
# A change of time of the segment

## Main definitions

* `BordismB.intervalReparam`: a diffeomorphism of the segment that carries the collars of this
  library onto those of the other near the two ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein

noncomputable section

namespace BordismB

/-- A diffeomorphism of the segment, keeping its orientation, that carries the collars of this
library onto those of the other near the two ends. -/
theorem exists_intervalReparam :
    ∃ k : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1,
      Canon.IsOrientationPreserving (Canon.ManifoldOrientation.Icc 0 1)
        (Canon.ManifoldOrientation.Icc 0 1) k ∧
      (∀ t : EuclideanHalfSpace 1, Manifold.halfLineCoord t ≤ 1 / 16 →
        k (projIcc 0 1 zero_le_one (collarProfile (Manifold.halfLineCoord t))) =
          Canon.Manifold.intervalCollar t) ∧
      ∀ t : EuclideanHalfSpace 1, Manifold.halfLineCoord t ≤ 1 / 16 →
        k (projIcc 0 1 zero_le_one (1 - collarProfile (Manifold.halfLineCoord t))) =
          Canon.Manifold.intervalFlip (Canon.Manifold.intervalCollar t) := by
  obtain ⟨β, hβ⟩ := exists_isCylinderReparam
  have hmem : ∀ z : Icc (0 : ℝ) 1, β z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨hβ.nonneg z.2.1, hβ.le_one z.2.2⟩
  have hmem' : ∀ z : Icc (0 : ℝ) 1, invFun β z ∈ Icc (0 : ℝ) 1 := fun z => by
    obtain ⟨u, hu, he⟩ := hβ.exists_eq z.2
    rwa [← he, hβ.invFun_apply]
  have hrange : ∀ z : Icc (0 : ℝ) 1, (z : ℝ) ∈ range β := fun z =>
    let ⟨u, _, he⟩ := hβ.exists_eq z.2
    ⟨u, he⟩
  have hfwd : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun z : Icc (0 : ℝ) 1 => (⟨β z, hmem z⟩ : Icc (0 : ℝ) 1)) :=
    contMDiff_iff_comp_subtypeVal_Icc.2
      ⟨(hβ.contDiff.continuous.comp continuous_subtype_val).subtype_mk _,
        hβ.contDiff.contMDiff.comp contMDiff_subtypeVal_Icc⟩
  have hinv := MonotoneInterpolation.contDiffOn_invFun hβ.contDiff hβ.deriv_pos
  have hbwd : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞
      (fun z : Icc (0 : ℝ) 1 => (⟨invFun β z, hmem' z⟩ : Icc (0 : ℝ) 1)) :=
    contMDiff_iff_comp_subtypeVal_Icc.2
      ⟨(hinv.continuousOn.comp_continuous continuous_subtype_val hrange).subtype_mk _,
        hinv.contMDiffOn.comp_contMDiff contMDiff_subtypeVal_Icc hrange⟩
  let k : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 :=
    { toFun := fun z => ⟨β z, hmem z⟩
      invFun := fun z => ⟨invFun β z, hmem' z⟩
      left_inv := fun z => Subtype.ext (hβ.invFun_apply z)
      right_inv := fun z => Subtype.ext (MonotoneInterpolation.apply_invFun (hrange z))
      contMDiff_toFun := hfwd
      contMDiff_invFun := hbwd }
  refine ⟨k, fun z => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · exact Canon.PreservesOrientationAt.of_comp_left (Canon.isOrientationPreserving_intervalVal _)
      ((Canon.preservesOrientationAt_line_of_deriv_pos (hβ.deriv_pos _)).comp
        (Canon.isOrientationPreserving_intervalVal z)
        (hβ.contDiff.differentiable (by simp) _).mdifferentiableAt
        (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero))
      (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero)
      (k.mdifferentiable (by simp) z)
  all_goals
    have h0 := Manifold.halfLineCoord_nonneg t
    have hp := collarProfile_nonneg h0
    have hq := collarProfile_lt_half h0
    have he : Canon.Manifold.collarProfile (Manifold.halfLineCoord t) = Manifold.halfLineCoord t :=
      Canon.Manifold.collarProfile_of_le ht
  · refine Subtype.ext ?_
    show β ((projIcc 0 1 zero_le_one _ : Icc (0 : ℝ) 1) : ℝ) =
      Canon.Manifold.collarProfile (Manifold.halfLineCoord t)
    rw [projIcc_of_mem zero_le_one ⟨hp, by linarith⟩, hβ.apply_collarProfile h0 (by linarith), he]
  · refine Subtype.ext ?_
    show β ((projIcc 0 1 zero_le_one _ : Icc (0 : ℝ) 1) : ℝ) =
      1 - Canon.Manifold.collarProfile (Manifold.halfLineCoord t)
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩,
      hβ.apply_one_sub_collarProfile h0 (by linarith), he]

/-- The chosen diffeomorphism of the segment between the two profiles. -/
def intervalReparam : Icc (0 : ℝ) 1 ≃ₘ^∞⟮𝓡∂ 1, 𝓡∂ 1⟯ Icc (0 : ℝ) 1 :=
  exists_intervalReparam.choose

/-- It keeps the orientation of the segment. -/
theorem isOrientationPreserving_intervalReparam :
    Canon.IsOrientationPreserving (Canon.ManifoldOrientation.Icc 0 1)
      (Canon.ManifoldOrientation.Icc 0 1) intervalReparam :=
  exists_intervalReparam.choose_spec.1

end BordismB
