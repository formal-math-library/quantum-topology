/-
Positive frames on images of the round sphere.
-/
import Canon.DefectTQFT.FRS.GluingCobordism
import Canon.Lemmas.DefectTQFT.FRS.RoundSphere
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Positive frames through the radial projection

## Main results

* `DefectTQFT.FRS.isPositiveFrame_comp_ofSpace`: an orientation preserving map of the round sphere
  carries positive tangent pairs of space to positive frames.
-/

open RibbonGraphB Set Module
open DefectTQFT.RoundSphere
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FRS

/-- An orientation preserving map of the round sphere, read through the radial projection, carries
two vectors which are positive with their point to a positive frame. -/
theorem isPositiveFrame_comp_ofSpace {S : BordismB.ClosedOrientedManifold 2}
    {g : S2 → S.carrier} {q v w : ℝ × ℝ × ℝ} (hq : 0 < sqLength q)
    (hg : (BordismB.ClosedOrientedManifold.sphere 2).orientation.PreservesAt S.orientation g
      (ofSpace q))
    (hgd : MDifferentiableAt (𝓡 2) (𝓡 2) g (ofSpace q)) (h : 0 < det3 q v w) :
    IsPositiveFrame S.orientation (g (ofSpace q))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) q v,
        mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) (g ∘ ofSpace) q w] := by
  obtain ⟨hn, b, hb, hbo⟩ := positive_basis_ofSpace hq h
  obtain ⟨A, hA, hAo⟩ := hg
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 2) ofSpace q :=
    (contMDiffAt_ofSpace hq).mdifferentiableAt (by simp)
  refine ⟨hn, b.map A, fun l => ?_, ?_⟩
  · rw [Basis.map_apply, hb, hA]
    generalize Fin.cast hn l = j
    fin_cases j <;> exact (mfderiv_comp_apply q hgd hd _).symm
  · rw [Basis.orientation_map, hbo]
    exact (DFunLike.congr_fun (_root_.Orientation.reindex_refl ℝ _) _).symm.trans hAo

end DefectTQFT.FRS

end
