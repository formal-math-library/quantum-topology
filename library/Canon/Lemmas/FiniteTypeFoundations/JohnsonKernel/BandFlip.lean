/-
A band with a height that is at most zero on the boundary of the surface.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Bordism.CircleWeight
import Canon.Lemmas.Bordism.Interval
import Canon.Lemmas.FiniteTypeFoundations.MoritaDecomposition.TwistPaths
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Lemmas.Surface.AnnulusDualMap
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The flip of a band

The flip `(z, t) ↦ (z⁻¹, 1 - t)` of the annulus commutes with its twist.  So a band with a height
on a surface with connected boundary may be turned so that the height is at most `0` there, and a
twist of the band stays the same twist.

## Main results

* `FiniteTypeFoundations.BandTwist.twist_bandFlip`: the twist commutes with the flip;
* `FiniteTypeFoundations.BandTwist.exists_height_nonpos_boundary`: the turned band.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.BandTwist

/-- The flip of the annulus, exchanging the two ends. -/
def bandFlip : (Circle × Icc (0 : ℝ) 1) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 1), (𝓡 1).prod (𝓡∂ 1)⟯
    (Circle × Icc (0 : ℝ) 1) :=
  Manifold.prodCongrDiffeomorph BordismB.circleConjugation BordismB.intervalFlip

/-- The flip in coordinates. -/
theorem bandFlip_apply (p : Circle × Icc (0 : ℝ) 1) :
    bandFlip p = (p.1⁻¹, unitInterval.symm p.2) := rfl

/-- The flip commutes with the twist. -/
theorem twist_bandFlip (p : Circle × Icc (0 : ℝ) 1) :
    Surface.AnnulusTwist.twist 1 (bandFlip p) = bandFlip (Surface.AnnulusTwist.twist 1 p) := by
  have h : Surface.AnnulusTwist.profile (1 - (p.2 : ℝ)) =
      1 - Surface.AnnulusTwist.profile p.2 := by
    rw [Surface.AnnulusTwist.profile, Surface.AnnulusTwist.profile,
      ← Real.smoothTransition_one_sub]
    ring_nf
  rw [bandFlip_apply, bandFlip_apply, Surface.AnnulusTwist.twist_apply,
    Surface.AnnulusTwist.twist_apply]
  refine Prod.ext ?_ rfl
  simp only [unitInterval.coe_symm_eq, h, mul_inv_rev, mul_one]
  rw [mul_sub, mul_one, Circle.exp_sub, Circle.exp_two_pi, one_div, mul_comm]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A band with a height can be turned so that the height is at most `0` on a connected
boundary; a twist of the band is the twist of the turned band. -/
theorem exists_height_nonpos_boundary {b : Circle × Icc (0 : ℝ) 1 → S} {h : S → ℝ}
    (hb : IsHeight b h) (hsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b)
    (hbij : ∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) b p))
    (hS : _root_.IsPreconnected ((𝓡∂ 2).boundary S)) (f : S → S)
    (hfb : ∀ p, f (b p) = b (Surface.AnnulusTwist.twist 1 p))
    (hfo : ∀ x, x ∉ range b → f x = x) :
    ∃ (b' : Circle × Icc (0 : ℝ) 1 → S) (h' : S → ℝ), IsHeight b' h' ∧
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ b' ∧
      (∀ p, Function.Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) b' p)) ∧
      (∀ x ∈ (𝓡∂ 2).boundary S, h' x ≤ 0) ∧
      (∀ p, f (b' p) = b' (Surface.AnnulusTwist.twist 1 p)) ∧
      ∀ x, x ∉ range b' → f x = x := by
  -- the boundary is on one side
  have hends : ∀ x ∈ (𝓡∂ 2).boundary S, h x ∉ Ioo (0 : ℝ) 1 := by
    intro x hx hh
    obtain ⟨p, rfl⟩ := hb.mem_range x (Ioo_subset_Icc_self hh)
    rw [hb.apply_band] at hh
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hx
      ((hsm.mdifferentiable (by simp) p).isInteriorPoint_of_surjective_mfderiv (hbij p).2
        (Surface.AnnulusExtension.isInteriorPoint_annulus hh.1 hh.2))
  by_cases hlow : ∀ x ∈ (𝓡∂ 2).boundary S, h x ≤ 0
  · exact ⟨b, h, hb, hsm, hbij, hlow, hfb, hfo⟩
  push Not at hlow
  obtain ⟨x₁, hx₁, hpos⟩ := hlow
  have hhigh : ∀ x ∈ (𝓡∂ 2).boundary S, 1 ≤ h x := by
    intro x hx
    by_contra hlt
    have hx₁' : 1 ≤ h x₁ := not_lt.1 fun h1 => hends x₁ hx₁ ⟨hpos, h1⟩
    have hx' : h x ≤ 0 := not_lt.1 fun h0 => hends x hx ⟨h0, not_le.1 hlt⟩
    obtain ⟨y, hy, hyh⟩ := (hS.image h hb.continuous.continuousOn).Icc_subset
      (mem_image_of_mem h hx) (mem_image_of_mem h hx₁)
      (show (1 / 2 : ℝ) ∈ Icc (h x) (h x₁) from ⟨by linarith, by linarith⟩)
    exact hends y hy (by rw [hyh]; norm_num)
  have hr : range (b ∘ bandFlip) = range b :=
    bandFlip.toEquiv.surjective.range_comp b
  refine ⟨b ∘ bandFlip, fun x => 1 - h x,
    ⟨hb.isEmbedding.comp bandFlip.toHomeomorph.isEmbedding, continuous_const.sub hb.continuous,
      fun p => ?_, fun x hx => ?_⟩,
    hsm.comp bandFlip.contMDiff, fun p => ?_, fun x hx => ?_, fun p => ?_, fun x hx => ?_⟩
  · simp [hb.apply_band, bandFlip_apply]
  · rw [hr]
    exact hb.mem_range x ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rw [mfderiv_comp p (hsm.mdifferentiable (by simp) _)
      (bandFlip.mdifferentiable (by simp) _)]
    exact (hbij _).comp (bandFlip.mfderivToContinuousLinearEquiv (by simp) p).bijective
  · linarith [hhigh x hx]
  · simp only [Function.comp_apply]
    rw [hfb, twist_bandFlip]
  · exact hfo x (hr ▸ hx)

end FiniteTypeFoundations.BandTwist
