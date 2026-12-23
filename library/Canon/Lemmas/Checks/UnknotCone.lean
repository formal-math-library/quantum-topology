/-
The cone on an unknot in the 4-ball, after Friedl–Nagel–Orson–Powell, Proposition 2.9.
-/
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Topology.RadialExtension
import Canon.Lemmas.TopManifold.SliceDiscBasic

/-!
# The cone on an unknot is locally flat

The cone on the standard unknot of the `3`-sphere is a flat disc of the `4`-ball.  By the Alexander
trick a homeomorphism of the sphere extends to the ball along the rays, so the cone on every knot
that a homeomorphism of the sphere carries to the standard unknot is a proper submanifold, and a
slice disc of that knot.

## Main definitions

* `Checks.cone K`: the cone on a subset of the `3`-sphere.

## Main results

* `Checks.isSliceDisc_cone`: the cone on an unknot is a slice disc.
-/

open Set Metric Homeomorph

namespace Checks

/-- The cone on a subset `K` of the `3`-sphere: the points `r · q` of the `4`-ball with `q` in `K`
and `0 ≤ r ≤ 1`. -/
def cone (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {p | ∃ q ∈ K, ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
    (p : EuclideanSpace ℝ (Fin 4)) = r • (q : EuclideanSpace ℝ (Fin 4))}

/-- The radial extension of a homeomorphism of the sphere is linear along the rays. -/
theorem radialExtension_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1) (q : sphere (0 : E) 1) {r : ℝ} (hr : 0 ≤ r) :
    radialExtension f (r • (q : E)) = r • (f q : E) := by
  have hn : ‖r • (q : E)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  change radialFun f _ = _
  rcases hr.eq_or_lt with rfl | h0
  · rw [zero_smul, zero_smul, radialFun_zero]
  · have hx : r • (q : E) ≠ 0 := fun h => h0.ne' (by rw [← hn, h, norm_zero])
    have hu : unitDir (r • (q : E)) hx = q := Subtype.ext (by
      change ‖r • (q : E)‖⁻¹ • r • (q : E) = q
      rw [hn, smul_smul, inv_mul_cancel₀ h0.ne', one_smul])
    rw [radialFun, dif_neg hx, hu, hn]

/-- The extension of a homeomorphism of the sphere carries cones to cones. -/
theorem image_cone (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    radialExtensionClosedBall f '' cone K = cone (f '' K) := by
  ext p
  constructor
  · rintro ⟨p, ⟨q, hq, r, h0, h1, hp⟩, rfl⟩
    refine ⟨f q, mem_image_of_mem f hq, r, h0, h1, ?_⟩
    rw [coe_radialExtensionClosedBall, hp, radialExtension_smul f q h0]
  · rintro ⟨_, ⟨q, hq, rfl⟩, r, h0, h1, hp⟩
    have hr : r • (q : EuclideanSpace ℝ (Fin 4)) ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_eq_abs,
        abs_of_nonneg h0]
      exact h1
    refine ⟨⟨_, hr⟩, ⟨q, hq, r, h0, h1, rfl⟩, Subtype.ext ?_⟩
    rw [coe_radialExtensionClosedBall, hp, radialExtension_smul f q h0]

/-- **The cone on an unknot is locally flat.**  If a homeomorphism of the `3`-sphere carries the
standard unknot onto `K`, the cone on `K` is a slice disc of `K` in the `4`-ball. -/
theorem isSliceDisc_cone {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Knot.CoarseEquivalent Knot.sphereUnknot K) :
    TopManifold.IsSliceDisc (cone K) {p | ∃ q ∈ K, (q : EuclideanSpace ℝ (Fin 4)) = p} := by
  obtain ⟨f, rfl⟩ := h
  have h := TopManifold.isSliceDisc_flatDisc.image_homeomorph (radialExtensionClosedBall f)
  convert h using 1
  · rw [← TopManifold.cone_greatCircle_eq, ← image_cone]
    refine congrArg _ (Set.ext fun p => ?_)
    constructor
    · rintro ⟨q, hq, r, h0, h1, hp⟩
      exact ⟨q, ⟨norm_eq_of_mem_sphere q, hq⟩, r, h0, h1, hp⟩
    · rintro ⟨q, ⟨hq1, hq⟩, r, h0, h1, hp⟩
      exact ⟨⟨q, mem_sphere_zero_iff_norm.2 hq1⟩, hq, r, h0, h1, hp⟩
  · ext p
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hp⟩
      refine ⟨⟨q, sphere_subset_closedBall q.2⟩, ⟨hq.1, hq.2, norm_eq_of_mem_sphere q⟩,
        Subtype.ext ?_⟩
      rw [coe_radialExtensionClosedBall, ← hp]
      exact radialExtension_of_mem_sphere f q
    · rintro ⟨q, ⟨h2, h3, h1⟩, rfl⟩
      refine ⟨f ⟨q, mem_sphere_zero_iff_norm.2 h1⟩, mem_image_of_mem f ⟨h2, h3⟩, ?_⟩
      rw [coe_radialExtensionClosedBall]
      exact (radialExtension_of_mem_sphere f ⟨q, mem_sphere_zero_iff_norm.2 h1⟩).symm

end Checks
