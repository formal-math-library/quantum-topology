/-
The half turn which exchanges the poles of the sphere.
-/
import Canon.Bordism.DiffeoCategory
import Canon.Lemmas.Bordism.MarkedSphere

/-!
# The half turn which exchanges the poles of the sphere

The half turn of the sphere which exchanges the poles is joined to the identity by the rotations
about its axis.  With any direction at the north pole and its image at the south pole it carries the
sphere marked at its poles onto itself.

## Main results

* `Checks.SpherePoleSwap.exists_rotation`: the rotations which join the half turn to the identity.
* `Checks.SpherePoleSwap.isMarkedDiffeo`: the half turn carries the marks over.
-/

open BordismB BordismB.ClosedOrientedManifold BordismB.MarkedSurface
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace Checks.SpherePoleSwap

/-- The rotations about the axis of the half turn which exchanges the poles join it to the
identity. -/
theorem exists_rotation :
    ∃ F : ℝ → OrientedDiffeo (.sphere 2) (.sphere 2),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
          (fun p : ℝ × (ClosedOrientedManifold.sphere 2).carrier => (F p.1).toFun p.2) ∧
        F 0 = ⟨Manifold.spherePoleSwap, Manifold.preserves_spherePoleSwap⟩ ∧
          F 1 = (manCategory 2).id (.sphere 2) := by
  let R : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    (Surface.coordCycle.trans (Surface.rotAxis (Real.pi * (1 - t)))).trans Surface.coordCycle.symm
  have hR : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => R p.1 p.2 :=
    Surface.coordCycle.symm.contDiff.comp (Surface.contDiff_rotAxis.comp
      (contDiff_fst.prodMk (Surface.coordCycle.contDiff.comp contDiff_snd)))
  have hdet : ∀ t, 0 < LinearMap.det ((R t).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3)) := fun t =>
    (Surface.det_rotAxis_pos (Real.pi * (1 - t))).trans_eq (LinearMap.det_conj
      ((Surface.rotAxis (Real.pi * (1 - t))).toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 3)) Surface.coordCycle.symm.toLinearEquiv).symm
  refine ⟨fun t => ⟨⟨Manifold.sphereEquiv (R t),
    (Manifold.contMDiff_sphereEquiv (n := 2) (R t)).of_le (by simp),
    (Manifold.contMDiff_sphereEquiv (n := 2) (R t).symm).of_le (by simp)⟩,
    (Manifold.preserves_sphereEquiv_iff 2 (R t)).2 (hdet t)⟩, ?_, ?_, ?_⟩
  · exact (hR.comp_contMDiff (contMDiff_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 2)).comp contMDiff_snd))).codRestrict_sphere fun q => by simp
  · refine OrientedDiffeo.ext fun x => Subtype.ext ?_
    show R 0 x.1 = Surface.poleSwap x.1
    simp [R, Surface.poleSwap]
  · refine OrientedDiffeo.ext fun x => Subtype.ext ?_
    show R 1 x.1 = x.1
    ext i
    fin_cases i <;> simp [R, Surface.rotAxis_apply]

/-- The half turn which exchanges the poles is an involution, so its differentials at the two poles
are inverse to each other. -/
theorem poleSwapDeriv_poleSwapDeriv (v : EuclideanSpace ℝ (Fin 2)) :
    poleSwapDeriv sphereSouth (poleSwapDeriv sphereNorth v) = v := by
  let N : Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1 := sphereNorth
  have h := mfderiv_comp_apply (I := 𝓡 2) (I' := 𝓡 2) (I'' := 𝓡 2) (x := N)
    (Manifold.spherePoleSwap.mdifferentiable (by simp) _)
    (Manifold.spherePoleSwap.mdifferentiable (by simp) N) v
  have hid : Manifold.spherePoleSwap ∘ Manifold.spherePoleSwap = id :=
    funext fun x => Subtype.ext (Surface.poleSwap_poleSwap x.1)
  have hN : Manifold.spherePoleSwap N = sphereSouth := spherePoleSwap_sphereNorth
  rw [hid, mfderiv_id, hN] at h
  exact h.symm

/-- The half turn which exchanges the poles carries the sphere marked at its poles onto itself, with
the direction of `v` at the north pole and its image at the south pole. -/
theorem isMarkedDiffeo {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    Morphism.IsMarkedDiffeo (twoPointSphere hv (poleSwapDeriv_ne_zero sphereNorth hv))
      (twoPointSphere hv (poleSwapDeriv_ne_zero sphereNorth hv)) Manifold.spherePoleSwap :=
  (poleSwapDeriv_poleSwapDeriv v).rec (motive := fun u _ => ∀ hu : u ≠ 0, Morphism.IsMarkedDiffeo
      (twoPointSphere hv (poleSwapDeriv_ne_zero sphereNorth hv))
      (twoPointSphere hu (poleSwapDeriv_ne_zero sphereNorth hv)) Manifold.spherePoleSwap)
    (fun _ => (sphereHalfTurn hv (poleSwapDeriv_ne_zero sphereNorth hv)).2) hv

end Checks.SpherePoleSwap
