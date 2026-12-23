/-
The differentials of the inclusion of a region which is a bordism.
-/
import Canon.Lemmas.Bordism.OutgoingRegion.Basic
import Canon.Lemmas.Manifold.LevelBicollar.HalfCollar

/-!
# Differentials of inclusions of regions

The inclusion of a region has bijective differentials also on the boundary, where it is the
bicollar after the coordinate of the half line.

## Main results

* `BordismB.IsOutgoingRegion.bijective_mfderiv`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

/-- The inclusion of a region has bijective differentials. -/
theorem IsOutgoingRegion.bijective_mfderiv {m : ℕ} {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    {o : Manifold.Orientation (𝓡∂ (m + 1)) X} {P : Set X} {L : ClosedOrientedManifold m}
    {W : BordismB (ClosedOrientedManifold.empty m) L} {j : W.carrier → X}
    (h : IsOutgoingRegion o P W j) (w : W.carrier) :
    Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j w) := by
  by_cases hw : w ∈ W.outCollar '' {p | p.1.1 0 = 0}
  · obtain ⟨y, rfl⟩ := IsOutgoingRegion.exists_eq_outCollar_zero hw
    obtain ⟨β, hβ, hev⟩ := h.exists_bicollar y
    have h0 : Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 :=
      Manifold.halfLineCoord_mk_of_nonneg le_rfl
    obtain ⟨A, hA, -⟩ :
        (BordismB.halfLine.prod L.orientation).PreservesAt
          (Manifold.lineOrientation.prod L.orientation) (Prod.map Manifold.halfLineCoord id)
          (Manifold.halfLineMk 0, y) :=
      Manifold.Orientation.PreservesAt.prodMap
        (Manifold.preservesAt_halfLineCoord (Manifold.halfLineMk 0))
        (Manifold.Orientation.preservesAt_id L.orientation y)
        (Manifold.hasMFDerivAt_halfLineCoord _).mdifferentiableAt mdifferentiableAt_id
    have hc := W.isLocalDiffeomorph_outCollar (Manifold.halfLineMk 0, y)
    have hcb := (hc.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hβ' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β
        (Prod.map Manifold.halfLineCoord id (Manifold.halfLineMk 0, y)) := by
      simpa [h0] using hβ
    have hβb := (hβ'.mfderivToContinuousLinearEquiv (by simp)).bijective
    have hAb : Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
        (Prod.map Manifold.halfLineCoord id) (Manifold.halfLineMk 0, y)) := by
      have e : ⇑A = mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
          (Prod.map Manifold.halfLineCoord id) (Manifold.halfLineMk 0, y) := funext hA
      exact e ▸ A.bijective
    have hev' : j ∘ W.outCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)]
        β ∘ Prod.map Manifold.halfLineCoord id := hev
    have hd : (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) j
        (W.outCollar (Manifold.halfLineMk 0, y))).comp
          (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) W.outCollar (Manifold.halfLineMk 0, y)) =
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β
          (Prod.map Manifold.halfLineCoord id (Manifold.halfLineMk 0, y))).comp
          (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
            (Prod.map Manifold.halfLineCoord id) (Manifold.halfLineMk 0, y)) := by
      refine ((mfderiv_comp _ (h.contMDiff.mdifferentiable (by simp) _)
        (hc.mdifferentiableAt (by simp))).symm.trans hev'.mfderiv_eq).trans ?_
      exact mfderiv_comp _ (hβ'.mdifferentiableAt (by simp))
        ((Manifold.hasMFDerivAt_halfLineCoord _).mdifferentiableAt.prodMap mdifferentiableAt_id)
    refine (Bijective.of_comp_iff _ hcb).1 ?_
    exact (congrArg Bijective (congrArg DFunLike.coe hd)).mpr (hβb.comp hAb)
  · exact ((h.isLocalDiffeomorphAt w hw).mfderivToContinuousLinearEquiv (by simp)).bijective

end BordismB
