import Canon.Bridge.Proofs.Spin.Rokhlin
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Manifold.FundamentalCycleHalfSpace
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SpinFilling
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SignatureReduction

/-!
# Connected spin null-bordisms

The connected spin filling of a connected spin three-manifold, carried from the other part of the library to
spin structures on frame bundles and to the spin boundary relation.

## Main results

* `Export.exists_isBoundaryOf_connected`: a connected spin null-bordism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- A connected closed oriented three-manifold with a spin structure is, by a smooth map, the spin
boundary and the oriented boundary of a compact connected four-manifold with a spin structure. -/
theorem exists_isBoundaryOf_connected {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) (p₀ : Manifold.OrientedFrameBundle oM)
    (σ : Manifold.SpinStructureB oM p₀) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : ConnectedSpace W) (_ : ChartedSpace (EuclideanHalfSpace 4) W)
      (_ : IsManifold (𝓡∂ 4) ∞ W) (oW : Manifold.Orientation (𝓡∂ 4) W) (j : M → W)
      (F : C(Manifold.OrientedFrameBundle oM, Manifold.OrientedFrameBundle oW))
      (τ : Manifold.SpinStructureB oW (F p₀)),
      ContMDiff (𝓡 3) (𝓡∂ 4) ∞ j ∧ oM.IsBoundary j oW ∧ σ.IsBoundaryOf j F τ := by
  let B : BordismB.ClosedOrientedManifold 3 := ⟨M, oM⟩
  let N := B.toOther
  have : ConnectedSpace N.carrier := ‹ConnectedSpace M›
  obtain ⟨V, _, τ, hτ⟩ := N.exists_spinFilling
    (Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl σ)
  obtain ⟨z, hz⟩ := V.exists_isFundamentalCycle_filling
  obtain ⟨k, hk⟩ := Manifold.exists_isSignature_of_isFundamentalCycle (k := 1)
    (Manifold.IsFundamentalCycle.ofOther
      (o := Manifold.Orientation.ofOther V.orientation) (by simp) hz)
  have h : Manifold3.IsRokhlinInvariant
      ((Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl).symm
        (Manifold.SpinStructureB.otherEquiv p₀ Canon.Bordism.finrank_three le_rfl σ))
      (k : ZMod 16) :=
    Manifold3.isRokhlinInvariant_of_isSpinExtension (M := N) p₀ hτ
      ((V.isSignature_one_iff k).1 hk)
  rw [Equiv.symm_apply_apply] at h
  obtain ⟨W, _, _, _, _, oW, j, F, τW, _, _, _, hj, hb, -, -⟩ := h
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, oW, j, F, τW, hj, hb.isBoundary, hb⟩

end Export
