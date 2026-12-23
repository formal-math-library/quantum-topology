/-
Orientations carried along isotopies of a three-manifold.
-/
import Canon.DefectTQFT.Proofs.RTDefect.RealisedOrientation.Isotopic

/-!
# Orientation after an isotopy that moves the boundary

If a diffeomorphism after an isotopy of the identity, which may move the boundary, preserves the
orientation at one interior point, then the diffeomorphism itself preserves it somewhere in the
component of that point.

## Main results

* `FieldTheoryResults.RTDefect.exists_preservesAt_of_isotopy`.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FieldTheoryResults.RTDefect

variable {M N : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {o : Manifold.Orientation (𝓡∂ 3) M} {o' : Manifold.Orientation (𝓡∂ 3) N}

/-- If `d` after the end of an isotopy `F` of the identity preserves orientation at the interior
point `y`, then `d` preserves it at a point of the component of `y`. -/
theorem exists_preservesAt_of_isotopy (d : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ N) (F : I → M ≃ₜ M)
    (hF : Continuous fun p : I × M => F p.1 p.2) (hF0 : ∀ x, F 0 x = x) {y : M}
    (hy : (𝓡∂ 3).IsInteriorPoint y)
    (hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) (d ∘ F 1) y) (ho : o.PreservesAt o' (d ∘ F 1) y) :
    ∃ z ∈ connectedComponent y, o.PreservesAt o' d z := by
  refine ⟨F 1 y, (isPreconnected_range (hF.comp (Continuous.prodMk_left y))).subset_connectedComponent
    ⟨0, hF0 y⟩ ⟨1, rfl⟩, ?_⟩
  have hint : ∀ s z, (𝓡∂ 3).IsInteriorPoint z → (𝓡∂ 3).IsInteriorPoint (F s z) := fun s z hz =>
    ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint z).1 hz
        ((Manifold3.mem_boundary_iff_of_homeomorph (F s) z).1 h)
  have hend : o.HomeomorphPreserves o (F 1) :=
    Surface.homeomorphPreserves_of_isotopy hF (Homeomorph.ext hF0) hint 1
  -- the orientation of the target for which `d` preserves
  let p : Manifold.Orientation (𝓡∂ 3) N := o.comap d.symm (d.symm.contMDiff.of_le (by simp))
    fun w => (d.symm.mfderivToContinuousLinearEquiv (by simp) w).bijective
  have hp : ∀ w, o.PreservesAt p d w := fun w => by
    have h := Manifold.Orientation.PreservesAt.of_comp_right
      (Manifold.Orientation.preserves_comap _ _ _ _ _ : p.PreservesAt o d.symm (d w))
      (show p.PreservesAt p (d ∘ d.symm) (d w) from (p.preservesAt_id (d w)).congr_of_eventuallyEq
        (Eventually.of_forall fun v => (d.apply_symm_apply v).symm))
      (d.mdifferentiable (by simp) _) (d.symm.mdifferentiable (by simp) _)
    rwa [d.symm_apply_apply] at h
  have hh : o.HomeomorphPreserves p ((F 1).trans d.toHomeomorph) :=
    hend.trans_of_isInteriorPoint (Manifold.Orientation.homeomorphPreserves_of_forall_preservesAt
      (fun z _ => d.mdifferentiable (by simp) z) fun z _ => hp z) fun z hz => hint 1 z hz
  obtain ⟨B, hB, hBo⟩ := ho
  obtain ⟨B₁, hB₁, hBo₁⟩ : o.PreservesAt p (d ∘ F 1) y :=
    BordismPresentation.ModularFunctor.preservesAt_of_homeomorphPreserves hh hy hd
      fun u v huv => B.injective ((hB u).trans (huv.trans (hB v).symm))
  rw [show B₁ = B from LinearEquiv.ext fun v => (hB₁ v).trans (hB v).symm] at hBo₁
  obtain ⟨A, hA, hAo⟩ := hp (F 1 y)
  exact ⟨A, hA, hAo.trans (hBo₁.symm.trans hBo)⟩

end FieldTheoryResults.RTDefect

end
