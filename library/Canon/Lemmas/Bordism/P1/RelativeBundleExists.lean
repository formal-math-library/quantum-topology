/-
The complexified tangent bundle of a four-manifold descends when its boundary is collapsed by a
p₁-structure.
-/
import Canon.Lemmas.Bordism.P1.CollarFrames
import Canon.Lemmas.Bordism.P1.RelativeNumber
import Canon.Lemmas.ComparisonTheorems.FramingNumber.ComplexCollapse

/-!
# Existence of the collapsed complexified tangent bundle

Let `W` be a compact oriented four-manifold with boundary `M`.  By every p₁-structure on `M` the
complexified tangent bundle of `W` descends to a complex vector bundle over `W/M`.

## Main result

* `BordismB.nonempty_collapsedComplexTangentBundle`.
-/

open Bundle Manifold Module Set
open ComparisonTheorems.FramingNumber (Complexified)
open scoped ContDiff Topology

namespace BordismB

attribute [local instance] ComparisonTheorems.FramingNumber.ringHomIsometric_algebraMap
  ComparisonTheorems.FramingNumber.finiteDimensional_complexified

/-- **The complexified tangent bundle descends.**  When the boundary `M` of `W` is collapsed, the
complexified tangent bundle of `W` descends by the outward normal and a p₁-structure on `M` to a
complex vector bundle of rank four. -/
theorem nonempty_collapsedComplexTangentBundle {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (W : Bounding (𝓡 3) M o) (α : P1Lift o 0) :
    Nonempty (CollapsedComplexTangentBundle W α) := by
  have hα : Continuous fun q : Unit × TangentBundle (𝓡 3) M => α.toFun q.2.proj (0, q.2.2) :=
    α.continuous_toFun.comp (continuous_const.prodMk continuous_snd)
  have hc : ∀ v : EuclideanSpace ℂ (Fin 4), Continuous fun p => (⟨W.collar p,
      ((WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).trans (collarInverse W α p)) v⟩ :
        TotalSpace (Complexified BoundingModel) fun x : W.carrier =>
          Complexified (TangentSpace boundingCorners x)) := fun v =>
    continuous_iff_continuousAt.2 fun p => continuousAt_collarInverse W (β := fun _ : Unit => α) hα
      (s := fun _ => ()) (p := id) continuousAt_const continuousAt_id continuousAt_const
  obtain ⟨Y, φ, ψ, hφ, hψ⟩ := ComparisonTheorems.FramingNumber.exists_collapsed_complexified
    (ComparisonTheorems.FramingNumber.isClosed_boundary W)
    ComparisonTheorems.FramingNumber.finrank_boundingModel
    (W.isLocalDiffeomorph_collar.isLocalHomeomorph.isOpenEmbedding_of_injective W.injective_collar)
    (W.boundary_eq.le.trans (image_subset_range _ _)) _ hc
  refine ⟨⟨Y, φ, hφ, (WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).symm.trans ψ, fun p w => ?_⟩⟩
  rw [← collarInverse_collarValue W α]
  exact hψ _ (ComparisonTheorems.FramingNumber.collar_zero_mem_boundary W p)
    ((WithLp.linearEquiv 2 ℂ (Fin 4 → ℂ)).symm (collarValue W α (halfLineMk 0, p) w))

end BordismB
