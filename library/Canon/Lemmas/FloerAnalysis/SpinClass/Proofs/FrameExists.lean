/-
Smooth frames of closed connected oriented three-manifolds.
-/
import Canon.Bridge.Proofs.Manifold.Parallelisable
import Canon.Lemmas.Manifold.StandardFraming.Smoothing

/-!
# Frames

A closed connected oriented three-manifold has a smooth frame of its tangent bundle.

## Main results

* `FloerAnalysis.SpinClass.exists_isLocalFrameOn`
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FloerAnalysis.SpinClass

/-- **Frames exist.** -/
theorem exists_isLocalFrameOn {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ := by
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace N.carrier := ‹ConnectedSpace M›
  obtain ⟨A, hA, hc⟩ := N.exists_coframe
  obtain ⟨σ, hσ, -⟩ := Manifold.exists_smooth_positive_frame o A hA hc
  let b : ∀ x : M, Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x) := fun x =>
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (σ x)
  have hb : ∀ i x, b x i = σ x (EuclideanSpace.basisFun (Fin 3) ℝ i) := fun i x => by simp [b]
  refine ⟨fun i x => b x i, ⟨fun {x} _ => (b x).linearIndependent,
    fun {x} _ => (b x).span_eq.ge, fun i => ?_⟩⟩
  simp only [hb]
  exact (hσ _).contMDiffOn

end FloerAnalysis.SpinClass
