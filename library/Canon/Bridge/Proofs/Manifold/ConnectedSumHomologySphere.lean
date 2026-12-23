/-
Connected sums of closed oriented 3-manifolds and of homology spheres.
-/
import Canon.Bridge.Proofs.Manifold.ConnectedSum
import Canon.Bridge.Proofs.Manifold.ConnectedSumConverse
import Canon.Bridge.Proofs.Manifold.HomologySphereBundled
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.HomologySphere
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Unique

/-!
# Connected sums of integral homology spheres

What the other part of the library proves about connected sums, stated for `Manifold3.IsConnectedSum`.

## Main results

* `Manifold3.IsConnectedSum.isIntegralHomologySphere`: a connected sum of two integral homology
  spheres is one.
* `Manifold3.IsConnectedSum.diffeomorphic`: summands determine the sum up to oriented
  diffeomorphism.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M N P : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
  [IsManifold (𝓡 3) ∞ P]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N}
  {oP : Manifold.Orientation (𝓡 3) P}

/-- A connected sum of two integral homology spheres is one. -/
theorem IsConnectedSum.isIntegralHomologySphere (h : IsConnectedSum oM oN oP)
    (hM : IsIntegralHomologySphere (𝓡 3) M) (hN : IsIntegralHomologySphere (𝓡 3) N) :
    IsIntegralHomologySphere (𝓡 3) P := by
  have hM' := hM.toOther oM
  have hN' := hN.toOther oN
  have := hM'.isClosedManifold.t2Space
  have := hN'.isClosedManifold.t2Space
  have := hM'.connectedSpace
  have := hN'.connectedSpace
  obtain ⟨-, -, i₁, i₂, ψ₁, ψ₂, hs⟩ := h.toOther (m := 2) two_ne_zero
  exact .ofOther (hs.isIntegralHomologySphere hM' hN')

/-- Connected sums of oriented diffeomorphic connected Hausdorff 3-manifolds are oriented
diffeomorphic. -/
theorem IsConnectedSum.diffeomorphic {M' N' P' : Type} [TopologicalSpace M'] [T2Space M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    [TopologicalSpace N'] [T2Space N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
    [IsManifold (𝓡 3) ∞ N'] [TopologicalSpace P'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P']
    [IsManifold (𝓡 3) ∞ P'] [T2Space M] [T2Space N] [ConnectedSpace M] [ConnectedSpace N]
    {oM' : Manifold.Orientation (𝓡 3) M'} {oN' : Manifold.Orientation (𝓡 3) N'}
    {oP' : Manifold.Orientation (𝓡 3) P'}
    (h : IsConnectedSum oM oN oP) (h' : IsConnectedSum oM' oN' oP')
    (hM : oM.Diffeomorphic oM') (hN : oN.Diffeomorphic oN') : oP.Diffeomorphic oP' := by
  obtain ⟨f₁, hf₁⟩ := hM
  obtain ⟨f₂, hf₂⟩ := hN
  have : ConnectedSpace M' := f₁.toEquiv.surjective.connectedSpace f₁.continuous
  have : ConnectedSpace N' := f₂.toEquiv.surjective.connectedSpace f₂.continuous
  obtain ⟨f, hf⟩ := (h.toOther (m := 2) two_ne_zero).exists_diffeomorph (by norm_num)
    (h'.toOther (m := 2) two_ne_zero)
    ((Manifold.Orientation.preserves_toOther_iff oM oM' f₁).2 hf₁)
    ((Manifold.Orientation.preserves_toOther_iff oN oN' f₂).2 hf₂)
  exact ⟨f, (Manifold.Orientation.preserves_toOther_iff oP oP' f).1 hf⟩

end Manifold3
