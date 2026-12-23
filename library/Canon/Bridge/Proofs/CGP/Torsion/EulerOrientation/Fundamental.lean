/-
Fundamental cycles across an orientation preserving copy.
-/
import Canon.Bridge.Proofs.Kuperberg.UniverseTransport
import Canon.Bridge.Proofs.Manifold.FundamentalCycle
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Fundamental cycles on a copy

A fundamental cycle of the other part of the library on a manifold of the lowest universe is carried by an
orientation preserving diffeomorphism to a fundamental cycle of a manifold of any universe.

## Main results

* `Manifold.IsFundamentalCycle.of_copy`: the carried cycle is a fundamental cycle.
-/

noncomputable section

universe u

open AlgebraicTopology Set Simplicial Opposite
open scoped Manifold ContDiff

namespace Manifold

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- An orientation preserving diffeomorphism carries fundamental cycles to fundamental cycles,
whatever the universe of the target. -/
theorem IsFundamentalCycle.of_copy {oN : Canon.ManifoldOrientation (𝓡 3) N}
    {o : Orientation (𝓡 3) M} (e : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
    (he : Canon.IsOrientationPreserving oN o.toOther e) {c : Canon.singularChains N 3}
    (hc : Canon.IsFundamentalCycle oN c) :
    IsFundamentalCycle o
      (singularChainMapHomeomorph e.toHomeomorph 3 ((otherChainEquiv N 3).symm c)) := by
  let e' : ULift.{0} N ≃ₜ M := Homeomorph.ulift.trans e.toHomeomorph
  let := e'.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 3))
  have := e'.isManifold_pullback (𝓡 3) 1
  have hz : IsFundamentalCycle (Orientation.ofOther oN) ((otherChainEquiv N 3).symm c) :=
    IsFundamentalCycle.ofOther (by simp) (by simpa using hc)
  obtain ⟨hn, hb, hloc⟩ := isFundamentalCycle_iff.1 hz
  let up : C(N, ULift.{0} N) := ⟨ULift.up, continuous_uliftUp⟩
  have hd : ∀ x, HasMFDerivAt (𝓡 3) (𝓡 3) (up : N → ULift.{0} N) x
      (mfderiv (𝓡 3) (𝓡 3) e x) := fun x =>
    hasMFDerivWithinAt_univ.1 ((Homeomorph.hasMFDerivWithinAt_pullback_iff (𝓡 3) (𝓡 3) e').2
      (e.mdifferentiable (by simp) x).hasMFDerivAt.hasMFDerivWithinAt)
  have hp : IsFundamentalCycle (o.pullbackHomeomorph e')
      (singularChainPush 3 up ((otherChainEquiv N 3).symm c)) := by
    refine isFundamentalCycle_iff.2 ⟨hn, ?_, fun x' _ => ?_⟩
    · rw [singularChainBoundary_singularChainPush]
      refine singularChainPush_mem_singularChainsIn _ _ (fun x hx => ?_) hb
      exact absurd hx (by rw [ModelWithCorners.Boundaryless.boundary_eq_empty]; simp)
    · obtain ⟨x⟩ := x'
      refine IsLocalCycleAt.push hn up BoundarylessManifold.isInteriorPoint
        BoundarylessManifold.isInteriorPoint (hd x).mdifferentiableAt ?_
        (fun y hy => congrArg ULift.down hy) (hloc x BoundarylessManifold.isInteriorPoint)
      obtain ⟨A, hA, hAo⟩ := (Canon.preservesOrientation_iff_exists_linearEquiv
        (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)) _ _ _).1 (he x)
      refine ⟨A, fun v => ?_, hAo⟩
      rw [(hd x).mfderiv]
      exact hA v
  convert hp.of_pullback using 1
  simp only [singularChainMapHomeomorph, singularChainPush, Finsupp.lmapDomain_apply,
    ← Finsupp.mapDomain_comp]
  refine Finsupp.mapDomain_congr fun σ _ => ?_
  apply (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋3⦌)).injective
  ext t
  show _ = (TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋3⦌))
    ((TopCat.toSSetObjEquiv (TopCat.of M) (op ⦋3⦌)).symm _) t
  rw [singularSimplexCongr, Equiv.apply_symm_apply]
  rfl

end Manifold
