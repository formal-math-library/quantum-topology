/-
The copy of a closed oriented 3-manifold in the lowest universe.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Lemmas.Manifold.HomeomorphPullback
import Canon.Lemmas.Manifold.HomeomorphPullbackDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Manifold.SmallCompact
import Canon.Other.Proofs.Manifold.Oriented
import Mathlib.Topology.Instances.Shrink

/-!
# The small copy of a closed manifold

A compact manifold is small, so a closed oriented 3-manifold is diffeomorphic, preserving
orientations, to one in the lowest universe.

* `CGP.exists_smallModel`: the copy.
-/

open scoped Manifold ContDiff

noncomputable section

namespace CGP

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **A closed oriented 3-manifold has a copy in the lowest universe.** -/
theorem exists_smallModel [T2Space M] [CompactSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (X : Canon.ClosedOrientedManifold 3) (e : X.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M),
      Canon.IsOrientationPreserving X.orientation o.toOther e := by
  have : Small.{0} M :=
    Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 3)) M
  let ψ : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (Shrink.{0} M) := ψ.chartedSpacePullback
  have : IsManifold (𝓡 3) ∞ (Shrink.{0} M) := ψ.isManifold_pullback (𝓡 3) ∞
  let d : Shrink.{0} M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := ψ.diffeomorphPullback (𝓡 3) ∞
  let o₀ : Manifold.Orientation (𝓡 3) (Shrink.{0} M) :=
    o.comap d (d.contMDiff.of_le (mod_cast le_top))
      fun x => (d.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have : CompactSpace (Shrink.{0} M) := ψ.symm.compactSpace
  have : T2Space (Shrink.{0} M) := ψ.symm.t2Space
  exact ⟨{ carrier := Shrink.{0} M, orientation := o₀.toOther }, d,
    (Manifold.Orientation.preserves_toOther_iff o₀ o d).2
      (Manifold.Orientation.preserves_comap o _ _ _)⟩

end CGP
