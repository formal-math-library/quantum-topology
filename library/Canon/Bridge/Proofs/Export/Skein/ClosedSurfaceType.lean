/-
A closed oriented smooth surface in any universe has a genus.
-/
import Canon.Bridge.Proofs.Export.Manifold.SurfaceClassification
import Canon.Lemmas.Surface.PuncturedBorderedType

/-!
# The genus of a closed oriented surface

A compact connected oriented surface charted over the plane is homeomorphic to a standard
surface: it is first moved to the lowest universe, where the older classification applies.

## Main results

* `Export.exists_isOfType_of_compactSpace`
-/

open scoped Manifold ContDiff

noncomputable section

namespace Export

/-- A closed connected oriented smooth surface is a surface of some genus `g`. -/
theorem exists_isOfType_of_compactSpace {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ConnectedSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
    [IsManifold (𝓡 2) ∞ S] (o : Manifold.Orientation (𝓡 2) S) :
    ∃ g, Surface.IsOfType S g 0 0 := by
  have : Small.{0} S := Manifold.small_of_compactSpace_chartedSpace (EuclideanSpace ℝ (Fin 2)) S
  let ψ : Shrink.{0} S ≃ₜ S := (Shrink.homeomorph S).symm
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (Shrink.{0} S) := ψ.chartedSpacePullback
  have : IsManifold (𝓡 2) ∞ (Shrink.{0} S) := ψ.isManifold_pullback (𝓡 2) ∞
  let d : Shrink.{0} S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S := ψ.diffeomorphPullback (𝓡 2) ∞
  let o₀ : Manifold.Orientation (𝓡 2) (Shrink.{0} S) :=
    o.comap d (d.contMDiff.of_le (mod_cast le_top))
      fun x => (d.isLocalDiffeomorph x).bijective_mfderiv (by simp)
  have : CompactSpace (Shrink.{0} S) := ψ.symm.compactSpace
  have : T2Space (Shrink.{0} S) := ψ.symm.t2Space
  have : ConnectedSpace (Shrink.{0} S) :=
    ψ.symm.surjective.connectedSpace ψ.symm.continuous
  let C : Canon.ClosedOrientedManifold 2 := { carrier := Shrink.{0} S, orientation := o₀.toOther }
  obtain ⟨g, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface C
  obtain ⟨k⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  exact ⟨g, Surface.isOfType_of_homeomorph_standard (ψ.symm.trans (e.toHomeomorph.trans k))⟩

end Export
