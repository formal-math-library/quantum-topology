import Canon.Bridge.Proofs.Export.Manifold.SurfaceOrientable
import Canon.Lemmas.TopManifold.Closed
import Canon.Lemmas.TopManifold.OrientationTransport
import Mathlib.Topology.Instances.Shrink
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Closed orientable surfaces in the lowest universe

A closed orientable surface of any universe is homeomorphic to one in `Type`, so results proved
there hold for all of them.

## Main results

* `Export.exists_homeomorph_surface_type`: the copy in `Type`, with an orientation.
-/

open Set TopManifold AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Export

/-- An orientation gives generators, locally consistent along open sets, of the interior. -/
theorem nonempty_rOrientation_interior {n : ℕ} {S : Type u} [TopologicalSpace S]
    (o : TopManifold.Orientation n S) :
    Nonempty (ROrientation ℤ n ↥(TopManifold.manifoldInterior n S)) := by
  refine ⟨⟨o.toFun, fun x => ?_⟩⟩
  obtain ⟨e, hx, ht, r, hr, μB, -, hμ⟩ := o.locally_consistent x
  refine ⟨e.symm '' Metric.ball (e x) r,
    e.symm.isOpen_image_of_subset_source Metric.isOpen_ball (by simp [ht]),
    ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, μB, fun y hy => ?_, hμ⟩
  rw [hμ y hy]
  exact (o.toFun y).span_eq_top

/-- A closed orientable surface of any universe is homeomorphic to a closed orientable surface in
`Type`. -/
theorem exists_homeomorph_surface_type {S : Type u} [TopologicalSpace S]
    (hS : TopManifold.IsClosedManifold 2 S) (ho : Nonempty (TopManifold.Orientation 2 S)) :
    ∃ (T : Type) (_ : TopologicalSpace T), Nonempty (S ≃ₜ T) ∧
      TopManifold.IsClosedManifold 2 T ∧ Nonempty (TopManifold.Orientation 2 T) := by
  have := hS.compactSpace
  have := hS.t2Space
  have := hS.secondCountableTopology
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_embedding_l_infty S
  have : Small.{0} S := small_of_injective hf.injective
  let T := Shrink.{0} S
  let e : S ≃ₜ T := Shrink.homeomorph S
  have hT : TopManifold.IsClosedManifold 2 T := hS.of_homeomorph e
  refine ⟨T, inferInstance, ⟨e⟩, hT, ?_⟩
  have hint : TopManifold.manifoldInterior 2 S = univ := by
    refine eq_univ_of_forall fun x _ => ?_
    rw [TopManifold.boundary_eq_empty_of_forall_exists_chart hS.exists_chart]
    exact notMem_empty x
  obtain ⟨μ⟩ := ho
  obtain ⟨ρ⟩ := nonempty_rOrientation_interior μ
  obtain ⟨ρT⟩ := ROrientation.nonempty_of_homeomorph
    (((Homeomorph.setCongr hint).trans (Homeomorph.Set.univ S)).trans e) ρ
  have hT' := hT.toOther
  have := hT'.t2Space
  have := hT'.compactSpace
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface hT'.interior_eq_univ
  let := cs
  have := hcs
  have : IsManifold (𝓡 2) 1 T := IsManifold.of_le (n := ∞) (by simp)
  have h : Manifold.IsOrientableB (𝓡 2) T :=
    Manifold.isOrientableB_iff_nonempty_rOrientation.2 (by
      rw [finrank_euclideanSpace_fin]
      exact ⟨ρT⟩)
  rwa [Manifold.isOrientableB_iff_nonempty_orientation, finrank_euclideanSpace_fin] at h

end Export

end
