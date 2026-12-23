import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface

/-!
# Spheres bounding balls in the two parts of the library

A set that bounds a ball in the sense of `Manifold3.BoundsBall` bounds one in the sense of the
other part of the library, and is a 2-sphere.

## Main results

* `Manifold3.BoundsBall.toOther`
* `Manifold3.BoundsBall.nonempty_homeomorph_sphere`
-/

open Set Topology

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A set that bounds a ball bounds one in the sense of the other part of the library. -/
theorem BoundsBall.toOther (h : BoundsBall S) : Canon.BoundsBall S :=
  let ⟨f, hf, _, hS⟩ := h
  ⟨f, hf, hS⟩

/-- A set that bounds a ball is homeomorphic to the 2-sphere. -/
theorem BoundsBall.nonempty_homeomorph_sphere (h : BoundsBall S) :
    Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨f, hf, -, rfl⟩ := h
  let i : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    inclusion Metric.sphere_subset_closedBall
  have hi : IsEmbedding (f ∘ i) := hf.comp (IsEmbedding.inclusion _)
  have hr : range (f ∘ i) =
      f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨i x, mem_sphere_zero_iff_norm.1 x.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
  exact ⟨(hi.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

end Manifold3
