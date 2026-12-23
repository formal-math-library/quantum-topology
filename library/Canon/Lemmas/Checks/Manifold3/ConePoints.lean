/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.ThreeManifold.CollapsedIdealTriangulation

/-!
# The cone points of a collapsed three-manifold

Rubinstein, Segerman and Tillmann cone each boundary component of a three-manifold to a point, with
one cone point for each component. In the library's collapsed space the cone points correspond to
the components in this way, and no point off the boundary is touched.

## Main results

* `Checks.ConePoints.existsUnique_equiv`: the bijection of the boundary components with the cone
  points.
* `Checks.ConePoints.injOn_compl`: the other points are kept apart.
-/

namespace Checks.ConePoints

open scoped Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

open Classical in
/-- The subset of `M` that is collapsed to the image of a point. -/
noncomputable def fibre (x : M) : Set M :=
  if x ∈ (𝓡∂ 3).boundary M then connectedComponentIn ((𝓡∂ 3).boundary M) x else {x}

/-- Points with the same image have the same fibre. -/
theorem fibre_eq {x y : M} (h : (Quot.mk _ x : BoundaryCollapse M) = Quot.mk _ y) :
    fibre x = fibre y := by
  refine congrArg (Quot.lift fibre fun a b hab => ?_) h
  have hb := connectedComponentIn_subset _ _ hab.2
  rw [fibre, fibre, if_pos hab.1, if_pos hb, connectedComponentIn_eq hab.2]

/-- Points off the boundary are identified with no other point. -/
theorem injOn_compl {x y : M} (hx : x ∉ (𝓡∂ 3).boundary M)
    (h : (Quot.mk _ x : BoundaryCollapse M) = Quot.mk _ y) : x = y := by
  have h := fibre_eq h
  rw [fibre, if_neg hx, fibre] at h
  split_ifs at h
  · exact absurd (connectedComponentIn_subset _ _ (h ▸ Set.mem_singleton x)) hx
  · exact Set.singleton_eq_singleton_iff.1 h

/-- **There is one cone point for each boundary component.** -/
theorem existsUnique_equiv :
    ∃! e : ConnectedComponents ((𝓡∂ 3).boundary M) ≃ BoundaryCollapse.conePoints M,
      ∀ x : (𝓡∂ 3).boundary M, (e x : BoundaryCollapse M) = Quot.mk _ (x : M) := by
  have key (x y : (𝓡∂ 3).boundary M) : connectedComponent x = connectedComponent y ↔
      (Quot.mk _ (x : M) : BoundaryCollapse M) = Quot.mk _ (y : M) := by
    constructor
    · intro h
      refine Quot.sound ⟨x.2, ?_⟩
      rw [connectedComponentIn_eq_image x.2]
      exact ⟨y, h ▸ mem_connectedComponent, rfl⟩
    · intro h
      have h := fibre_eq h
      rw [fibre, fibre, if_pos x.2, if_pos y.2, connectedComponentIn_eq_image x.2,
        connectedComponentIn_eq_image y.2] at h
      exact Subtype.val_injective.image_injective h
  let f : ConnectedComponents ((𝓡∂ 3).boundary M) → BoundaryCollapse.conePoints M :=
    Quotient.lift (fun x => ⟨Quot.mk _ (x : M), x, x.2, rfl⟩)
      fun x y h => Subtype.ext ((key x y).1 h)
  have hf : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨_, x, hx, rfl⟩ => ⟨(⟨x, hx⟩ : (𝓡∂ 3).boundary M), rfl⟩⟩
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
    exact ConnectedComponents.coe_eq_coe.2 ((key x y).2 (congrArg Subtype.val h))
  refine ⟨Equiv.ofBijective f hf, fun x => rfl, fun e he => Equiv.ext fun a => ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  exact Subtype.ext (he x)

end Checks.ConePoints
