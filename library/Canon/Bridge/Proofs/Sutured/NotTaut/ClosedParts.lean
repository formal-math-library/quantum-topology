/-
Closed surfaces in a manifold without sphere components.
-/
import Canon.Bridge.Proofs.Surface.CompressedComponent
import Canon.Lemmas.Surface.SphereType
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# Closed surfaces without sphere components

A two-sided surface in the interior of a compact oriented three-manifold consists of finitely
many closed orientable surfaces, so its Euler characteristic is not positive if none is a sphere.

## Main results

* `Canon.IsSmoothTwoSidedSurface.exists_hasEulerChar_nonpos`: the bound.
-/

noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff

namespace Canon.IsSmoothTwoSidedSurface

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- A part of a surface that is closed and open in it contains the components that it meets. -/
theorem connectedComponentIn_eq_of_part {S U : Set M} (hU : U ⊆ S) (hUc : IsClosed U)
    (hUo : ∃ O, IsOpen O ∧ U = S ∩ O) {y : M} (hy : y ∈ U) :
    connectedComponentIn S y = connectedComponentIn U y := by
  obtain ⟨O, hO, hUO⟩ := hUo
  have hKU : connectedComponentIn S y ⊆ U := by
    intro z hz
    by_contra hzU
    obtain ⟨w, hw, hwU, hwn⟩ := (isPreconnected_connectedComponentIn (F := S)
      (x := y)) O Uᶜ hO hUc.isOpen_compl (fun w hw => (em (w ∈ U)).imp
        (fun h => (hUO ▸ h : w ∈ S ∩ O).2) id)
      ⟨y, mem_connectedComponentIn (hU hy), (hUO ▸ hy : y ∈ S ∩ O).2⟩
      ⟨z, hz, hzU⟩
    exact hwn (hUO ▸ ⟨connectedComponentIn_subset _ _ hw, hwU⟩)
  exact (isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn (hU hy)) hKU).antisymm (connectedComponentIn_mono y hU)

/-- **A part away from the boundary without spheres.**  Such a part of a surface has an Euler
characteristic, not positive. -/
theorem exists_hasEulerChar_nonpos (o : Manifold.Orientation (𝓡∂ 3) M) {S U : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hU : U ⊆ S) (hUc : IsClosed U)
    (hUo : ∃ O, IsOpen O ∧ U = S ∩ O) (hUb : Disjoint U ((𝓡∂ 3).boundary M))
    (hsphere : ∀ y ∈ U, ¬ Nonempty (connectedComponentIn S y ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ∃ χ, HasEulerChar U χ ∧ χ ≤ 0 := by
  have hcomp := fun y hy => connectedComponentIn_eq_of_part hU hUc hUo (y := y) hy
  have hUs : IsSmoothTwoSidedSurface U := by
    refine hS.of_isClosed hU hUc ?_
    obtain ⟨O, hO, hUO⟩ := hUo
    rw [hUO, sdiff_self_inter]
    exact hS.1.sdiff hO
  have hfin : (range (connectedComponent : U → Set U)).Finite := by
    refine Finite.of_finite_image (f := fun A : Set U => Subtype.val '' A) ?_
      (fun A _ B _ h => Subtype.val_injective.image_injective h)
    refine hUs.finite_components.subset ?_
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, x.2, connectedComponentIn_eq_image x.2⟩
  obtain ⟨χ, hχ, hle⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) fun x => by
    obtain ⟨g, n, hT⟩ := (hS.component (x : M)).exists_isOfType o
      (isConnected_connectedComponentIn_iff.2 (hU x.2))
    obtain rfl : n = 0 := by
      rw [← hT.topManifold_boundary_eq_empty_iff, hT.topManifold_boundary_eq_setOf_not_isPlanarAt]
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have h := ((hS.component (x : M)).mem_boundary_iff z).1
        (show z ∈ manifoldBoundary 2 _ from hz)
      rw [manifoldBoundary_eq_boundary] at h
      exact disjoint_left.1 hUb (connectedComponentIn_subset _ _ ((hcomp x x.2).le z.2)) h
    have hg : 0 < g := Nat.pos_of_ne_zero fun h0 => hsphere x x.2 (by
      subst h0
      exact hT.nonempty_homeomorph_sphere)
    exact ⟨_, hT.hasEulerChar.of_homeomorph ((Homeomorph.setCongr ((hcomp x x.2).trans
      (connectedComponentIn_eq_image x.2))).trans
        (IsEmbedding.subtypeVal.homeomorphImage _).symm), by push_cast; omega⟩
  exact ⟨χ, hχ, hle.trans_eq Finset.sum_const_zero⟩

end Canon.IsSmoothTwoSidedSurface

end
