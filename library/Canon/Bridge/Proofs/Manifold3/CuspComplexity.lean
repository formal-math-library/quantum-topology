/-
The rim circles of a surface and the complexity relative to a part of the boundary.
-/
import Canon.Bridge.Proofs.Manifold3.CutSurfaceComplexity
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Basic

/-!
# The complexity relative to a cusp part

A surface in a manifold with a marked part `P` of the boundary is measured by its complexity and,
last, by the number of its rim circles that are not inside `P`: sliding a rim circle into `P` is
progress.

## Main definitions

* `NormalSurfaces.Haken.Hierarchy.rims`
* `NormalSurfaces.Haken.Hierarchy.rimsOutside`
* `NormalSurfaces.Haken.Hierarchy.cuspComplexity`

## Main results

* `NormalSurfaces.Haken.Hierarchy.ncard_rims`
* `NormalSurfaces.Haken.Hierarchy.rims_connectedComponentIn`

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken.Hierarchy

open Canon

variable {M : Type} [TopologicalSpace M]

/-- The components of the meeting of a surface with the boundary. -/
def rims (S : Set M) : Set (Set M) :=
  connectedComponentIn (S ∩ manifoldBoundary 3 M) '' (S ∩ manifoldBoundary 3 M)

/-- The number of rim circles that are not inside a part of the boundary. -/
def rimsOutside (P S : Set M) : ℕ :=
  {R ∈ rims S | ¬ R ⊆ P}.ncard

/-- The complexity, refined by the number of rim circles outside a part of the boundary. -/
def cuspComplexity (P S : Set M) : (ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex (surfaceComplexity S, rimsOutside P S)

/-- A rim circle is not empty and lies in the surface and the boundary. -/
theorem rims_spec {S R : Set M} (h : R ∈ rims S) :
    R.Nonempty ∧ IsPreconnected R ∧ R ⊆ S ∩ manifoldBoundary 3 M := by
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ _⟩

/-- Two rim circles with a common point are equal. -/
theorem rims_eq {S R R' : Set M} (h : R ∈ rims S) (h' : R' ∈ rims S) {z : M} (hz : z ∈ R)
    (hz' : z ∈ R') : R = R' := by
  obtain ⟨x, -, rfl⟩ := h
  obtain ⟨y, -, rfl⟩ := h'
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- A point of the meeting of a surface with the boundary is on a rim circle. -/
theorem exists_mem_rims {S : Set M} {z : M} (hz : z ∈ S ∩ manifoldBoundary 3 M) :
    ∃ R ∈ rims S, z ∈ R :=
  ⟨_, ⟨z, hz, rfl⟩, mem_connectedComponentIn hz⟩

/-- The complexity relative to a part of the boundary refines the complexity. -/
theorem surfaceComplexity_le_of_cuspComplexity_le {P S U : Set M}
    (h : cuspComplexity P S ≤ cuspComplexity P U) : surfaceComplexity S ≤ surfaceComplexity U := by
  rcases Prod.Lex.le_iff.1 h with h | ⟨h, -⟩
  exacts [le_of_lt h, h.le]

/-- The rim circles of a component are those that lie in it. -/
theorem rims_connectedComponentIn (T : Set M) (x : M) :
    rims (connectedComponentIn T x) = {R ∈ rims T | R ⊆ connectedComponentIn T x} := by
  set C := connectedComponentIn T x
  have hsub : C ∩ manifoldBoundary 3 M ⊆ T ∩ manifoldBoundary 3 M :=
    inter_subset_inter_left _ (connectedComponentIn_subset _ _)
  have hin : ∀ y ∈ C ∩ manifoldBoundary 3 M,
      connectedComponentIn (T ∩ manifoldBoundary 3 M) y ⊆ C := fun y hy => by
    rw [show C = connectedComponentIn T y from connectedComponentIn_eq hy.1]
    exact connectedComponentIn_mono _ inter_subset_left
  have heq : ∀ y ∈ C ∩ manifoldBoundary 3 M, connectedComponentIn (C ∩ manifoldBoundary 3 M) y =
      connectedComponentIn (T ∩ manifoldBoundary 3 M) y := fun y hy =>
    Subset.antisymm (connectedComponentIn_mono _ hsub)
      (isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn (hsub hy))
        (subset_inter (hin y hy) ((connectedComponentIn_subset _ _).trans inter_subset_right)))
  ext R
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [heq y hy]
    exact ⟨⟨y, hsub hy, rfl⟩, hin y hy⟩
  · rintro ⟨hR, hRC⟩
    obtain ⟨y, hy, rfl⟩ := hR
    have hyC : y ∈ C ∩ manifoldBoundary 3 M := ⟨hRC (mem_connectedComponentIn hy), hy.2⟩
    exact ⟨y, hyC, heq y hyC⟩

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- A surface of type `(g, b)` has `b` rim circles. -/
theorem ncard_rims {S : Set M} (hS : IsSmoothTwoSidedSurface S) {g b : ℕ}
    (h : IsSurfaceOfType g b S) : (rims S).ncard = b := by
  set K : Set M := S ∩ manifoldBoundary 3 M
  let e : manifoldBoundary 2 S ≃ₜ K :=
    { toFun := fun y => ⟨(y.1 : M), y.1.2, (hS.mem_boundary_iff _).1 y.2⟩
      invFun := fun z => ⟨⟨z, z.2.1⟩, (hS.mem_boundary_iff _).2 z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨σ⟩ := h.boundaryComponents
  have hcard : Nat.card (ConnectedComponents K) = b := by
    rw [← natCard_connectedComponents_congr e, Nat.card_congr σ, Nat.card_fin]
  let F : ConnectedComponents K → Set M := fun c =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
  have hF : Injective F :=
    Subtype.val_injective.image_injective.comp
      (ConnectedComponents.surjective_coe.preimage_injective.comp singleton_injective)
  have hrange : range F = rims S := by
    ext R
    constructor
    · rintro ⟨c, rfl⟩
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe c
      exact ⟨z, z.2, by
        simp [F, connectedComponents_preimage_singleton, connectedComponentIn_eq_image z.2, K]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨ConnectedComponents.mk ⟨z, hz⟩, by
        simp [F, connectedComponents_preimage_singleton, connectedComponentIn_eq_image hz, K]⟩
  rw [← hrange, ncard_range_of_injective hF, hcard]

end NormalSurfaces.Haken.Hierarchy

end
