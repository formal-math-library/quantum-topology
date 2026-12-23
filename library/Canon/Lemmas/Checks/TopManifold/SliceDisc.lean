/-
Slice discs as the proper submanifolds homeomorphic to a disc, after Friedl–Nagel–Orson–Powell,
Definition 15.1.
-/
import Canon.Lemmas.TopManifold.SliceDiscBasic

/-!
# A slice disc and the set that it bounds

The definition `TopManifold.IsSliceDisc D K` asks for a homeomorphism from the closed disc to `D`
that carries the unit circle onto `K`.  Here the homeomorphism carries no such condition, and `K`
is the boundary of `D`: its boundary as a surface, or its intersection with the boundary of the
ambient manifold.  All three forms agree.

## Main results

* `Checks.TopManifold.isSliceDisc_iff`: a slice disc bounded by `K` is a proper submanifold
  homeomorphic to the disc whose boundary is `K`.
* `Checks.TopManifold.isSliceDisc_iff_inter_boundary`: the same with `K` the intersection with the
  boundary of the ambient manifold.
* `Checks.TopManifold.isTopologicallySlice_iff`: a set is topologically slice exactly if it is the
  boundary of such a submanifold.
-/

open Set Metric TopManifold

namespace Checks.TopManifold

variable {X : Type*} [TopologicalSpace X] {D K : Set X}

/-- `D` is a slice disc bounded by `K` exactly if `D` is a proper submanifold homeomorphic to the
closed disc and `K` is the boundary of the surface `D`. -/
theorem isSliceDisc_iff :
    IsSliceDisc D K ↔ IsProperSubmanifold 4 2 D ∧
      Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D) ∧
        K = Subtype.val '' boundary 2 D := by
  constructor
  · intro h
    exact ⟨h.isProperSubmanifold, ⟨h.2.choose⟩, h.boundary_eq_image_boundary⟩
  · rintro ⟨hD, ⟨e⟩, rfl⟩
    refine ⟨hD, e, ?_⟩
    rw [← image_boundary e, boundary_closedBall, image_image]

/-- `D` is a slice disc bounded by `K` exactly if `D` is a proper submanifold homeomorphic to the
closed disc and `K` is the intersection of `D` with the boundary of the ambient manifold. -/
theorem isSliceDisc_iff_inter_boundary :
    IsSliceDisc D K ↔ IsProperSubmanifold 4 2 D ∧
      Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D) ∧ K = D ∩ boundary 4 X := by
  constructor
  · intro h
    exact ⟨h.isProperSubmanifold, ⟨h.2.choose⟩, h.boundary_eq_inter_boundary⟩
  · rintro ⟨hD, he, rfl⟩
    have h := isSliceDisc_iff.2 ⟨hD, he, rfl⟩
    exact h.boundary_eq_inter_boundary ▸ h

/-- A subset is topologically slice exactly if it is the boundary of a proper submanifold
homeomorphic to the closed disc. -/
theorem isTopologicallySlice_iff :
    IsTopologicallySlice K ↔ ∃ D : Set X, IsProperSubmanifold 4 2 D ∧
      Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D) ∧
        K = Subtype.val '' boundary 2 D :=
  exists_congr fun _ => isSliceDisc_iff

end Checks.TopManifold
