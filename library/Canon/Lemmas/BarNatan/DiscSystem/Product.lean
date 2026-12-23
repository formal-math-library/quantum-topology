/-
Submanifold charts of products with a manifold with boundary.
-/
import Canon.Lemmas.TopManifold.ProdSlice

/-!
# Products of locally flat sets with manifolds with boundary

## Main results

* `TopManifold.HasFlatChartAt.univ_prod`: the product of a locally flat set with a manifold with
  boundary is locally flat and meets the boundary at right angles.
-/

open Set Topology

namespace TopManifold

variable {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]

/-- A vector with `m` further coordinates put before its own. -/
theorem euclideanAppend_mem_coordPlane_add {m n k : ℕ} (a : EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin n)) :
    euclideanAppend m n (a, b) ∈ coordPlane (m + n) (m + k) ↔ b ∈ coordPlane n k := by
  constructor
  · intro h j hj
    have := h (Fin.natAdd m j) (by simpa using hj)
    rwa [euclideanAppend_apply, Fin.append_right] at this
  · intro h i
    rw [euclideanAppend_apply]
    refine Fin.addCases (fun i hi => ?_) (fun j hj => ?_) i
    · have := i.2
      simp at hi
      omega
    · rw [Fin.append_right]
      exact h j (by simpa using hj)

/-- The product of a locally flat set with a manifold with boundary is locally flat and meets the
boundary at right angles. -/
theorem HasFlatChartAt.univ_prod {m n k : ℕ} [NeZero m] [NeZero (m + n)] {S : Set X} {x : X}
    (h : HasFlatChartAt n k S x) (ψ : OpenPartialHomeomorph Y (EuclideanHalfSpace m)) {y : Y}
    (hy : y ∈ ψ.source) (hy0 : (ψ y).1 0 = 0) :
    HasBoundaryChartAt (m + n) (m + k) (univ ×ˢ S : Set (Y × X)) (y, x) := by
  obtain ⟨Φ, hx, hΦ⟩ := h
  refine ⟨Nat.add_pos_left (Nat.pos_of_ne_zero (NeZero.ne m)) k,
    (ψ.prod Φ).trans (halfSpaceAppend m n).toOpenPartialHomeomorph, ?_, ?_,
    image_source_inter_eq_of_mem_iff _ _ _ fun p hp => ?_⟩
  · simp [hy, hx]
  · change (halfSpaceAppend m n (ψ y, Φ x)).1 0 = 0
    rw [halfSpaceAppend_val, euclideanAppend_apply_zero]
    exact hy0
  · have hp' : p.2 ∈ Φ.source := by
      simp at hp
      exact hp.2
    change p ∈ univ ×ˢ S ↔ (halfSpaceAppend m n (ψ p.1, Φ p.2)).1 ∈ coordPlane (m + n) (m + k)
    rw [halfSpaceAppend_val, euclideanAppend_mem_coordPlane_add,
      ← mem_iff_of_image_source_inter_eq Φ hΦ hp']
    simp

end TopManifold
