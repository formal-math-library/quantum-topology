/-
The depth of an irreducible polyhedron of space is polynomial in its simplices.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Bridge.Proofs.Manifold3.Irreducible
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.Nested
import Canon.Diagram.MoveBound.Proofs.Tower.Depth.StageBound
import Canon.Lemmas.LowDimensionalTopology.Tower.InnerComplex
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible.Transport
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# The depth of a polyhedron

A chain of cuts in an irreducible polyhedron of space is pushed into the interior, where spheres
bound balls, and made smooth.  A mesh of polynomial size around its first stage bounds its length.

## Main results

* `LowDimensionalTopology.Tower.IsPolyhedronWith.hasDepthLE`

This file contains auxiliary lemmas only.
-/

open Set TopologicalSpace
open Canon Canon.Chartwise
open scoped Manifold

noncomputable section

namespace LowDimensionalTopology.Tower

/-- In the interior of an irreducible manifold of space spheres bound balls. -/
theorem spheresBoundBalls_interior {M : Set (EuclideanSpace ℝ (Fin 3))} (hM : IsClosed M)
    (hm : TopManifold.IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M) :
    SpheresBoundBalls (interior M) := by
  refine spheresBoundBalls_of_isIrreducible (standardOrientation 3)
    ⟨interior M, isOpen_interior⟩ ?_
  have hval : Subtype.val '' manifoldInterior 3 M = interior M := by
    rw [← self_sdiff_frontier, ← Canon.image_manifoldBoundary_eq_frontier
      finrank_euclideanSpace_fin hM, ← hm.boundary_eq_other, ← hm.compl_boundary_eq_other]
    simp [image_compl_eq_range_sdiff_image (Subtype.val_injective (p := (· ∈ M)))]
  exact (hirr.toOther hm).isIrreducible_manifoldInterior.of_homeomorph
    ((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr hval))

/-- **The depth of an irreducible polyhedral manifold.** -/
theorem IsPolyhedronWith.hasDepthLE {t : ℕ} {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hM : IsPolyhedronWith t M) (hm : TopManifold.IsTopologicalManifold 3 M)
    (hirr : Manifold3.IsIrreducible M) : HasDepthLE M ((100 * (t + 2)) ^ 16) := by
  intro Y g n hc
  obtain ⟨Z, g₁, hZ, hZM⟩ := exists_tameChain hM.isCompact subset_rfl
    (fun f hf hfM _ => ⟨f, hf, hfM, fun _ _ => rfl⟩) hc
  have hZ' : IsTameChain (interior M) Z g₁ n := { hZ with
    discsRetreat := fun j hj f hf hfM hfZ => hZ.discsRetreat j hj f hf
      (fun z hz => interior_subset (hfM hz)) hfZ }
  obtain ⟨K, hK, hcard, hZK, hKM, hholes⟩ :=
    hM.exists_complex_inside (hZ.isCompact 0 n.zero_le) hZM
  obtain ⟨h, g₂, hst, hh⟩ := hZ'.exists_stageChain isOpen_interior
    (interior_subset.trans hKM) hZK
  have hn := stageChain_length_le (φ := id) isOpen_interior
    (spheresBoundBalls_interior hM.isClosed hm hirr) (isMesh_id hK) (by rwa [image_id])
    (by simpa only [image_id] using hholes) hst (by rwa [image_id])
  rw [← ncard_eq_toFinset_card _ hK] at hn
  refine hn.trans ?_
  have h₁ : 0 < (100 * (t + 2)) ^ 12 := Nat.pow_pos (by omega)
  calc 10 * K.faces.ncard + 1 ≤ 11 * 4 ^ 12 * (100 * (t + 2)) ^ 12 := by
        have h₂ := hcard.trans ((Nat.pow_le_pow_left
          (show 384 * t + 2 ≤ 4 * (100 * (t + 2)) by omega) 12).trans (mul_pow 4 _ 12).le)
        have : 0 < 4 ^ 12 * (100 * (t + 2)) ^ 12 := Nat.mul_pos (by norm_num) h₁
        rw [mul_assoc]
        omega
    _ ≤ (100 * (t + 2)) ^ 4 * (100 * (t + 2)) ^ 12 := Nat.mul_le_mul_right _
        (le_trans (by norm_num)
          (Nat.pow_le_pow_left (show 200 ≤ 100 * (t + 2) by omega) 4))
    _ = (100 * (t + 2)) ^ 16 := (pow_add _ 4 12).symm

end LowDimensionalTopology.Tower
