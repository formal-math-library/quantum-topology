/-
Polyhedral discs and spheres of space as lists of triangles.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.DiscStraighten
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.DiscTriangles
import Canon.Lemmas.LowDimensionalTopology.Tower.PolyhedralComplex

/-!
# Polyhedral cells of space and their triangles

A polyhedron of size `t` that is a closed disc is a disc of at most `(128 t + 4) ^ 12` triangles
whose boundary edges fill the rim, so it straightens to a triangle.  A polyhedron whose frontier is
a sphere has as frontier a closed connected surface of Euler characteristic two with as many
triangles.

## Main results

* `LowDimensionalTopology.Tower.IsPolyhedronWith.exists_discTriangles`: **the triangles of a disc**.
* `LowDimensionalTopology.Tower.IsPolyhedronWith.exists_isStraightened_disc`: **the straightening**.
* `LowDimensionalTopology.Tower.IsPolyhedronWith.exists_frontierTriangles`: **the triangles of a sphere**.
-/

open Set Metric Topology Canon Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower.IsPolyhedronWith

variable {t : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}

/-- A polyhedron of space is a complex of boundedly many simplices, some of which fill the
frontier. -/
theorem exists_complex (hX : IsPolyhedronWith t X) :
    ∃ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))), T.card ≤ (128 * t + 4) ^ 12 ∧
      (∀ s ∈ T, s.Nonempty ∧ AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3)) ∧
        ∀ u ⊆ s, u.Nonempty → u ∈ T) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (u : Set _) ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) ∧
      X = ⋃ s ∈ T, convexHull ℝ (s : Set _) ∧
      ∀ x ∈ frontier X, ∃ s ∈ T,
        convexHull ℝ (s : Set _) ⊆ frontier X ∧ x ∈ convexHull ℝ (s : Set _) := by
  obtain ⟨T, hcard, hT, hint, hun, hfr⟩ := hX.exists_complex_affine
    (hasPiecesOn_affine (AffineMap.const ℝ (EuclideanSpace ℝ (Fin 3)) (0 : ℝ)) _)
    continuous_const.continuousOn
  exact ⟨T, hcard.trans (le_of_eq (by simp)),
    fun s hs => ⟨(hT s hs).1, (hT s hs).2.2.1, (hT s hs).2.2.2.1⟩, hint, hun, hfr⟩

/-- **The triangles of a polyhedral disc**, with the boundary edges on the rim. -/
theorem exists_discTriangles (hX : IsPolyhedronWith t X)
    (e : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))), T.card ≤ (128 * t + 4) ^ 12 ∧ IsDisc T ∧
      (∀ s ∈ T, AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3))) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (u : Set _) ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) ∧
      ⋃ s ∈ T, convexHull ℝ (s : Set _) = X ∧
      ⋃ d ∈ boundary T, convexHull ℝ (d : Set _) =
        Subtype.val '' {x | ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1} := by
  obtain ⟨T, hcard, hT, hint, hun, -⟩ := hX.exists_complex
  obtain ⟨T', hT', hD, hU, hb⟩ :=
    Tower.exists_discTriangles hT hint ((Homeomorph.setCongr hun.symm).trans e)
  refine ⟨T', (Finset.card_le_card hT').trans hcard, hD, fun s hs => (hT s (hT' hs)).2.1,
    fun s hs u hu => hint s (hT' hs) u (hT' hu), hU.trans hun.symm, hb.trans ?_⟩
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨⟨y, hy⟩, hy1, rfl⟩
  · exact ⟨⟨y, hun.symm.subset hy⟩, hy1, rfl⟩
  · exact ⟨⟨y, hun.subset hy⟩, hy1, rfl⟩

/-- **The straightening of a polyhedral disc** onto a triangle, rim to boundary. -/
theorem exists_isStraightened_disc (hX : IsPolyhedronWith t X)
    (e : X ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    ∃ b : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ),
      IsStraightened (3 ^ (23 * 16 ^ (128 * t + 4) ^ 12)) b X
        (Subtype.val '' {x | ‖(e x : EuclideanSpace ℝ (Fin 2))‖ = 1}) := by
  obtain ⟨T, hcard, hD, hind, hint, hU, hb⟩ := hX.exists_discTriangles e
  obtain ⟨b, h⟩ := Tower.exists_isStraightened_disc hD (g := id) hind fun s hs u hu => by
    simpa using hint s hs u hu
  simp only [image_id, hU, hb, finrank_euclideanSpace_fin] at h
  exact ⟨b, h.mono (Nat.pow_le_pow_right three_pos
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hcard)))⟩

/-- **The triangles of a polyhedral sphere** that bounds a polyhedron. -/
theorem exists_frontierTriangles (hX : IsPolyhedronWith t X)
    (e : frontier X ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ T : Finset (Finset (EuclideanSpace ℝ (Fin 3))), T.card ≤ (128 * t + 4) ^ 12 ∧
      (∀ s ∈ T, AffineIndependent ℝ ((↑) : s → EuclideanSpace ℝ (Fin 3))) ∧
      (∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set _) ∩ convexHull ℝ (u : Set _) ⊆
        convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin 3))) ∩ u)) ∧
      IsSurface T ∧ boundary T = ∅ ∧ IsConnected T ∧ eulerChar T = 2 ∧
      ⋃ s ∈ T, convexHull ℝ (s : Set _) = frontier X := by
  classical
  obtain ⟨T, hcard, hT, hint, -, hfr⟩ := hX.exists_complex
  set S := T.filter fun s : Finset (EuclideanSpace ℝ (Fin 3)) =>
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin 3))) ⊆ frontier X
  have hun : ⋃ s ∈ S, convexHull ℝ (s : Set _) = frontier X :=
    subset_antisymm (iUnion₂_subset fun s hs => (Finset.mem_filter.1 hs).2) fun x hx =>
      let ⟨s, hs, hsX, hxs⟩ := hfr x hx
      mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨hs, hsX⟩, hxs⟩
  have hST : S ⊆ T := Finset.filter_subset _ _
  obtain ⟨T', hT', hsurf, hb, hc, hχ, -, hU⟩ := exists_sphereTriangles (T := S)
    (fun s hs => ⟨(hT s (hST hs)).1, (hT s (hST hs)).2.1, fun u hu hu0 => Finset.mem_filter.2
      ⟨(hT s (hST hs)).2.2 u hu hu0,
        (convexHull_mono (Finset.coe_subset.2 hu)).trans (Finset.mem_filter.1 hs).2⟩⟩)
    (fun s hs u hu => hint s (hST hs) u (hST hu)) ((Homeomorph.setCongr hun).trans e)
  exact ⟨T', (Finset.card_le_card (hT'.trans hST)).trans hcard,
    fun s hs => (hT s (hST (hT' hs))).2.1, fun s hs u hu => hint s (hST (hT' hs)) u (hST (hT' hu)),
    hsurf, hb, hc, hχ, hU.trans hun⟩

end LowDimensionalTopology.Tower.IsPolyhedronWith
