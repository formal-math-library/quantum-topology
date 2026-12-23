/-
The exterior of a grid diagram as a triangulated manifold.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Count
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Join
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Manifold
import Mathlib.Data.Fin.VecNotation

/-!
# The exterior of a grid diagram as a triangulated manifold

Given that the join of the two cycles is a three-sphere, the exterior of a grid diagram is an
oriented three-manifold with boundary whose boundary triangles are those over the arcs.  It has at
most seventy-two tetrahedra for each of the `n ^ 2` tetrahedra of the join.

## Main results

* `LowDimensionalTopology.GridJoin.isPseudoManifold_exterior`, `isBoundaryTriangle_exterior_iff`,
  `exists_isOrientation_exterior`, `numTetrahedra_exterior_le`.

This file contains auxiliary lemmas only.
-/

open Canon Finset

namespace LowDimensionalTopology.GridJoin

variable {n : ℕ} [NeZero n] (G : Grid.Diagram n)

/-- Non-empty subsets of faces of the join are faces. -/
theorem joinFaces_down :
    ∀ σ ∈ joinFaces n, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ joinFaces n := fun σ hσ τ hτ hne => by
  obtain ⟨-, s, k, h⟩ := mem_joinFaces.1 hσ
  exact mem_joinFaces.2 ⟨hne, s, k, hτ.trans h⟩

/-- The exterior is a three-manifold with boundary. -/
theorem isTopologicalManifoldWithBoundary_exterior
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n)) :
    IsTopologicalManifoldWithBoundary 3
      (geometricRealization (halvedComplex (joinFaces n) (arcFaces G))) :=
  isTopologicalManifoldWithBoundary_halved (fun _ h => (mem_joinFaces.1 h).1) joinFaces_down
    (arcFaces_subset G) (fun _ hσ _ => arcFaces_down hσ) e

/-- The tetrahedra of the exterior form a pseudo-manifold. -/
theorem isPseudoManifold_exterior
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n)) :
    (exterior G).tetraComplex.IsPseudoManifold :=
  (exterior G).isPseudoManifold_tetraComplex (isTopologicalManifoldWithBoundary_exterior G e)

/-- The exterior is polyhedral, so each of its faces lies in a tetrahedron. -/
theorem isPLManifoldSet_exterior
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n)) :
    IsPLManifoldSet 3 (exterior G).geometricComplex.space :=
  (exterior G).isPLManifoldSet_geometricComplex (isTopologicalManifoldWithBoundary_exterior G e)

/-- The boundary of the exterior lies over the arcs. -/
theorem mem_plBoundary_exterior
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    {x : Fin (exterior G).numVertices → ℝ} :
    x ∈ plBoundary 3 (exterior G).geometricComplex.space ↔
      x ∈ geometricRealization (exterior G).complex ∧
        ∀ v, x v ≠ 0 → (vertexPair G v).1.Nonempty := by
  simp only [nonempty_iff_ne_empty]
  exact mem_plBoundary_halved (fun _ h => (mem_joinFaces.1 h).1) joinFaces_down (arcFaces_subset G)
    (fun _ hσ _ => arcFaces_down hσ) e

/-- The boundary triangles are those over the arcs. -/
theorem isBoundaryTriangle_exterior_iff
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n))
    {F : Finset (Fin (exterior G).numVertices)} :
    (exterior G).tetraComplex.IsBoundaryTriangle F ↔
      F ∈ (exterior G).tetraComplex.triangles ∧ ∀ v ∈ F, (vertexPair G v).1.Nonempty := by
  simp only [nonempty_iff_ne_empty]
  exact isBoundaryTriangle_halved_iff (fun _ h => (mem_joinFaces.1 h).1) joinFaces_down
    (arcFaces_subset G) (fun _ hσ _ => arcFaces_down hσ) e

/-- The exterior is oriented. -/
theorem exists_isOrientation_exterior
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ faceSpace (joinFaces n)) :
    ∃ ε, (exterior G).tetraComplex.IsOrientation ε :=
  exists_isOrientation_halved (fun _ h => (mem_joinFaces.1 h).1) joinFaces_down (arcFaces_subset G)
    (fun _ hσ _ => arcFaces_down hσ) e

/-- **The exterior has at most `72 n ^ 2` tetrahedra.** -/
theorem numTetrahedra_exterior_le : (exterior G).numTetrahedra ≤ 72 * n ^ 2 := by
  have h := card_tets_halved_le (J := joinFaces n) (L := arcFaces G)
    (fun p : Fin n × Fin n => ![.inl p.1, .inl (p.1 + 1), .inr p.2, .inr (p.2 + 1)])
    (fun _ h => (mem_joinFaces.1 h).1)
    (fun σ hσ => by
      obtain ⟨-, s, k, h⟩ := mem_joinFaces.1 hσ
      refine ⟨(s, k), h.trans fun x hx => ?_⟩
      simp only [gapFace, slabFace, mem_union, Finset.mem_image, mem_insert, mem_singleton] at hx
      rcases hx with ⟨a, rfl | rfl, rfl⟩ | ⟨a, rfl | rfl, rfl⟩
      · exact mem_image.2 ⟨0, mem_univ _, rfl⟩
      · exact mem_image.2 ⟨1, mem_univ _, rfl⟩
      · exact mem_image.2 ⟨2, mem_univ _, rfl⟩
      · exact mem_image.2 ⟨3, mem_univ _, rfl⟩)
    (fun a ha => by
      obtain ⟨-, s, r, -, h⟩ := mem_arcFaces.1 ha
      exact (card_le_card h).trans card_le_two)
  exact le_of_le_of_eq h (by simp [sq])

end LowDimensionalTopology.GridJoin
