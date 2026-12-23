/-
The disc of a compressible list in space.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ScarComponents
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.StageDrop
import Canon.Manifold3.Hierarchy.Proofs.WitnessTest.PieceTorsion

/-!
# The disc of a compressible list in space

An irreducible list in space is orientable and has no involutions in its groups, so when discs do
not retreat into its boundary it has a bounded essential disc off given scars.

## Main results

* `LowDimensionalTopology.Tower.isOrientableManifold_of_isEmbedding`: manifolds in space are orientable.
* `LowDimensionalTopology.Tower.exists_disc_of_compressible`: **the disc**.
-/

open Set Function Topology
open Canon Manifold3 Canon.Chartwise
open NormalSurface NormalSurfaces NormalSurfaces.Haken
open NormalSurfaces.Retriangulate NormalSurfaces.Haken.Hierarchy

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A compact manifold in space is orientable. -/
theorem isOrientableManifold_of_isEmbedding {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    (hY : TopManifold.IsTopologicalManifold 3 Y) {e : Y → EuclideanSpace ℝ (Fin 3)}
    (he : IsEmbedding e) : IsOrientableManifold 3 Y :=
  (isOrientableManifold_of_isClosed (isCompact_range he.continuous).isClosed
    (hY.of_homeomorph he.toHomeomorph)).of_homeomorph he.toHomeomorph.symm

/-- **The disc of a compressible list in space.**  An irreducible list in space into whose
boundary discs do not retreat has flat numbers, at most exponential in its tetrahedra, of an
essential properly embedded disc off given scars. -/
theorem exists_disc_of_compressible {d : ℕ × List (List ℕ)}
    {G : Finset (Finset (Fin (d.1 + 1)))} (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace d))
    (hemb : ∃ e : tetrahedraSpace d → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hG : IsScarring d G)
    (hcomp : ¬ DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace d)))) :
    ∃ (V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1))
      (y : Fin (tetraList d).length × Fin 10 → ℕ),
      (∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b) ∧
      IsLabelledNumbers V y ∧ (∀ i, y i ≤ 2 ^ (20 * ((tetraList d).length + 1))) ∧
      IsEssentialDisc (flatSet V y) ∧ Canon.IsProperlyEmbeddedSurface (flatSet V y) ∧
      Disjoint (flatSet V y) (scarSet d G) := by
  obtain ⟨e, he⟩ := hemb
  have : CompactSpace (tetrahedraSpace d) := compactSpace_tetrahedraSpace
  have hX := isOrientableManifold_of_isEmbedding hman he
  refine exists_disc_off_scars_of_compressible hd hX (fun x g hg => ?_) hG fun hinj => hcomp ?_
  · refine eq_one_of_mul_self_component hX hirr ?_ hg
    rw [← hman.boundary_eq_other]
    exact component_inter_boundary_nonempty hman he x
  · rw [edgeSet_univ, hman.boundary_eq_other]
    exact DiscsRetreat.of_injective ⟨fun p => ⟨p.1, mem_univ _⟩, by fun_prop⟩ (fun _ => rfl)
      fun p => fundamentalGroup_map_injective_of_comp
        (g := (⟨Subtype.val, continuous_subtype_val⟩ :
          C((univ : Set (tetrahedraSpace d)), tetrahedraSpace d))) (hinj p)

end LowDimensionalTopology.Tower
