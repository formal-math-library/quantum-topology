/-
The cut of a target from the compressible and the incompressible half.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.TargetCut
import Canon.Lemmas.LowDimensionalTopology.MoveBound.TowerArith

/-!
# The cut of a target

A target of height `k` has only spheres in its boundary or it has a cut of smaller height: with a
compressible boundary and stages at most `j` the height is at least `2 j + 1` and the cut is along
discs, with an incompressible boundary it is at least `2 j` and the cut lowers the stages.

## Main results

* `LowDimensionalTopology.Tower.exists_target_of_halves`: the target part of a step between levels.

This file contains auxiliary lemmas only.
-/

open Set Diagram NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3 Topology
open Canon.Chartwise

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The inclusion of a subspace carries components within a set to components within the image. -/
theorem image_connectedComponentIn_val {V : Type*} [TopologicalSpace V] {Y : Set V} {S : Set Y}
    {y : Y} (hy : y ∈ S) :
    Subtype.val '' connectedComponentIn S y = connectedComponentIn (Subtype.val '' S) y.1 := by
  have hY : connectedComponentIn (Subtype.val '' S) y.1 ⊆ range (Subtype.val : Y → V) :=
    (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
  refine Subset.antisymm ((isPreconnected_connectedComponentIn.image _
    continuous_subtype_val.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hy))
      (image_mono (connectedComponentIn_subset _ _))) fun z hz => ?_
  obtain ⟨z, rfl⟩ := hY hz
  have hpre : IsPreconnected (Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' S) y.1) :=
    IsEmbedding.subtypeVal.isInducing.isPreconnected_image.1
      (by rw [image_preimage_eq_of_subset hY]; exact isPreconnected_connectedComponentIn)
  exact mem_image_of_mem _ (hpre.subset_connectedComponentIn
    (mem_connectedComponentIn (mem_image_of_mem _ hy))
    (fun w hw => Subtype.val_injective.mem_set_image.1 (connectedComponentIn_subset _ _ hw)) hz)

/-- **The target of a level has only spheres in its boundary or a cut of smaller height.** -/
theorem exists_target_of_halves {cT : ℕ}
    (hodd : ∀ (j s : ℕ) (dY : ℕ × List (List ℕ)),
      IsTetrahedronList dY → (tetraList dY).length ≤ s → dY.1 ≤ s →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY) →
      Manifold3.IsIrreducible (tetrahedraSpace dY) →
      (∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
      HasStagesLE (tetrahedraSpace dY) j →
      ¬ DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY))) →
      ∃ d R V y, IsSubdividedTarget (iteratedExp cT (s + 10)) dY d R ∧
        IsTargetCut (iteratedExp cT (s + 10)) (2 * j) d V y)
    (heven : ∀ (j s : ℕ) (dY : ℕ × List (List ℕ)),
      IsTetrahedronList dY → (tetraList dY).length ≤ s → dY.1 ≤ s →
      TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY) →
      Manifold3.IsIrreducible (tetrahedraSpace dY) →
      (∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e) →
      HasStagesLE (tetrahedraSpace dY) j →
      DiscsRetreat univ (edgeSet (univ : Set (tetrahedraSpace dY))) →
      (∃ y ∈ edgeSet (univ : Set (tetrahedraSpace dY)),
        IsEmpty (connectedComponentIn (edgeSet (univ : Set (tetrahedraSpace dY))) y ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) →
      ∃ i < 2 * j, ∃ d R V y, IsSubdividedTarget (iteratedExp cT (s + 10)) dY d R ∧
        IsTargetCut (iteratedExp cT (s + 10)) i d V y)
    (k s : ℕ) (dY : ℕ × List (List ℕ)) (hY : IsTetrahedronList dY)
    (hlen : (tetraList dY).length ≤ s) (hlab : dY.1 ≤ s)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace dY))
    (hirr : Manifold3.IsIrreducible (tetrahedraSpace dY))
    (hemb : ∃ e : tetrahedraSpace dY → EuclideanSpace ℝ (Fin 3), IsEmbedding e)
    (hk : HasLevelHeight k (tetrahedraSpace dY)) :
    (∀ y ∈ edgeSet (tetrahedraSpace dY),
      Nonempty (connectedComponentIn (edgeSet (tetrahedraSpace dY)) y ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∨
    ∃ (d : ℕ × List (List ℕ)) (R : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] Fin (dY.1 + 1) → ℝ),
      IsSubdividedTarget (iteratedExp cT (s + 10)) dY d R ∧
      ∃ j < k, ∃ V y, IsTargetCut (iteratedExp cT (s + 10)) j d V y := by
  set E := edgeSet (univ : Set (tetrahedraSpace dY))
  have himg : edgeSet (tetrahedraSpace dY) = Subtype.val '' E := by
    rw [← edgeSet_image (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal),
      Subtype.coe_image_univ]
  by_cases hsph : ∀ y ∈ E,
      Nonempty (connectedComponentIn E y ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  · refine Or.inl fun y hy => ?_
    rw [himg] at hy ⊢
    obtain ⟨y, hyE, rfl⟩ := hy
    obtain ⟨φ, -⟩ := exists_homeomorph_image (X := connectedComponentIn E y)
      (e := (Subtype.val : tetrahedraSpace dY → _))
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
    rw [image_connectedComponentIn_val hyE] at φ
    exact (hsph y hyE).map φ.symm.trans
  push Not at hsph
  obtain ⟨j, hj, hjk⟩ := hk
  right
  by_cases hinc : DiscsRetreat univ E
  · obtain ⟨i, hi, d, R, V, y, hR, hcut⟩ := heven j s dY hY hlen hlab hman hirr hemb hj hinc
      (hsph.imp fun y ⟨hy, hne⟩ => ⟨hy, not_nonempty_iff.1 (by simpa using hne)⟩)
    exact ⟨d, R, hR, i, hi.trans_le (by omega), V, y, hcut⟩
  · obtain ⟨d, R, V, y, hR, hcut⟩ := hodd j s dY hY hlen hlab hman hirr hemb hj hinc
    refine ⟨d, R, hR, 2 * j, ?_, V, y, hcut⟩
    rcases hjk with hjk | ⟨-, hd⟩
    exacts [by omega, absurd hd hinc]

end LowDimensionalTopology.Tower
