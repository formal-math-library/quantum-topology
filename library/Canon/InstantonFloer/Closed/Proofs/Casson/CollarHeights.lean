/-
Cut-off functions of the height in the collar of a splitting.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarSides
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cut-offs of the height in a collar

Smooth functions that are `1` near a closed set and supported in an open set about it, and those
cut off along the heights of a collar.

* `FarTopology.InstantonClosed.Casson.exists_cutOff`.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_heightCutOff`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace FarTopology.InstantonClosed.Casson

/-- A smooth function that is `1` near a closed set and vanishes near the complement of an open
set about it. -/
theorem exists_cutOff {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {K L : Set M} (hK : IsClosed K)
    (hL : IsOpen L) (hKL : K ⊆ L) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ tsupport χ ⊆ L := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨f, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    hL.isClosed_compl hK (disjoint_compl_left.mono_right hKL)
  refine ⟨f, f.contMDiff, h1, fun x hx => by_contra fun hxL => ?_⟩
  exact (notMem_tsupport_iff_eventuallyEq.2 ((eventually_nhdsSet_iff_forall.1 h0) x hxL)) hx

namespace CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ}
  (C : CollarLayers o g)

/-- **A cut-off of the height**: `1` near the first side with the collar up to `h`, supported
below `h'`. -/
theorem exists_heightCutOff {h h' : ℝ} (hh : h < h') (h0 : 0 < h') :
    ∃ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧
      (∀ᶠ x in 𝓝ˢ (C.U ∪ C.heights (Icc 0 h)), χ x = 1) ∧ tsupport χ ⊆ C.below h' :=
  exists_cutOff (isOpen_compl_iff.1 (C.isOpen_above h)) (C.isOpen_below h0)
    (union_subset_union_right _ (image_mono (prod_mono subset_rfl fun _ hr => hr.2.trans_lt hh)))

end CollarLayers

end FarTopology.InstantonClosed.Casson
