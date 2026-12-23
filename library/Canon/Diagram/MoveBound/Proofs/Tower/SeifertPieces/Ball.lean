/-
A sphere of space that is the boundary of a simplex decides its ball.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ConeExtension
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Balls

A compact set with interior whose frontier is the boundary of a simplex is the simplex, so a
straightened sphere decides its ball.

## Main results

* `LowDimensionalTopology.Tower.eq_convexHull_of_frontier_eq`
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An affinely independent quadruple of space as an affine basis. -/
def simplexBasis {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : AffineIndependent ℝ p) :
    AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  ⟨p, hp, hp.affineSpan_eq_top_iff_card_eq_finrank_add_one.2 (by simp)⟩

/-- The points outside a simplex form a connected set. -/
theorem isPreconnected_coneLevel_gt
    (b : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) :
    IsPreconnected {y | 1 < coneLevel b y} := by
  have hset : {y | 1 < coneLevel b y} = ⋃ i, b.coord i ⁻¹' Iio 0 := by
    ext y
    rw [mem_ofPred_eq, ← not_le, coneLevel_le_one_iff, b.convexHull_eq_nonneg_coord]
    simp
  rw [hset]
  refine IsPreconnected.iUnion_of_reflTransGen
    (fun i => ((convex_Iio (0 : ℝ)).affine_preimage (b.coord i)).isPreconnected) fun i j => ?_
  refine Relation.ReflTransGen.single ?_
  obtain ⟨l, hli, hlj⟩ : ∃ l : Fin 4, l ≠ i ∧ l ≠ j := by
    revert i j
    decide
  classical
  let w : Fin 4 → ℝ := Function.update (fun _ => -1) l 4
  have hw : ∑ k, w k = 1 := by
    simp [w, Finset.sum_update_of_mem, Finset.card_sdiff]
    norm_num
  refine ⟨Finset.univ.affineCombination ℝ b w, ?_, ?_⟩ <;>
    rw [mem_preimage, b.coord_apply_combination_of_mem (Finset.mem_univ _) hw, mem_Iio] <;>
    simp [w, Function.update_of_ne hli.symm, Function.update_of_ne hlj.symm]

/-- A compact set with interior whose frontier is the boundary of a simplex is the simplex. -/
theorem eq_convexHull_of_frontier_eq {Y : Set (EuclideanSpace ℝ (Fin 3))}
    {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hp : AffineIndependent ℝ p) (hY : IsCompact Y)
    (hne : (interior Y).Nonempty) (hfr : frontier Y = frontier (convexHull ℝ (range p))) :
    Y = convexHull ℝ (range p) := by
  set C := convexHull ℝ (range p)
  let b := simplexBasis hp
  have hC : IsClosed C := ((finite_range p).isCompact_convexHull ℝ).isClosed
  have hcut : ∀ U : Set (EuclideanSpace ℝ (Fin 3)), IsPreconnected U → Disjoint U (frontier C) →
      U ⊆ interior Y ∨ Disjoint U Y := by
    intro U hU hd
    have hsub : U ⊆ interior Y ∪ Yᶜ := fun x hx => by
      by_cases hxY : x ∈ Y
      · refine Or.inl (by_contra fun hni => disjoint_left.1 hd hx ?_)
        rw [← hfr]
        exact ⟨subset_closure hxY, hni⟩
      · exact Or.inr hxY
    rcases isPreconnected_iff_subset_of_disjoint.1 hU _ _ isOpen_interior
      hY.isClosed.isOpen_compl hsub (eq_empty_of_forall_notMem fun x hx =>
        hx.2.2 (interior_subset hx.2.1)) with h | h
    · exact Or.inl h
    · exact Or.inr (disjoint_left.2 fun x hx => h hx)
  have hout : Disjoint Cᶜ Y := by
    have hCc : Cᶜ = {y | 1 < coneLevel b y} := by
      ext y
      rw [mem_ofPred_eq, ← not_le, coneLevel_le_one_iff]
      rfl
    rcases hcut Cᶜ (hCc ▸ isPreconnected_coneLevel_gt b)
      (disjoint_left.2 fun x hx hx' => hx (hC.frontier_subset hx')) with h | h
    · exfalso
      have hB := (hY.union ((finite_range p).isCompact_convexHull ℝ)).isBounded
      refine NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3)) (hB.subset fun x _ => ?_)
      by_cases hx : x ∈ C
      · exact Or.inr hx
      · exact Or.inl (interior_subset (h hx))
    · exact h
  have hYC : Y ⊆ C := fun x hx => by_contra fun h => disjoint_left.1 hout h hx
  refine subset_antisymm hYC fun x hx => ?_
  by_cases hxi : x ∈ interior C
  · rcases hcut (interior C) (convex_convexHull ℝ _).interior.isPreconnected
      disjoint_interior_frontier with h | h
    · exact interior_subset (h hxi)
    · obtain ⟨z, hz⟩ := hne
      exact absurd (interior_subset hz) (disjoint_left.1 h (interior_mono hYC hz))
  · exact hY.isClosed.frontier_subset (hfr.symm ▸ ⟨subset_closure hx, hxi⟩)

end LowDimensionalTopology.Tower
