/-
Pictures of graphs in space made of branches.
-/
import Canon.Other.Proofs.Lemmas.Skein.PlanePicture.BranchSlices
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence

/-!
# The picture of a graph as branches over the height

A graph in space framed to the left in the plane of the drawing is made of branches as soon as
every strand point is on a branch and every branch follows the strands, with their colours and
their directions.

## Main results

* `SkeinStructure.GraphBasis.isBranched_ofGraph`
-/

noncomputable section

open Set
open scoped Manifold ContDiff
open Canon Canon.Skein

namespace SkeinStructure.GraphBasis

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  (T : Canon.EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
  {ι : Type*} [Finite ι] {β : ι → Canon.Skein.Branch κ}

/-- A graph in space framed to the left is made of branches that follow its strands and cover
them. -/
theorem isBranched_ofGraph (hcont : ∀ i, ContinuousOn (β i).point (Icc (β i).lo (β i).hi))
    (hone : ∀ i, ∀ y ∈ Icc (β i).lo (β i).hi, (β i).point y 1 = y)
    (htraced : ∀ i, ∀ y ∈ Icc (β i).lo (β i).hi, ∃ e, ∃ t ∈ T.domain e,
      T.curve e t = (β i).point y ∧ (y ∈ Ioo (β i).lo (β i).hi →
        T.strandColour e = (β i).tip.1 ∧
          bif (β i).tip.2 then 0 < (T.velocity e t : EuclideanSpace ℝ (Fin 3)) 1
            else (T.velocity e t : EuclideanSpace ℝ (Fin 3)) 1 < 0))
    (hcover : ∀ e, ∀ t ∈ T.domain e, ∃ i, ∃ y ∈ Icc (β i).lo (β i).hi,
      (β i).point y = T.curve e t)
    (hframe : ∀ e, ∀ t ∈ T.domain e, coord 2 (T.band e t) = 0 ∧
      0 < (T.velocity e t : EuclideanSpace ℝ (Fin 3)) 0 *
            coord 1 (T.band e t) -
          (T.velocity e t : EuclideanSpace ℝ (Fin 3)) 1 *
            coord 0 (T.band e t)) :
    IsBranched (RibbonPicture.ofGraph T) β := by
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨n, ε.symm, fun i => hcont _, fun i => hone _, ?_, ?_⟩
  · ext z
    simp only [RibbonPicture.ribbonSet, mem_image, mem_iUnion]
    constructor
    · rintro ⟨_, ⟨e, t, ht, r, -, rfl⟩, rfl⟩
      obtain ⟨i, y, hy, he⟩ := hcover e t ht
      exact ⟨ε i, y, by simpa using hy, by simp only [Equiv.symm_apply_apply]; exact he⟩
    · rintro ⟨i, y, hy, rfl⟩
      obtain ⟨e, t, ht, he, -⟩ := htraced _ y hy
      exact ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, he⟩
  · rintro _ ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨h2, hpos⟩ := hframe e t ht
    refine ⟨⟨h2, ?_⟩, fun i y hy he => ?_⟩
    · show 0 < (r • (T.velocity e t : EuclideanSpace ℝ (Fin 3))) 0 *
          coord 1 (T.band e t) -
        (r • (T.velocity e t : EuclideanSpace ℝ (Fin 3))) 1 *
          coord 0 (T.band e t)
      simp only [PiLp.smul_apply, smul_eq_mul]
      nlinarith [mul_pos hr hpos]
    · obtain ⟨e', t', ht', he', hdir⟩ := htraced _ y (Ioo_subset_Icc_self hy)
      have hp : T.curve e t = T.curve e' t' := he.trans he'.symm
      obtain ⟨rfl, -⟩ := T.exists_shift_of_curve_eq ht ht' hp
      obtain ⟨hcol, hsgn⟩ := hdir hy
      rw [← T.velocity_eq_of_curve_eq ht ht' hp] at hsgn
      refine ⟨hcol, ?_⟩
      show bif _ then 0 < (r • (T.velocity e t : EuclideanSpace ℝ (Fin 3))) 1
        else (r • (T.velocity e t : EuclideanSpace ℝ (Fin 3))) 1 < 0
      revert hsgn
      cases (β (ε.symm i)).tip.2 <;> simp only [cond_true, cond_false] <;> intro hsgn <;>
        simp only [PiLp.smul_apply, smul_eq_mul]
      · exact mul_neg_of_pos_of_neg hr hsgn
      · exact mul_pos hr hsgn

end SkeinStructure.GraphBasis

end
