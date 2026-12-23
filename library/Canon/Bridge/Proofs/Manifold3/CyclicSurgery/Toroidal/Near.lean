/-
The near side of a torus of a split manifold.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.CompressingDisc
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.Setting

/-!
# The near side of a torus of a split manifold

The near side of a torus of a split is the piece with the other far sides.  The collar of the torus
cuts the manifold into the near side, which contains the boundary torus, and the far side.

## Main definitions

* `Manifold3.CyclicSurgery.TorusSplit.near`

## Main results

* `Manifold3.CyclicSurgery.TorusSplit.isTorusCut_near`
-/

open Set Topology

namespace Manifold3.CyclicSurgery.TorusSplit

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {TM : BoundaryTori M 1} {P : Type} [TopologicalSpace P]
  [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ} {T : BoundaryTori P (k + 1)}

/-- The piece with all far sides but one. -/
def near (S : TorusSplit TM T) (i : Fin k) : Set M :=
  range S.incl ∪ ⋃ l : {l : Fin k // l ≠ i}, S.far l

/-- The boundary torus lies in every near side. -/
theorem range_torus_subset_near (S : TorusSplit TM T) (i : Fin k) :
    range (TM.torus 0) ⊆ S.near i :=
  range_subset_iff.2 fun x => Or.inl ⟨_, S.incl_torus_zero x⟩

/-- The collar of a torus cuts the manifold into the near and the far side. -/
theorem isTorusCut_near (S : TorusSplit TM T) (i : Fin k) :
    IsTorusCut (S.collar i) (S.near i) (S.far i) where
  isOpenEmbedding := S.isOpenEmbedding_collar i
  isClosed_left := S.isClosedEmbedding_incl.isClosed_range.union
    (isClosed_iUnion_of_finite fun l => S.isClosed_far l)
  isClosed_right := S.isClosed_far i
  union_eq := eq_univ_of_forall fun x => by
    rcases S.range_union_far.symm.subset (mem_univ x) with h | h
    · exact Or.inl (Or.inl h)
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    rcases eq_or_ne l i with rfl | hli
    · exact Or.inr hl
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨⟨l, hli⟩, hl⟩))
  inter_eq := by
    have hd : ∀ l : {l : Fin k // l ≠ i}, S.far l ∩ S.far i = ∅ := fun l =>
      (S.pairwise_disjoint_far l.2).inter_eq
    rw [near, union_inter_distrib_right, iUnion_inter, iUnion_congr hd, iUnion_empty, union_empty,
      S.range_inter_far, ← range_comp]
    exact congrArg range (funext fun x => (S.collar_zero i x).symm)
  mem_left_iff p := by
    refine ⟨fun h => ?_, fun h => Or.inl ((S.collar_mem_range_iff i p).2 h)⟩
    rcases h with h | h
    · exact (S.collar_mem_range_iff i p).1 h
    obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact le_of_not_ge fun ht =>
      disjoint_left.1 (S.pairwise_disjoint_far l.2) hl ((S.collar_mem_far_iff i p).2 ht)
  mem_right_iff p := S.collar_mem_far_iff i p

end Manifold3.CyclicSurgery.TorusSplit
