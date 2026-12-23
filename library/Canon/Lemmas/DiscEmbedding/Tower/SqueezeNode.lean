/-
Collapsible sets hung along arcs.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction

/-!
# Collapsible sets hung on a set along arcs

Disjoint sets which squeeze onto graphs from their edges, hung on a closed set inside these edges,
make with it one such set as soon as the closed set squeezes onto what it has of the edges and
graphs through given points.

## Main results

* `DiscEmbedding.IsGraphCollapsible.hang`: collapsible sets hung on a set along arcs.
-/

open Set Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [T2Space M]

/-- Disjoint closed collapsible sets hung on a closed set `D` inside their edges make with it a
collapsible set, if `D` squeezes onto what it has of these edges and graphs through given
points. -/
theorem IsGraphCollapsible.hang {μ : Type*} [Finite μ] {D R : Set M} {Q G : μ → Set M}
    (hQ : ∀ c, IsGraphCollapsible J (Q c) (G c)) (hQc : ∀ c, IsClosed (Q c))
    (hQd : Pairwise (Disjoint on Q)) (hG : ∀ c, G c ⊆ Q c) (hGc : ∀ c, IsClosed (G c))
    (hD : IsClosed D) (hQD : ∀ c, Q c ∩ D ⊆ G c)
    (hcol : ∀ F : Set M, F.Finite → F ⊆ R → ∃ A, IsArcUnion J A ∧ A ⊆ D ∧ F ⊆ A ∧
      (∀ c, (A ∩ G c).Finite) ∧ SqueezesOnto J D ((⋃ c, G c ∩ D) ∪ A)) :
    IsGraphCollapsible J (D ∪ ⋃ c, Q c) R := by
  have hQs : IsGraphCollapsible J (⋃ c, Q c) (⋃ c, G c) :=
    IsGraphCollapsible.iUnion hQ hQc fun a b hab => by simp [(hQd hab).inter_eq]
  have heq : D ∪ ⋃ c, Q c = (D ∪ ⋃ c, G c) ∪ ⋃ c, Q c := by
    rw [union_assoc, union_eq_right.2 (iUnion_mono hG)]
  rw [heq]
  refine hQs.union (hD.union (isClosed_iUnion_of_finite hGc)) (isClosed_iUnion_of_finite hQc)
    subset_union_right (iUnion_mono hG) ?_ fun F hF hFR => ?_
  · rintro y ⟨hy | hy, hy'⟩
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hy'
      exact mem_iUnion.2 ⟨c, hQD c ⟨hc, hy⟩⟩
    · exact hy
  · obtain ⟨A, hA, hAD, hFA, hAG, hsq⟩ := hcol F hF hFR
    refine ⟨A, hA, hAD.trans subset_union_left, hFA, ?_, ?_⟩
    · rw [inter_iUnion]
      exact finite_iUnion hAG
    · have := hsq.union (SqueezesOnto.refl (⋃ c, G c))
        (union_subset (iUnion_subset fun c => inter_subset_right) hAD) subset_rfl hD
        (isClosed_iUnion_of_finite hGc) (disjoint_left.2 fun x hx hx' => by
          obtain ⟨c, hc⟩ := mem_iUnion.1 hx'
          exact hx.2 (Or.inl (mem_iUnion.2 ⟨c, hc, hx.1⟩))) (by simp)
      rwa [union_right_comm, union_eq_right.2 (iUnion_mono fun c => inter_subset_left)] at this

end DiscEmbedding

end
