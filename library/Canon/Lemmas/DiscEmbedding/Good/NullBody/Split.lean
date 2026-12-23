/-
Storeys taken apart.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyBody.Radii
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction

/-!
# Storeys taken apart

A storey of positive height is a family of stages with two sub-storeys on its sockets, which miss
what the storey is built on and meet one another only in the stages.  The children and caps of a
capped body are its upper part; it meets the root in sockets alone.

## Main definitions

* `DiscEmbedding.CappedBody.upper`: the children and caps.

## Main results

* `DiscEmbedding.IsStorey.exists_split`: the stages and the two sub-storeys.
* `DiscEmbedding.CappedBody.upper_inter_root_subset`: the upper part meets the root in sockets.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

namespace TubedDiscs

variable {ι : Type*} {T : TubedDiscs J M ι}

/-- The bulges lie in the stages. -/
theorem bulges_subset_stages : T.bulges ⊆ T.stages := fun _ hy => by
  obtain ⟨q, hq, hy⟩ := mem_iUnion₂.1 hy
  exact mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨q, hq, rfl, hy⟩)⟩

/-- A socket line lies in the bulges. -/
theorem socket_core_subset_bulges (s : Bool) (pq : {pq // pq ∈ T.pairs}) :
    (range fun t : ℝ => T.socket s pq ((t : ℂ), 0)) ⊆ T.bulges := fun _ hy =>
  mem_iUnion₂.2 ⟨pq.1, pq.2, Or.inr (T.core_socket_subset s pq hy).1⟩

/-- Stages meet what their discs are attached to and their bulges miss in their rims alone. -/
theorem stages_inter_subset {X : Set M} (hX : T.StagesAttachedTo X) (hoff : Disjoint T.bulges X) :
    T.stages ∩ X ⊆ ⋃ i, T.rim i := by
  rintro y ⟨hy, hyX⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hy
  refine mem_iUnion.2 ⟨i, (T.stage_inter_eq_rim hX (fun pq hpq => ?_) i).subset ⟨hi, hyX⟩⟩
  exact hoff.mono_left fun z hz => mem_iUnion₂.2 ⟨pq, hpq, hz⟩

end TubedDiscs

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M]

/-- **A storey taken apart**: stages, and on the sockets of either side a sub-storey over a base
holding what lies below, disjoint from that and meeting the other only in the stages. -/
theorem IsStorey.exists_split {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
    {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C (n + 1) P S) :
    ∃ (T : TubedDiscs J M κ) (part : Bool → Set M),
      T.StagesAttachedTo X ∧ (∀ i, T.HasCollar i (C i)) ∧ Disjoint T.bulges X ∧
      (∀ d, ∃ (base : Set M) (P' : Set (Σ ι : Type u, PlumbedDiscs J M ι)),
        IsStorey J base (T.socket (!d)) n P' (part d) ∧ X ∪ T.stages ⊆ base) ∧
      (∀ d, part d ∩ (X ∪ T.stages) ⊆ ⋃ pq, range fun t : ℝ => T.socket (!d) pq ((t : ℂ), 0)) ∧
      (∀ d, Disjoint (part d) X) ∧ (∀ d, part d ∩ part (!d) ⊆ T.stages) ∧
      T.stages ⊆ S ∧ (∀ d, part d ⊆ S) ∧ ∀ pq ∈ T.pairs, pq.1.1 = pq.2.1 := by
  cases h with
  | @stage X κ _ C n A B PA PB T hX hC hoff hself hA hB =>
    have hoff' : Disjoint T.bulges X :=
      disjoint_iUnion₂_left.2 hoff
    have hbase : ∀ d, (cond d B A) ∩ (X ∪ T.stages) ⊆
        ⋃ pq, range fun t : ℝ => T.socket (!d) pq ((t : ℂ), 0) := by
      rintro (_ | _) y ⟨hy, hyX⟩
      · exact hA.inter_eq_cores.subset ⟨hy, hyX⟩
      · exact hB.inter_eq_cores.subset ⟨hy, Or.inl hyX⟩
    have hAB : A ∩ B ⊆ T.stages := fun y ⟨hyA, hyB⟩ => by
      obtain ⟨q, hq⟩ := mem_iUnion.1 (hB.inter_eq_cores.subset ⟨hyB, Or.inr hyA⟩)
      exact TubedDiscs.bulges_subset_stages (T.socket_core_subset_bulges false q hq)
    refine ⟨T, fun d => cond d B A, hX, hC, hoff', fun d => ?_, hbase, fun d => ?_, fun d => ?_,
      fun y hy => Or.inl (Or.inl hy), fun d y hy => ?_, hself⟩
    · cases d
      exacts [⟨_, _, hA, subset_rfl⟩, ⟨_, _, hB, fun y hy => Or.inl hy⟩]
    · refine disjoint_left.2 fun y hy hyX => ?_
      obtain ⟨q, hq⟩ := mem_iUnion.1 (hbase d ⟨hy, Or.inl hyX⟩)
      exact disjoint_left.1 hoff' (T.socket_core_subset_bulges _ q hq) hyX
    · cases d
      exacts [hAB, fun y hy => hAB ⟨hy.2, hy.1⟩]
    · cases d
      exacts [Or.inl (Or.inr hy), Or.inr hy]

namespace CappedBody

variable {κ : Type} (B : CappedBody J M κ)

/-- The children and caps of a capped body. -/
def upper : Set M := (⋃ h, (B.child h).stages) ∪ ⋃ h, ⋃ h', (B.cap h h').support

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] in
/-- The upper part meets the root in socket lines alone. -/
theorem upper_inter_root_subset :
    B.upper ∩ B.root.stages ⊆ ⋃ s, ⋃ pq, range fun t : ℝ => B.root.socket s pq ((t : ℂ), 0) := by
  rintro y ⟨hy | hy, hyr⟩
  · simp only [TubedDiscs.stages, mem_iUnion] at hy
    obtain ⟨h, i, hy⟩ := hy
    refine mem_iUnion₂.2 ⟨!h, i, ?_⟩
    rw [← (B.hasCollar_child h i).rim_eq]
    exact B.stage_child_inter_root h i ⟨hy, hyr⟩
  · simp only [mem_iUnion] at hy
    obtain ⟨h, h', hy⟩ := hy
    exact absurd hyr (disjoint_left.1 (B.cap_root h h') hy)

end CappedBody

end DiscEmbedding
