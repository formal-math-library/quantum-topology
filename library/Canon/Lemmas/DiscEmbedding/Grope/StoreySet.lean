/-
The sub-storeys of a storey, and storeys over larger bases.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StageMeridian
import Canon.Lemmas.DiscEmbedding.Grope.StoreyLoops.Induction

/-!
# Storeys as sets

The two sub-storeys on the sockets of a family of stages meet what the stages are built on and
the stages only in the socket lines. A storey stays one over a larger base as soon as the new part
misses the storey. The
sub-storeys of a negligible family of stages, each negligible off what is below it, are negligible
with it.

## Main results

* `DiscEmbedding.IsStorey.union_base`: storeys over larger bases.
* `DiscEmbedding.IsNegligible.union_children`: negligibility of a storey from its levels.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]

/-- Stages negligible off `X`, a set negligible off them and one negligible off both are
negligible together. -/
theorem IsNegligible.union_children {X P A B : Set M}
    (hP : IsNegligible (J.interior M \ X) P)
    (hA : IsNegligible (J.interior M \ (X ∪ P)) A)
    (hB : IsNegligible (J.interior M \ (X ∪ P ∪ A)) B) :
    IsNegligible (J.interior M \ X) (P ∪ A ∪ B) := by
  simp only [← sdiff_sdiff] at hA hB
  exact (hP.union hA).union (by rwa [← sdiff_sdiff])

/-- **A larger base.** A storey stays one when anything off it joins its base. -/
theorem IsStorey.union_base {X Z : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M}
    {n : ℕ} {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M} (h : IsStorey J X C n P S)
    (hZ : Disjoint S Z) : IsStorey J (X ∪ Z) C n P S := by
  induction h with
  | @caps X κ _ C D hX hC hD =>
    refine IsStorey.caps D (fun i x hx => ?_) hC hD
    rw [← hX i x hx, mem_union, or_iff_left]
    exact disjoint_left.1 hZ (mem_iUnion.2 ⟨i, x, hx, rfl⟩)
  | @stage X κ _ C n A B PA PB T hX hC hoff hself hA hB ihA ihB =>
    simp only [disjoint_union_left] at hZ
    obtain ⟨⟨hZs, hZA⟩, hZB⟩ := hZ
    refine IsStorey.stage T (fun i x hx => ?_) hC (fun pq hpq => ?_) hself ?_ ?_
    · rw [← hX i x hx, mem_union, or_iff_left]
      exact disjoint_left.1 hZs (mem_iUnion.2 ⟨i, T.mem_stage_iff.2 (Or.inl ⟨x, hx, rfl⟩)⟩)
    · refine disjoint_union_right.2 ⟨hoff pq hpq, hZs.mono_left fun y hy => ?_⟩
      exact mem_iUnion.2 ⟨_, T.mem_stage_iff.2 (Or.inr ⟨pq, hpq, rfl, hy⟩)⟩
    · rw [union_right_comm]
      exact ihA hZA
    · rw [union_right_comm X, union_right_comm _ Z]
      exact ihB hZB

variable [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] {ι : Type u}
  {T : TubedDiscs J M ι} {X A B : Set M} {n : ℕ} {PB : Set (Σ ι : Type u, PlumbedDiscs J M ι)}

end DiscEmbedding
