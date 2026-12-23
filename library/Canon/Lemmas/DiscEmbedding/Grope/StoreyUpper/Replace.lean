/-
Upper parts of a storey and of those with other caps.
-/
import Canon.Lemmas.DiscEmbedding.Grope.StoreyReplace
import Canon.Lemmas.DiscEmbedding.Grope.StoreyUpper

/-!
# The upper parts keep their place when the caps are replaced

The upper parts of a storey are sets of the body with the caps: cutting the stages gives the same
sets of the body whatever caps replace the old ones.

## Main results

* `DiscEmbedding.IsStorey.exists_isUpperCut`: upper parts for all replacements of the caps at once.
-/

open Set Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

universe u

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [CompleteSpace EM]
  [IsManifold J ∞ M] [LocallyPathConnectedSpace M]
  {X : Set M} {κ : Type u} {C : κ → ℂ × ℂ → M} {n : ℕ}
  {P : Set (Σ ι : Type u, PlumbedDiscs J M ι)} {S : Set M}

omit [T2Space M] [CompleteSpace EM] [IsManifold J ∞ M] [LocallyPathConnectedSpace M] in
/-- A storey is its body with its caps. -/
theorem storeyBody_union_supports (hcaps : ∀ d ∈ P, d.2.support ⊆ S) :
    storeyBody P S ∪ ⋃ d ∈ P, d.2.support = S := by
  refine Subset.antisymm (union_subset sdiff_subset (iUnion₂_subset hcaps)) fun y hy =>
    or_iff_not_imp_right.2 fun hno => ⟨hy, fun h => hno ?_⟩
  obtain ⟨d, hd, h⟩ := mem_iUnion₂.1 h
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact mem_iUnion₂.2 ⟨d, hd, mem_iUnion.2 ⟨i, image_mono ball_subset_closedBall hi⟩⟩

/-- **Upper parts for all caps at once.**  Sets `T j` of the body give upper parts of the storey
with its caps, and of every storey made by replacing these with the new caps. -/
theorem IsStorey.exists_isUpperCut (h : IsStorey J X C n P S) :
    ∃ T : ℕ → Set M, (∀ j, T j ⊆ storeyBody P S) ∧
      IsUpperCut J X P S n (fun j => T j ∪ ⋃ d ∈ P, d.2.support) ∧
      ∀ {U X' : Set M} (D' : ∀ d : Σ ι : Type u, PlumbedDiscs J M ι, PlumbedDiscs J M d.1),
        IsCapReplacement X P S U X' D' →
        IsUpperCut J X' ((fun d => ⟨d.1, D' d⟩) '' P)
          (storeyBody P S ∪ ⋃ d ∈ P, (D' d).support) n
          (fun j => T j ∪ ⋃ d ∈ P, (D' d).support) := by
  induction h with
  | caps =>
    have h0 : ∀ {X' S' : Set M} {P' : Set (Σ ι : Type u, PlumbedDiscs J M ι)} (K : ℕ → Set M),
        IsUpperCut J X' P' S' 0 K := fun K => ⟨fun _ => ∅, fun j h1 h2 => absurd h1 (by omega),
      fun j h1 h2 => absurd h2 (by omega), fun _ _ h => absurd h (by omega)⟩
    exact ⟨fun _ => ∅, fun _ => empty_subset _, h0 _, fun _ _ => h0 _⟩
  | @stage X κ _ C n A B PA PB T hX hcol hoff hself hA hB ihA ihB =>
    obtain ⟨TA, hTA, hcA, hrA⟩ := ihA
    obtain ⟨TB, hTB, hcB, hrB⟩ := ihB
    obtain ⟨-, -, hAcaps, -⟩ := hA.storeyBody_spec fun q => T.isTube_socket true q
    obtain ⟨-, -, hBcaps, -⟩ := hB.storeyBody_spec fun q => T.isTube_socket false q
    have hbody := T.storeyBody_stage hB (fun d hd => (hAcaps d hd).2) fun d hd => (hBcaps d hd).2
    refine ⟨fun j => if j = 1 then storeyBody PA A ∪ storeyBody PB B else TA (j - 1) ∪ TB (j - 1),
      fun j => ?_, ?_, fun {U X'} D' r => ?_⟩
    · rw [hbody]
      dsimp only
      split_ifs
      exacts [union_subset_union subset_union_right subset_rfl,
        union_subset_union ((hTA _).trans subset_union_right) (hTB _)]
    · refine T.isUpperCut_stage hoff hA hB hcA hcB ?_ fun m hm => ?_
      · simp only [if_true, biUnion_union]
        rw [union_union_union_comm, storeyBody_union_supports fun d hd => (hAcaps d hd).2.2,
          storeyBody_union_supports fun d hd => (hBcaps d hd).2.2]
      · simp only [show ¬ m + 1 = 1 by omega, if_false, Nat.add_sub_cancel, biUnion_union]
        exact union_union_union_comm _ _ _ _
    obtain ⟨rA, rB, -, hoff'⟩ := T.isCapReplacement_children hX hoff hA hB r
    have hA' := hA.replaceCaps (fun q => T.isTube_socket true q) D' rA
    have hB' := hB.replaceCaps (fun q => T.isTube_socket false q) D' rB
    have hS : storeyBody (PA ∪ PB) ((⋃ k, T.stage k) ∪ A ∪ B) ∪
        ⋃ d ∈ PA ∪ PB, (D' d).support =
          (⋃ k, T.stage k) ∪ (storeyBody PA A ∪ ⋃ d ∈ PA, (D' d).support) ∪
            (storeyBody PB B ∪ ⋃ d ∈ PB, (D' d).support) := by
      rw [hbody, biUnion_union, union_assoc (⋃ k, T.stage k), union_assoc (⋃ k, T.stage k),
        union_assoc (⋃ k, T.stage k), union_union_union_comm]
    rw [hS, image_union]
    refine T.isUpperCut_stage hoff' hA' hB' (hrA D' rA) (hrB D' rB) ?_ fun m hm => ?_
    · simp only [if_true, biUnion_union]
      exact union_union_union_comm _ _ _ _
    · simp only [show ¬ m + 1 = 1 by omega, if_false, Nat.add_sub_cancel, biUnion_union]
      exact union_union_union_comm _ _ _ _

end DiscEmbedding
