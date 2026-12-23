/-
Handle addition strand by strand on one side of a split.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Band.Defs

/-!
# The strands of a side filled one after another

If the surface with some strands filled stays injective in the first piece with them filled
whenever it was so before the last of them was filled and the surface tubed along that one was
not, and if a tubed surface is not injective while another strand is left, then the surface stays
injective until a single strand is left, in every order, and the capped surface is injective in
the capped first piece as soon as one of these last tubed surfaces is not.

## Main results

* `CyclicSurgery.Split.surfaceInjective_of_ne_range`: the proper stages.
* `CyclicSurgery.Split.capped_injective_of_not_tubedInjective`: the last one.
-/

open Set Function

noncomputable section

namespace CyclicSurgery.Split

variable {M : Type} [TopologicalSpace M] (S : Split M) (x₀ : S.surface)

/-- With no strand filled the surface is injective in the first piece as it is in the manifold. -/
theorem surfaceInjective_empty (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀)) :
    (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles ∅)).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles ∅) := by
  intro d hd
  have hbot : S.circleKernel (Set.inclusion inter_subset_left x₀ : S.pieceOne)
      (filledCircles ∅) = ⊥ := by
    refine le_bot_iff.1 (Subgroup.normalClosure_le_normal ?_)
    rintro _ ⟨k, hk, -⟩
    simp [filledCircles] at hk
  rw [hbot, Subgroup.mem_comap, Subgroup.mem_bot] at hd
  obtain rfl : d = 1 := by
    refine hinj ?_
    have h : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀ d =
        S.pieceHomOne x₀ (S.surfaceHomOne x₀ d) := by
      obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective d
      rfl
    rw [h, hd, map_one, map_one]
  exact one_mem _

variable (hinj : Injective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S.surface, M)) x₀))
  (hstep : ∀ L ⊆ Finset.range S.num, ∀ i < S.num, i ∉ L →
    (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles L) →
    ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.tubedHomOne x₀ i) ≤ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L) →
    (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles (insert i L))).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles (insert i L)))
  (hleft : ∀ L ⊆ Finset.range S.num, ∀ i < S.num, ∀ j < S.num, i ∉ L → j ∉ L → i ≠ j →
    ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.tubedHomOne x₀ i) ≤ S.circleKernel (S.intoTubed (2 * i + 1) x₀) (filledCircles L))

include hinj hstep hleft in
/-- **Every step but the last goes through.** -/
theorem surfaceInjective_of_ne_range {L : Finset ℕ} (hL : L ⊆ Finset.range S.num)
    (hne : L ≠ Finset.range S.num) :
    (S.circleKernel (Set.inclusion inter_subset_left x₀) (filledCircles L)).comap
        (S.surfaceHomOne x₀) ≤ S.circleKernel x₀ (filledCircles L) := by
  induction L using Finset.induction_on with
  | empty => exact S.surfaceInjective_empty x₀ hinj
  | @insert i L hiL ih =>
    obtain ⟨j, hj, hjL⟩ : ∃ j ∈ Finset.range S.num, j ∉ insert i L :=
      Finset.not_subset.1 fun h => hne (hL.antisymm h)
    rw [Finset.mem_insert, not_or] at hjL
    have hL' : L ⊆ Finset.range S.num := (Finset.subset_insert i L).trans hL
    have hi : i < S.num := Finset.mem_range.1 (hL (Finset.mem_insert_self i L))
    refine hstep L hL' i hi hiL (ih hL' fun h => hjL.2 (h ▸ hj)) ?_
    exact hleft L hL' i hi j (Finset.mem_range.1 hj) hiL hjL.2 (Ne.symm hjL.1)

include hinj hstep hleft in
/-- **A last tubed surface that compresses makes the capped surface injective.** -/
theorem capped_injective_of_not_tubedInjective {i : ℕ} (hi : i < S.num)
    (hlast : ¬ (S.circleKernel (Set.inclusion inter_subset_left x₀)
        (filledCircles ((Finset.range S.num).erase i))).comap (S.tubedHomOne x₀ i) ≤
      S.circleKernel (S.intoTubed (2 * i + 1) x₀)
        (filledCircles ((Finset.range S.num).erase i))) :
    (S.circleKernel (Set.inclusion inter_subset_left x₀) univ).comap (S.surfaceHomOne x₀) ≤
      S.circleKernel x₀ univ := by
  have hmem : i ∈ Finset.range S.num := Finset.mem_range.2 hi
  have h := hstep _ (Finset.erase_subset i _) i hi (Finset.notMem_erase i _)
    (S.surfaceInjective_of_ne_range x₀ hinj hstep hleft (Finset.erase_subset i _) fun h =>
      Finset.notMem_erase i _ (h.symm ▸ hmem)) hlast
  rw [Finset.insert_erase hmem] at h
  refine le_trans ?_ (h.trans (S.circleKernel_mono x₀ (subset_univ _)))
  exact Subgroup.comap_mono (S.circleKernel_le_of_modEq _ fun k _ =>
    exists_filledCircles_modEq S.num_pos k)

end CyclicSurgery.Split

end
