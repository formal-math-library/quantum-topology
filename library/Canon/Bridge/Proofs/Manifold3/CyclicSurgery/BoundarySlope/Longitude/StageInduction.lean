/-
Handle addition strand by strand for a surface of two halves.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.DoubledHalves

/-!
# The strands of two halves filled one after another

If the halves stay injective with one more strand filled and its circle is aspherical whenever
they were injective and the surface tubed along that strand was not, and if a tubed surface is not
injective while there is room, then the halves stay injective and the circles are aspherical while
there is room, in every order.  With a handle, either a tubed surface stays injective with all
other strands filled or the halves are injective with all strands filled.

## Main results

* `CyclicSurgery.Split.DoubledHalves.injectiveAt_of_hasRoom`
* `CyclicSurgery.Split.DoubledHalves.isAsphericalAt_of_hasRoom`
* `CyclicSurgery.Split.DoubledHalves.exists_tubeInjective_or_injectiveAt_range`
-/

open Set Function

noncomputable section

namespace CyclicSurgery.Split.DoubledHalves

variable {M : Type} [TopologicalSpace M] {S : Split M} (H : S.DoubledHalves)
  (hempty : H.InjectiveAt ∅)
  (hstep : ∀ L ⊆ Finset.range S.num, ∀ i < S.num, i ∉ L →
    (H.genus ≠ 0 ∨ H.HasRoom (insert i L)) → H.InjectiveAt L →
    ¬ S.IsFilledInjective (S.tubedAt_subset_pieceOne i) L →
    H.InjectiveAt (insert i L) ∧ H.IsAsphericalAt L i)
  (hleft : ∀ L ⊆ Finset.range S.num, ∀ i < S.num, i ∉ L → H.HasRoom (insert i L) →
    ¬ S.IsFilledInjective (S.tubedAt_subset_pieceOne i) L)

include hempty hstep hleft in
/-- **While there is room the halves stay injective.** -/
theorem injectiveAt_of_hasRoom {L : Finset ℕ} (hL : L ⊆ Finset.range S.num)
    (hroom : H.HasRoom L) : H.InjectiveAt L := by
  induction L using Finset.induction_on with
  | empty => exact hempty
  | @insert i L hiL ih =>
    have hL' : L ⊆ Finset.range S.num := (Finset.subset_insert i L).trans hL
    have hi : i < S.num := Finset.mem_range.1 (hL (Finset.mem_insert_self i L))
    exact (hstep L hL' i hi hiL (.inr hroom)
      (ih hL' (HasRoom.mono H (Finset.subset_insert i L) hroom))
      (hleft L hL' i hi hiL hroom)).1

include hempty hstep hleft in
/-- **While there is room the circles are aspherical.** -/
theorem isAsphericalAt_of_hasRoom {L : Finset ℕ} (hL : L ⊆ Finset.range S.num) {i : ℕ}
    (hi : i < S.num) (hiL : i ∉ L) (hroom : H.HasRoom (insert i L)) : H.IsAsphericalAt L i :=
  (hstep L hL i hi hiL (.inr hroom) (H.injectiveAt_of_hasRoom hempty hstep hleft hL
    (HasRoom.mono H (Finset.subset_insert i L) hroom)) (hleft L hL i hi hiL hroom)).2

include hempty hstep hleft in
/-- **A band or injective capped halves.** -/
theorem exists_tubeInjective_or_injectiveAt_range (hg : H.genus ≠ 0) :
    (∃ l < S.num, S.IsFilledInjective (S.tubedAt_subset_pieceOne l)
      ((Finset.range S.num).erase l)) ∨ H.InjectiveAt (Finset.range S.num) := by
  by_cases h : ∃ l < S.num, S.IsFilledInjective (S.tubedAt_subset_pieceOne l)
      ((Finset.range S.num).erase l)
  · exact .inl h
  simp only [not_exists, not_and] at h
  have hl : 0 < S.num := S.num_pos
  have hmem : (0 : ℕ) ∈ Finset.range S.num := Finset.mem_range.2 hl
  refine .inr ?_
  rw [← Finset.insert_erase hmem]
  exact (hstep _ (Finset.erase_subset _ _) 0 hl (Finset.notMem_erase _ _) (.inl hg)
    (H.injectiveAt_of_hasRoom hempty hstep hleft (Finset.erase_subset _ _)
      ⟨0, hl, Finset.notMem_erase _ _, .inl hg⟩) (h 0 hl)).1

end CyclicSurgery.Split.DoubledHalves

end
