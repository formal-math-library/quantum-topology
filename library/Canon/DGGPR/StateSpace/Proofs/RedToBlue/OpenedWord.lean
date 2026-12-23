import Canon.DGGPR.StateSpace.Proofs.RedToBlue.CommonWord

/-!
# Cut words are opened at further colours

## Main results

* `DGGPR.exists_openedWord`: a cut word of a closed diagram with a minimum of each of some colours
  at the bottom.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set
open Canon Canon.SlicedTangle Lyubashenko.Bichrome

noncomputable section

universe v u

namespace DGGPR

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [RightRigidCategory K]
  [BraidedCategory K] [Canon.RibbonCategory K]
  {D : Diagram (Boundary.empty : Boundary K) Boundary.empty}

/-- **A cut word of a closed diagram is opened at further colours** of the diagram, below the
minimum that it has. -/
theorem exists_openedWord (R : D.Realisation) {T : Skein.RibbonLevel.ClosedGraph K}
    (hT : ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded ((idTransfer K).labelling D.colouring)
      isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty) T)
    {A V : K} {N : List (Slice K (CouponColour K))}
    (hN : IsPath [(A, false), (A, true), (V, true)] N [(V, true)])
    (hd : Skein.IsDrawing (Skein.RibbonPicture.ofGraph T.1) (SlicedTangle.closeUp
      ⟨pairCups [A] [(V, true)] ++ N, (isPath_pairCups [A] _).append hN⟩))
    {cs : List K} (hnd : cs.Nodup) (hA : A ∉ cs) (hV : V ∉ cs)
    (hcs : ∀ c ∈ cs, ∃ r, D.colouring.ribbon r = c) :
    ∃ W : List (Slice K (CouponColour K)),
      IsPath (redPairs cs ++ [(A, false), (A, true), (V, true)]) W [(V, true)] ∧
      WordIsotopic [(A, false), (A, true), (V, true)] [(V, true)]
        (pairCups cs [(A, false), (A, true), (V, true)] ++ W) N := by
  refine exists_pairCups_below_of_occurs cs hnd hN fun c hc => ?_
  obtain ⟨r, rfl⟩ := hcs c hc
  obtain ⟨a, ha⟩ := (R.strandEquiv ((idTransfer K).labelling D.colouring) isEmbeddingOn_ofCoords3
    (subset_univ _) D.not_isFree_empty).surjective r
  obtain ⟨a', ha'⟩ := (hT.exists_strandColour_eq_iff (D.colouring.ribbon r)).1 ⟨a, by
    rw [R.strandColour_embedded, ← R.strandEquiv_apply, ha]; rfl⟩
  obtain ⟨x, hx, b, hb, hbc⟩ := Skein.RibbonLevel.exists_end_of_isDrawing hd a'
  obtain ⟨y, hy, b, hb, e⟩ := occurs_of_mem (SlicedTangle.isPath _) hx hb
  have hbc' : b.1 = D.colouring.ribbon r := e.trans (hbc.trans ha')
  have hbV : b.1 ≠ V := fun h => hV (h ▸ hbc' ▸ hc)
  have hbA : b.1 ≠ A := fun h => hA (h ▸ hbc' ▸ hc)
  simp only [SlicedTangle.closeUp, SlicedTangle.comp, SlicedTangle.whiskerRight, ofGenerator,
    List.mem_append, List.mem_singleton, List.mem_map] at hy
  rcases hy with rfl | ⟨y, hy, rfl⟩ | rfl
  · simp [Slice.tgt, Generator.tgt] at hb
    rcases hb with rfl | rfl <;> exact (hbV rfl).elim
  · simp only [Slice.tgt_whisker, List.nil_append, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · rcases hy with hy | hy
      · simp [pairCups] at hy
        subst hy
        simp [Slice.tgt, Generator.tgt, TangleEnd.flip, redPairs] at hb
        rcases hb with rfl | rfl | rfl
        exacts [(hbA rfl).elim, (hbA rfl).elim, (hbV rfl).elim]
      · exact ⟨y, hy, b, hb, hbc'⟩
    · exact (hbV rfl).elim
  · simp [Slice.tgt, Generator.tgt] at hb

end DGGPR

end
