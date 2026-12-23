import Canon.Lemmas.CobordismProgram.CalabiYau.ModelTarget

/-!
# Strict counits in the target with upward 2-morphisms

In the 2-category of the unit and `Z` with the 2-morphisms going upwards invertible 2-morphisms
are identities and a 2-morphism is determined by its ends.  So a counit for a triangle is the
counit of an adjunction of that very pair.

## Main results

* `CobordismProgram.upTarget.exists_adjunction_of_isCounitArrow`
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.monotoneSquareHo HigherCat.monotoneSquareNerve

noncomputable section

namespace CobordismProgram.upTarget

/-- An invertible 2-morphism of chains of 1-morphisms has equal ends. -/
theorem src_eq_tgt_of_isIso {i : ℕ} (e : HoArrow (pairLevels (target true) _⦋i⦌)) (he : e.IsIso) :
    e.src = e.tgt := by
  obtain ⟨⟨v, hv⟩, -⟩ := he
  refine chain_ext fun a b => Bool.eq_iff_iff.2 ⟨tgt_of_src e a b, fun h => ?_⟩
  have h' := hv.endpoints
  rw [HoArrow.src_id, HoArrow.tgt_id] at h'
  have k := tgt_of_src v a b ((congrArg (fun p => (square p).val a b 0 0) h'.1).symm.trans h)
  exact (congrArg (fun p => (square p).val a b 0 0) h'.2.2).trans k

/-- A counit for a triangle is the counit of an adjunction with that triangle. -/
theorem exists_adjunction_of_isCounitArrow
    {t : ((pairLevels (target true) _⦋2⦌) _⦋0⦌) _⦋0⦌}
    {hY : IsCompleteNFoldSegal (target true)}
    {e : HoArrow (pairLevels (target true) _⦋1⦌)} (h : IsCounitArrow (target true) hY t e) :
    ∃ (a : Fin 2 → (target true).Obj)
      (ω : (((twoObjects (target true) a) _⦋4⦌) _⦋0⦌) _⦋0⦌)
      (η ε : HoArrow ((twoObjects (target true) a) _⦋1⦌)),
      IsTwoDualizableObject.IsAdjunctionCellOf (twoObjects (target true) a) ω η ε ∧
        (((twoObjectsFst (target true) a).app (op ⦋2⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
          (triangleOf (twoObjects (target true) a) ω 0 1 2) = t ∧
        ε.map ((twoObjectsFst (target true) a).app (op ⦋1⦌)) = e := by
  obtain ⟨-, a, ω, η, ε, W, v, hω, hW, hWs, hWt, hv, hε⟩ := h
  refine ⟨a, ω, η, ε, hω, hWs.symm.trans ((src_eq_tgt_of_isIso W hW).trans hWt), ?_⟩
  refine counitModel.eq_of_ends _ _ ?_ ?_
  · refine hε.endpoints.2.1.symm.trans (hv.endpoints.2.1.trans (Eq.trans ?_ hv.endpoints.1))
    rw [HoArrow.src_map, HoArrow.tgt_map, src_eq_tgt_of_isIso W hW]
  · exact hε.endpoints.1.trans ((src_eq_tgt_of_isIso _ (hW.map _)).trans
      (hε.endpoints.2.2.symm.trans hv.endpoints.2.2))

end CobordismProgram.upTarget
