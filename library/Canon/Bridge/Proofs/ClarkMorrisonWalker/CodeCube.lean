/-
The cubes of disoriented smoothings of an oriented code and of its code with fixed slots.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.CodeStateSurface
import Canon.ClarkMorrisonWalker.Cube
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Bracket

/-!
# Cubes of disoriented smoothings of the two kinds of codes

A state of an oriented code is the set of its crossings with a `B`-smoothing in the code with
fixed slots.  Heights, shifts, edges, signs of edges and saddles agree.

## Main definitions and results

* `Diagram.PD.stateFinset`, `Diagram.PD.layerEquiv`: the states and their layers.
* `Diagram.PD.isEdge_stateFinset_iff`, `Diagram.PD.laterDisoriented_stateFinset`.
* `Diagram.PD.saddleSurface_isHomeomorphic`: the saddles.
-/

noncomputable section

namespace Diagram.PD

open Function Sum
open ClarkMorrisonWalker (IsSeamPairing)
open Canon.ClarkMorrisonWalker (crossingMate samePoint)

variable (P : PD) (o : P.Orientation)

/-- A state as the set of its `B`-smoothings. -/
def stateFinset : P.State ≃ Finset P.Crossing where
  toFun s := Finset.univ.filter fun c => s c = true
  invFun B c := decide (c ∈ B)
  left_inv s := funext fun c => by simp
  right_inv B := by ext; simp

theorem mem_stateFinset (s : P.State) (c : P.Crossing) :
    c ∈ P.stateFinset s ↔ s c = true := by
  simp [stateFinset]

/-- The sign is `1` at the positive crossings. -/
theorem sign_eq_one_iff_isPositiveAt (c : P.Crossing) :
    P.sign o c = 1 ↔ P.isPositiveAt o c = true := by
  rw [sign_eq_ite_isPositiveAt]
  cases P.isPositiveAt o c <;> simp

/-- The shifts agree. -/
theorem stateShift_stateFinset (s : P.State) :
    Canon.ClarkMorrisonWalker.stateShift (P.toLinkDiagram o) (P.stateFinset s) =
      P.stateShift o s := by
  have key : ∀ c : P.Crossing, ((if P.isPositiveAt o c = true then (1 : ℤ) else -2) +
      if c ∈ P.stateFinset s then 1 else 0) =
      (if P.sign o c = 1 then 1 else -2) + if s c then 1 else 0 := fun c => by
    simp [sign_eq_one_iff_isPositiveAt, mem_stateFinset]
  exact Finset.sum_congr rfl fun c _ => key c

/-- The height is the number of `B`-smoothings less that of negative crossings. -/
theorem stateHeight_eq_card (s : P.State) :
    P.stateHeight o s = ((P.stateFinset s).card : ℤ) - (P.toLinkDiagram o).numNegative := by
  rw [stateHeight, Finset.sum_sub_distrib]
  congr 1
  · simp [stateFinset]
  · rw [Canon.LinkDiagram.numNegative, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine (if_congr (P.sign_eq_one_iff_isPositiveAt o c) rfl rfl).trans ?_
    show _ = ((if P.isPositiveAt o c = false then 1 else 0 : ℕ) : ℤ)
    cases P.isPositiveAt o c <;> rfl

/-- The states of a height. -/
def layerEquiv (r : ℤ) :
    P.StateLayer o r ≃ Canon.ClarkMorrisonWalker.StateLayer (P.toLinkDiagram o) r :=
  P.stateFinset.subtypeEquiv fun s => by rw [stateHeight_eq_card]; exact Iff.rfl

/-- Changing the smoothing of one crossing to `B` puts it into the set. -/
theorem stateFinset_update (s : P.State) (c : P.Crossing) :
    P.stateFinset (update s c true) = insert c (P.stateFinset s) := by
  ext x
  by_cases h : x = c <;> simp [mem_stateFinset, h]

/-- Two states are the ends of an edge when the second changes one crossing to `B`. -/
theorem isEdge_stateFinset_iff (s t : P.State) :
    Canon.ClarkMorrisonWalker.IsEdge (D := P.toLinkDiagram o) (P.stateFinset s)
        (P.stateFinset t) ↔
      ∃ c, s c = false ∧ t = update s c true := by
  constructor
  · rintro ⟨hsub, hcard⟩
    have hsub : P.stateFinset s ⊆ P.stateFinset t := hsub
    have hcard : (P.stateFinset t).card = (P.stateFinset s).card + 1 := hcard
    obtain ⟨c, hc⟩ := Finset.card_eq_one.1
      (show (P.stateFinset t \ P.stateFinset s).card = 1 by
        have := Finset.card_sdiff_of_subset hsub; omega)
    have hcs : c ∈ P.stateFinset t \ P.stateFinset s := hc ▸ Finset.mem_singleton_self c
    refine ⟨c, by simpa [mem_stateFinset] using (Finset.mem_sdiff.1 hcs).2,
      P.stateFinset.injective ?_⟩
    rw [stateFinset_update, ← Finset.union_sdiff_of_subset hsub, hc, Finset.union_comm]
    rfl
  · rintro ⟨c, hc, rfl⟩
    have : c ∉ P.stateFinset s := by simp [mem_stateFinset, hc]
    rw [stateFinset_update]
    exact ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem this⟩

/-- The numbers of later disoriented crossings agree. -/
theorem laterDisoriented_stateFinset {s : P.State} {c : P.Crossing} (hc : s c = false) :
    Canon.ClarkMorrisonWalker.laterDisoriented (P.toLinkDiagram o) (P.stateFinset s)
        (P.stateFinset (update s c true)) = P.laterDisoriented o s c := by
  have : P.stateFinset (update s c true) \ P.stateFinset s = {c} := by
    ext x
    by_cases h : x = c <;> simp [stateFinset_update, mem_stateFinset, h, hc]
  refine (Finset.sum_congr this fun _ _ => rfl).trans ((Finset.sum_singleton _ _).trans ?_)
  rw [laterDisoriented]
  refine congrArg Finset.card ?_
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have key : ∀ x : P.Crossing,
      x ∈ Finset.univ.filter (fun x => c < x ∧ P.IsDisorientedAt o s x) ↔
        c < x ∧ P.IsDisorientedAt o s x := fun x => by simp
  exact (and_congr Iff.rfl (P.isDisorientedAt_toLinkDiagram o (P.mem_stateFinset s) x)).trans
    (key x).symm

variable {s t : P.State} {B B' : Finset P.Crossing}
  (hB : ∀ c, c ∈ B ↔ s c = true) (hB' : ∀ c, c ∈ B' ↔ t c = true)

/-- The seams of the saddles agree. -/
theorem codeMate_saddleMate :
    codeMate hB hB' (P.saddleMate o s t) =
      crossingMate (D := P.toLinkDiagram o) (D' := P.toLinkDiagram o) (Equiv.refl _) B B' := by
  funext m
  obtain ⟨m, rfl⟩ : ∃ m', Sum.map (P.codeMark o hB) (P.codeMark o hB') m' = m :=
    ⟨Sum.map (P.codeMark o hB).symm (P.codeMark o hB').symm m, by
      rcases m with m | m <;> exact congrArg _ (Equiv.apply_symm_apply _ _)⟩
  have e : codeMate hB hB' (P.saddleMate o s t) (Sum.map (P.codeMark o hB) (P.codeMark o hB') m) =
      Sum.map (P.codeMark o hB) (P.codeMark o hB') (P.saddleMate o s t m) :=
    congrArg (fun z => Sum.map (P.codeMark o hB) (P.codeMark o hB') (P.saddleMate o s t z))
      (by rcases m with m | m <;> exact congrArg _ (Equiv.symm_apply_apply _ _))
  refine e.trans ?_
  rcases m with ⟨⟨c, hc⟩, b⟩ | ⟨⟨c, hc⟩, b⟩
  · by_cases h : P.IsDisorientedAt o t c
    · rw [show P.saddleMate o s t (inl (⟨c, hc⟩, b)) = inr (⟨c, h⟩, b) from dif_pos h]
      symm
      simp only [crossingMate, Sum.map_inl, Sum.map_inr, Sum.elim_inl]
      exact dif_pos ((P.isDisorientedAt_toLinkDiagram o hB' c).2 h)
    · rw [show P.saddleMate o s t (inl (⟨c, hc⟩, b)) = inl (⟨c, hc⟩, !b) from dif_neg h]
      symm
      simp only [crossingMate, Sum.map_inl, Sum.elim_inl]
      exact dif_neg (mt (P.isDisorientedAt_toLinkDiagram o hB' c).1 h)
  · by_cases h : P.IsDisorientedAt o s c
    · rw [show P.saddleMate o s t (inr (⟨c, hc⟩, b)) = inl (⟨c, h⟩, b) from dif_pos h]
      symm
      simp only [crossingMate, Sum.map_inl, Sum.map_inr, Sum.elim_inr]
      exact dif_pos ((P.isDisorientedAt_toLinkDiagram o hB c).2 h)
    · rw [show P.saddleMate o s t (inr (⟨c, hc⟩, b)) = inr (⟨c, hc⟩, !b) from dif_neg h]
      symm
      simp only [crossingMate, Sum.map_inr, Sum.elim_inr]
      exact dif_neg (mt (P.isDisorientedAt_toLinkDiagram o hB c).1 h)

/-- The joins of the saddles agree. -/
theorem codeJoin_samePoint :
    codeJoin (o := o) (o' := o) (fun p q => ∃ x : P.Dart ⊕ Fin P.loops, p = inl x ∧ q = inr x) =
      samePoint (P.toLinkDiagram o) := by
  funext p q
  refine propext ⟨?_, ?_⟩
  · rintro ⟨x, hp, hq⟩
    rcases p with p | p <;> rcases q with q | q <;> simp at hp hq
    exact ⟨p, rfl, congrArg inr ((P.codeDartPoint o).injective (hq.trans hp.symm))⟩
  · rintro ⟨x, rfl, rfl⟩
    exact ⟨_, rfl, rfl⟩

include hB hB' in
/-- The saddles agree. -/
theorem saddleSurface_isHomeomorphic :
    ((P.saddleSurface o s t).toOther.relabel (P.codeRelabelling o hB)
        (P.codeRelabelling o hB')).IsHomeomorphic
      (Canon.ClarkMorrisonWalker.stateSurface
        (Canon.ClarkMorrisonWalker.isSeamPairing_crossingMate
          (D := P.toLinkDiagram o) (D' := P.toLinkDiagram o) (Equiv.refl _) B B')
        (samePoint (P.toLinkDiagram o))) := by
  have h := toOther_stateSurface_isHomeomorphic hB hB'
    (fun p q => ∃ x : P.Dart ⊕ Fin P.loops, p = inl x ∧ q = inr x)
    (P.isSeamPairing_saddleMate o s t)
  rw [codeJoin_samePoint] at h
  revert h
  generalize isSeamPairing_codeMate hB hB' (P.isSeamPairing_saddleMate o s t) = k
  revert k
  rw [codeMate_saddleMate]
  exact fun _ h => h

end Diagram.PD

end
