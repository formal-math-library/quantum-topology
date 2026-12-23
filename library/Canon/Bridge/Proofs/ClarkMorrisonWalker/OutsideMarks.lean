/-
The seams of an interaction outside its hole, on the codes.
-/
import Canon.Bridge.Proofs.BarNatan.HoleSigns
import Canon.Bridge.Proofs.ClarkMorrisonWalker.SeamStrands

/-!
# The seams outside the hole on the codes

The marks of a state of a diagram are the marks of its code.  Read there, the seams of an
interaction inside a diagram are vertical over the crossings outside the hole, and in the hole
they are those of the pairing in it.

## Main definitions and results

* `ClarkMorrisonWalker.recordMarkEquiv`: the marks of a diagram as marks of its code;
* `ClarkMorrisonWalker.codeMate`: the seams of an interaction on the codes;
* `ClarkMorrisonWalker.exists_codeMate_outside`, `isHoleMark_codeMate`: outside and in the hole.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode

/-- A crossing is resolved in the disoriented way on the code exactly when it is on the diagram. -/
theorem isDisorientedAt_linkCode_iff (X : OrientedTangleDiagram []) (a : X.State)
    (c : Fin X.numCrossings) :
    Canon.ClarkMorrisonWalker.IsDisorientedAt X.linkCode (X.stateSet a) c ↔
      IsDisoriented X a c := by
  show decide (c ∈ X.stateSet a) = X.toCode.1.isPositiveAt X.toCode.2 c ↔
    a c ≠ X.toCode.1.orientedState X.toCode.2 c
  rw [Diagram.PD.orientedState_apply, congrFun (X.decide_mem_stateSet a) c]
  unfold Diagram.PD.isPositiveAt
  generalize X.toCode.1.oddOver c = o
  generalize (X.toCode.2.out (c, 0) == X.toCode.2.out (c, 1)) = e
  cases a c <;> cases e <;> cases o <;> decide

/-- The marks of a state of a diagram as marks of its code. -/
def recordMarkEquiv (X : OrientedTangleDiagram []) (a : X.State) :
    RecordMark X a ≃ Canon.ClarkMorrisonWalker.StateMark X.linkCode (X.stateSet a) :=
  Equiv.prodCongr (Equiv.subtypeEquivRight fun c => (isDisorientedAt_linkCode_iff X a c).symm)
    (Equiv.refl _)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The seams of an interaction on the codes, for the seams `mate` in its hole. -/
def codeMate (mate : HoleMark L L' → HoleMark L L') :
    CodeMark D T J ν hJ J' ν' hJ' a a' → CodeMark D T J ν hJ J' ν' hJ' a a' :=
  fun n => Sum.map (recordMarkEquiv _ a) (recordMarkEquiv _ a')
    (actMate D T J ν hJ J' ν' hJ' mate
      (Sum.map (recordMarkEquiv _ a).symm (recordMarkEquiv _ a').symm n))

theorem holeCrossing_symm_inl (c : Fin L.numCrossings) :
    (holeCrossing L T).symm (Sum.inl c) = holeIndex D T J ν hJ c :=
  rfl

theorem holeCrossing_holeIndex (c : Fin L.numCrossings) :
    holeCrossing L T (holeIndex D T J ν hJ c) = Sum.inl c :=
  ((holeCrossing L T).symm_apply_eq.1 (holeCrossing_symm_inl D T J ν hJ c)).symm

/-- The crossing of a composite at a crossing outside the hole. -/
abbrev outsideIndex (j : Fin d) (c : Fin (T j).numCrossings) :
    Fin (D.composite (withActive L T) J ν hJ).numCrossings :=
  finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings)

theorem holeCrossing_outsideIndex (j : Fin d) (c : Fin (T j).numCrossings) :
    holeCrossing L T (outsideIndex D T J ν hJ j c) = Sum.inr ⟨j, c⟩ := by
  have h : (holeCrossing L T).symm (Sum.inr ⟨j, c⟩) =
      finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (withActive L T i).numCrossings) := rfl
  rw [Equiv.symm_apply_eq] at h
  exact h.symm

theorem exists_outsideIndex {o : Fin (D.composite (withActive L T) J ν hJ).numCrossings}
    (ho : o ∉ holeCrossings D T J ν hJ) : ∃ j c, o = outsideIndex D T J ν hJ j c := by
  obtain ⟨⟨i, c⟩, rfl⟩ :=
    (finSigmaFinEquiv (n := fun i => (withActive L T i).numCrossings)).surjective o
  cases i using Fin.cases with
  | zero => exact absurd ⟨c, rfl⟩ ho
  | succ j => exact ⟨j, c, rfl⟩

variable {a a'}

/-- A state outside the hole resolves a crossing as one that agrees with it there. -/
theorem isDisoriented_outside_iff (h : D.AgreeOutside T J ν hJ J' ν' hJ' a a') (j : Fin d)
    (c : Fin (T j).numCrossings) :
    Canon.ClarkMorrisonWalker.IsDisorientedAt (D.composite (withActive L T) J ν hJ).linkCode
        ((D.composite (withActive L T) J ν hJ).stateSet a) (outsideIndex D T J ν hJ j c) ↔
      Canon.ClarkMorrisonWalker.IsDisorientedAt (D.composite (withActive L' T) J' ν' hJ').linkCode
        ((D.composite (withActive L' T) J' ν' hJ').stateSet a')
        (outsideIndex D T J' ν' hJ' j c) := by
  have hp := D.isPositive_composite (withActive L T) J ν hJ j.succ c
  have hp' := D.isPositive_composite (withActive L' T) J' ν' hJ' j.succ c
  have hv := congrFun (h j) c
  show decide (_ ∈ _) = _ ↔ decide (_ ∈ _) = _
  rw [congrFun ((D.composite (withActive L T) J ν hJ).decide_mem_stateSet a) _,
    congrFun ((D.composite (withActive L' T) J' ν' hJ').decide_mem_stateSet a') _]
  refine Iff.of_eq (congrArg₂ Eq hv ?_)
  exact hp.trans hp'.symm

/-- **Outside the hole the seams are vertical**, before the interaction. -/
theorem exists_codeMate_outside (h : D.AgreeOutside T J ν hJ J' ν' hJ' a a')
    (mate : HoleMark L L' → HoleMark L L')
    {n : Canon.ClarkMorrisonWalker.StateMark (D.composite (withActive L T) J ν hJ).linkCode
      ((D.composite (withActive L T) J ν hJ).stateSet a)} {j : Fin d}
    {c : Fin (T j).numCrossings} (hn : n.1.1 = outsideIndex D T J ν hJ j c) :
    ∃ n', codeMate D T J ν hJ J' ν' hJ' a a' mate (Sum.inl n) = Sum.inr n' ∧
      n'.1.1 = outsideIndex D T J' ν' hJ' j c ∧ n'.2 = n.2 := by
  obtain ⟨⟨o, ho⟩, t⟩ := n
  obtain rfl : o = _ := hn
  have hd := (isDisorientedAt_linkCode_iff _ a' _).1
    ((isDisoriented_outside_iff D T J ν hJ J' ν' hJ' h j c).1 ho)
  refine ⟨recordMarkEquiv _ a' (⟨outsideIndex D T J' ν' hJ' j c, hd⟩, t), ?_, rfl, rfl⟩
  show Sum.map _ _ (Sum.elim _ _ (holeCrossing L T (outsideIndex D T J ν hJ j c))) = _
  rw [holeCrossing_outsideIndex, Sum.elim_inr]
  show Sum.map _ _ (((markAt (D.composite (withActive L' T) J' ν' hJ') a'
    (outsideIndex D T J' ν' hJ' j c) t).map Sum.inr).getD _) = _
  rw [markAt, dif_pos hd]
  rfl

/-- Outside the hole the seams after the interaction end before it. -/
theorem exists_codeMate_outside' (h : D.AgreeOutside T J ν hJ J' ν' hJ' a a')
    (mate : HoleMark L L' → HoleMark L L')
    {n : Canon.ClarkMorrisonWalker.StateMark (D.composite (withActive L' T) J' ν' hJ').linkCode
      ((D.composite (withActive L' T) J' ν' hJ').stateSet a')} {j : Fin d}
    {c : Fin (T j).numCrossings} (hn : n.1.1 = outsideIndex D T J' ν' hJ' j c) :
    ∃ n', codeMate D T J ν hJ J' ν' hJ' a a' mate (Sum.inr n) = Sum.inl n' ∧
      n'.1.1 = outsideIndex D T J ν hJ j c ∧ n'.2 = n.2 := by
  obtain ⟨⟨o, ho⟩, t⟩ := n
  obtain rfl : o = _ := hn
  have hd := (isDisorientedAt_linkCode_iff _ a _).1
    ((isDisoriented_outside_iff D T J ν hJ J' ν' hJ' h j c).2 ho)
  refine ⟨recordMarkEquiv _ a (⟨outsideIndex D T J ν hJ j c, hd⟩, t), ?_, rfl, rfl⟩
  show Sum.map _ _ (Sum.elim _ _ (holeCrossing L' T (outsideIndex D T J' ν' hJ' j c))) = _
  rw [holeCrossing_outsideIndex, Sum.elim_inr]
  show Sum.map _ _ (((markAt (D.composite (withActive L T) J ν hJ) a
    (outsideIndex D T J ν hJ j c) t).map Sum.inl).getD _) = _
  rw [markAt, dif_pos hd]
  rfl

/-- **In the hole the seams are those of the pairing in it**, where its marks are present. -/
theorem isHoleMark_codeMate (mate : HoleMark L L' → HoleMark L L') {μ : HoleMark L L'}
    {n : CodeMark D T J ν hJ J' ν' hJ' a a'} (hn : IsHoleMark D T J ν hJ J' ν' hJ' a a' μ n)
    {n' : CodeMark D T J ν hJ J' ν' hJ' a a'}
    (hn' : IsHoleMark D T J ν hJ J' ν' hJ' a a' (mate μ) n') :
    codeMate D T J ν hJ J' ν' hJ' a a' mate n = n' := by
  rcases μ with ⟨c, t⟩ | ⟨c, t⟩ <;> rcases n with ⟨⟨o, ho⟩, s⟩ | ⟨⟨o, ho⟩, s⟩ <;>
    first | exact hn.elim | obtain ⟨rfl, rfl⟩ := hn
  · show Sum.map _ _ (Sum.elim _ _ (holeCrossing L T (holeIndex D T J ν hJ c))) = _
    rw [holeCrossing_holeIndex, Sum.elim_inl]
    show Sum.map _ _ (holeMarkOr D T J ν hJ J' ν' hJ' _ (mate (Sum.inl (c, s)))) = _
    generalize mate (Sum.inl (c, s)) = μ' at hn'
    rcases μ' with ⟨c', t'⟩ | ⟨c', t'⟩ <;> rcases n' with ⟨⟨o', ho'⟩, s'⟩ | ⟨⟨o', ho'⟩, s'⟩ <;>
      first | exact hn'.elim | obtain ⟨rfl, rfl⟩ := hn'
    all_goals
      have hd := (isDisorientedAt_linkCode_iff _ _ _).1 ho'
      show Sum.map _ _ (((markAt _ _ _ _).map _).getD _) = _
      erw [markAt, dif_pos hd]
      rfl
  · show Sum.map _ _ (Sum.elim _ _ (holeCrossing L' T (holeIndex D T J' ν' hJ' c))) = _
    rw [holeCrossing_holeIndex, Sum.elim_inl]
    show Sum.map _ _ (holeMarkOr D T J ν hJ J' ν' hJ' _ (mate (Sum.inr (c, s)))) = _
    generalize mate (Sum.inr (c, s)) = μ' at hn'
    rcases μ' with ⟨c', t'⟩ | ⟨c', t'⟩ <;> rcases n' with ⟨⟨o', ho'⟩, s'⟩ | ⟨⟨o', ho'⟩, s'⟩ <;>
      first | exact hn'.elim | obtain ⟨rfl, rfl⟩ := hn'
    all_goals
      have hd := (isDisorientedAt_linkCode_iff _ _ _).1 ho'
      show Sum.map _ _ (((markAt _ _ _ _).map _).getD _) = _
      erw [markAt, dif_pos hd]
      rfl

end ClarkMorrisonWalker
