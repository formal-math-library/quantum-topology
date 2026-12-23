/-
The entries that a first move allows inside a diagram exist.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.KinkEntries
import Canon.Bridge.Proofs.ClarkMorrisonWalker.OutsideMarks

/-!
# The entries of a first move exist

Where two states leave no mark in the hole, the seams of an interaction without seams of its own
are vertical and pair entries with exits.  So between any two states a first move inside a
diagram has an entry.

## Main results

* `ClarkMorrisonWalker.isSeamPairing_actMate_of_no_hole_mark`;
* `ClarkMorrisonWalker.exists_isActEntry_kink`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode CategoryTheory

section Vertical

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  {a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool}
  {a' : Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings → Bool}

theorem markAt_eq_some {X : OrientedTangleDiagram []} {a : Fin X.numCrossings → Bool}
    {c : Fin X.numCrossings} (h : IsDisoriented X a c) (t : Bool) :
    markAt X a c t = some (⟨c, h⟩, t) :=
  dif_pos h

variable (h : D.AgreeOutside T J ν hJ J' ν' hJ' a a')
include h

/-- Outside the hole the copy of a disoriented crossing is disoriented. -/
theorem isDisoriented_outside (y : Σ j, Fin (T j).numCrossings) :
    IsDisoriented (D.composite (withActive L T) J ν hJ) a ((holeCrossing L T).symm (Sum.inr y)) ↔
      IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
        ((holeCrossing L' T).symm (Sum.inr y)) := by
  obtain ⟨j, c⟩ := y
  exact ((isDisorientedAt_linkCode_iff _ a _).symm.trans
    (isDisoriented_outside_iff D T J ν hJ J' ν' hJ' h j c)).trans
      (isDisorientedAt_linkCode_iff _ a' _)

variable (hL : ∀ c : Fin L.numCrossings,
    ¬IsDisoriented (D.composite (withActive L T) J ν hJ) a ((holeCrossing L T).symm (Sum.inl c)))
  (hL' : ∀ c : Fin L'.numCrossings,
    ¬IsDisoriented (D.composite (withActive L' T) J' ν' hJ') a'
      ((holeCrossing L' T).symm (Sum.inl c)))
include hL hL'

/-- Without marks in the hole the seams pair entries with exits. -/
theorem isSeamPairing_actMate_of_no_hole_mark (mate : HoleMark L L' → HoleMark L L') :
    IsSeamPairing (Diagram.PD.stateMate
      (actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a'))) := by
  have low : ∀ x, ∃ x', actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a') (Sum.inl x) =
        Sum.inr x' ∧ x'.2 = x.2 ∧
      actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a') (Sum.inr x') = Sum.inl x := by
    rintro ⟨⟨c, hc⟩, t⟩
    obtain ⟨e, rfl⟩ := (holeCrossing L T).symm.surjective c
    rcases e with e | y
    · exact absurd hc (hL e)
    have hd := (isDisoriented_outside D T J ν hJ J' ν' hJ' h y).1 hc
    refine ⟨(⟨_, hd⟩, t), ?_, rfl, ?_⟩
    · show Sum.elim _ _ (holeCrossing L T _) = _
      rw [Equiv.apply_symm_apply, Sum.elim_inr, markAt_eq_some hd]
      rfl
    · show Sum.elim _ _ (holeCrossing L' T _) = _
      rw [Equiv.apply_symm_apply, Sum.elim_inr, markAt_eq_some hc]
      rfl
  have high : ∀ x', ∃ x, actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a') (Sum.inr x') =
        Sum.inl x ∧ x'.2 = x.2 ∧
      actMate D T J ν hJ J' ν' hJ' mate (a := a) (a' := a') (Sum.inl x) = Sum.inr x' := by
    rintro ⟨⟨c, hc⟩, t⟩
    obtain ⟨e, rfl⟩ := (holeCrossing L' T).symm.surjective c
    rcases e with e | y
    · exact absurd hc (hL' e)
    have hd := (isDisoriented_outside D T J ν hJ J' ν' hJ' h y).2 hc
    refine ⟨(⟨_, hd⟩, t), ?_, rfl, ?_⟩
    · show Sum.elim _ _ (holeCrossing L' T _) = _
      rw [Equiv.apply_symm_apply, Sum.elim_inr, markAt_eq_some hd]
      rfl
    · show Sum.elim _ _ (holeCrossing L T _) = _
      rw [Equiv.apply_symm_apply, Sum.elim_inr, markAt_eq_some hc]
      rfl
  constructor
  · intro μ
    rcases μ with μ | μ
    · obtain ⟨x, rfl⟩ := (Diagram.PD.markEquiv _ _ _).surjective μ
      obtain ⟨x', e, -, e'⟩ := low x
      simp only [Diagram.PD.stateMate, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply, e, e']
    · obtain ⟨x', rfl⟩ := (Diagram.PD.markEquiv _ _ _).surjective μ
      obtain ⟨x, e, -, e'⟩ := high x'
      simp only [Diagram.PD.stateMate, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply, e, e']
  · intro μ
    rcases μ with μ | μ
    · obtain ⟨⟨c, t⟩, rfl⟩ := (Diagram.PD.markEquiv _ _ _).surjective μ
      obtain ⟨⟨c', t'⟩, e, ht, -⟩ := low (c, t)
      simp only [Diagram.PD.stateMate, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply, e]
      obtain rfl : t' = t := ht
      cases t' <;> rfl
    · obtain ⟨⟨c', t'⟩, rfl⟩ := (Diagram.PD.markEquiv _ _ _).surjective μ
      obtain ⟨⟨c, t⟩, e, ht, -⟩ := high (c', t')
      simp only [Diagram.PD.stateMate, Sum.map_inl, Sum.map_inr, Equiv.symm_apply_apply, e]
      obtain rfl : t' = t := ht
      cases t' <;> rfl

end Vertical

open BarNatan.OrientedTangleDiagram (kink strand)

variable {d : ℕ} {ss : Fin d → List Bool} {b a : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (strand a) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
    D.SeamLoop (withActive (strand a) T))
  (hJ : D.IsRegionGluing (withActive (strand a) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
    D.SeamLoop (withActive (kink b a) T))
  (hJ' : D.IsRegionGluing (withActive (kink b a) T) J')
  {R : Type} [CommRing R] {ω : Rˣ}

/-- **Between any two states a first move inside a diagram has an entry.** -/
theorem exists_isActEntry_kink (s : (D.composite (withActive (strand a) T) J ν hJ).State)
    (t : (D.composite (withActive (kink b a) T) J' ν' hJ').State) :
    ∃ x : stateObject R ω (D.composite (withActive (strand a) T) J ν hJ) s ⟶
        stateObject R ω (D.composite (withActive (kink b a) T) J' ν' hJ') t,
      IsActEntry D T J ν hJ J' ν' hJ' (KinkAllowed b a) s t x := by
  by_cases h : D.KinkAgree T J ν hJ J' ν' hJ' s t
  · obtain ⟨hout, hw⟩ := (kinkAgree_iff D T J ν hJ J' ν' hJ' s t).1 h
    have hp := isSeamPairing_actMate_of_no_hole_mark D T J ν hJ J' ν' hJ'
      (D.pieceState_succ_eq_of_kinkAgree T J ν hJ J' ν' hJ' h) (fun c => c.elim0)
      (fun c => by
        obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) c 0
        exact fun hd => not_isDisorientedAt_kink D T J ν hJ J' ν' hJ' h
          ((isDisorientedAt_linkCode_iff _ t _).2 hd)) id
    exact ⟨_, .inl ⟨hout, 1, id, _, ⟨hw, rfl, rfl, rfl⟩, hp, rfl⟩⟩
  · refine ⟨0, .inr ⟨fun hout k mate join hall => h ?_, rfl⟩⟩
    exact (kinkAgree_iff D T J ν hJ J' ν' hJ' s t).2 ⟨hout, hall.1⟩

end ClarkMorrisonWalker

end
