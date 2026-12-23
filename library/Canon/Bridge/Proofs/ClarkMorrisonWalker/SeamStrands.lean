/-
The seams of an interaction in the disk and on the codes.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.HoleMarks
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StrandSteps

/-!
# Seams that stay on strands, on the codes

Seams on the codes of two composites that are those of a pairing in the hole stay on the local
strands of the codes exactly when that pairing stays on the strands of the two smoothed pictures
in the disk.

## Main definitions and results

* `ClarkMorrisonWalker.IsHoleMark`: the mark on a code at a mark in the hole;
* `ClarkMorrisonWalker.staysOnStrands_iff`: the two conditions on seams agree.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (φ : L.DartTransfer L')
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (a : (D.composite (withActive L T) J ν hJ).State)
  (a' : (D.composite (withActive L' T) J' ν' hJ').State)

/-- The marks of the codes at both states. -/
abbrev CodeMark : Type :=
  Canon.ClarkMorrisonWalker.StateMark (D.composite (withActive L T) J ν hJ).linkCode
      ((D.composite (withActive L T) J ν hJ).stateSet a) ⊕
    Canon.ClarkMorrisonWalker.StateMark (D.composite (withActive L' T) J' ν' hJ').linkCode
      ((D.composite (withActive L' T) J' ν' hJ').stateSet a')

/-- The mark of a code is the one at the crossing and of the kind of a mark in the hole. -/
def IsHoleMark : HoleMark L L' → CodeMark D T J ν hJ J' ν' hJ' a a' → Prop
  | .inl (c, t), .inl n => n.1.1 = holeIndex D T J ν hJ c ∧ n.2 = t
  | .inr (c, t), .inr n => n.1.1 = holeIndex D T J' ν' hJ' c ∧ n.2 = t
  | _, _ => False

/-- The slot of a mark of a code on the side to which it points. -/
abbrev markEnd : CodeMark D T J ν hJ J' ν' hJ' a a' →
    (Fin (D.composite (withActive L T) J ν hJ).numCrossings × Fin 4) ⊕
      (Fin (D.composite (withActive L' T) J' ν' hJ').numCrossings × Fin 4) :=
  Sum.map (fun n => Canon.ClarkMorrisonWalker.markSlot _ _ n true)
    fun n => Canon.ClarkMorrisonWalker.markSlot _ _ n true

/-- The crossings in the holes, on both sides. -/
abbrev IsHoleEnd : CodeMark D T J ν hJ J' ν' hJ' a a' → Prop :=
  Sum.elim (fun n => n.1.1 ∈ holeCrossings D T J ν hJ)
    fun n => n.1.1 ∈ holeCrossings D T J' ν' hJ'

theorem exists_isHoleMark {n : CodeMark D T J ν hJ J' ν' hJ' a a'}
    (hn : IsHoleEnd D T J ν hJ J' ν' hJ' a a' n) :
    ∃ m, IsHoleMark D T J ν hJ J' ν' hJ' a a' m n := by
  rcases n with n | n <;> obtain ⟨c, hc⟩ := hn
  exacts [⟨.inl (c, n.2), hc.symm, rfl⟩, ⟨.inr (c, n.2), hc.symm, rfl⟩]

/-- A mark in the hole lies at the dart at the end of its mark on the code. -/
theorem exists_liesAtDart {m : HoleMark L L'} {n : CodeMark D T J ν hJ J' ν' hJ' a a'}
    (h : IsHoleMark D T J ν hJ J' ν' hJ' a a' m n) :
    ∃ x, LiesAtDart L L' (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0) m
        (Sum.map Sum.inr Sum.inr x) ∧
      markEnd D T J ν hJ J' ν' hJ' a a' n = holeSlots D T J ν hJ J' ν' hJ' x := by
  rcases m with ⟨c, t⟩ | ⟨c, t⟩ <;> rcases n with ⟨⟨o, ho⟩, t'⟩ | ⟨⟨o, ho⟩, t'⟩ <;>
    first | exact h.elim | obtain ⟨rfl, rfl⟩ := h
  · obtain ⟨p, hp, hs⟩ := exists_markSlot_hole D T J ν hJ a c t' true ho
    exact ⟨.inl ⟨c, p⟩, ⟨(isDisorientedAt_hole_iff D T J ν hJ a c).1 ho, p, rfl, hs⟩,
      congrArg Sum.inl hp⟩
  · obtain ⟨p, hp, hs⟩ := exists_markSlot_hole D T J' ν' hJ' a' c t' true ho
    exact ⟨.inr ⟨c, p⟩, ⟨(isDisorientedAt_hole_iff D T J' ν' hJ' a' c).1 ho, p, rfl, hs⟩,
      congrArg Sum.inr hp⟩

/-- A present mark in the hole is a mark of the code. -/
theorem exists_codeMark {m : HoleMark L L'} {x : DiskPoint L L'}
    (h : LiesAtDart L L' (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0)
      m x) :
    ∃ n, IsHoleMark D T J ν hJ J' ν' hJ' a a' m n := by
  rcases m with ⟨c, t⟩ | ⟨c, t⟩
  exacts [⟨.inl (⟨_, (isDisorientedAt_hole_iff D T J ν hJ a c).2 h.1⟩, t), rfl, rfl⟩,
    ⟨.inr (⟨_, (isDisorientedAt_hole_iff D T J' ν' hJ' a' c).2 h.1⟩, t), rfl, rfl⟩]

/-- The darts at which one mark lies are on one strand of the disk. -/
theorem eqvGen_liesAtDart {m : HoleMark L L'} {x y : DiskPoint L L'}
    (hx : LiesAtDart L L' (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0)
      m x)
    (hy : LiesAtDart L L' (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0)
      m y) :
    Relation.EqvGen (DiskStep D T J ν hJ J' ν' hJ' a a') x y := by
  rcases m with ⟨c, t⟩ | ⟨c, t⟩ <;> obtain ⟨hc, p, rfl, hp⟩ := hx <;>
    obtain ⟨-, q, rfl, hq⟩ := hy <;>
    rcases pair_eq_of_start_eq hc (hp.trans hq.symm) with rfl | rfl
  exacts [.refl _, .rel _ _ (.smooth c p), .refl _, .rel _ _ (.smooth' c p)]

variable {mate : HoleMark L L' → HoleMark L L'}
  {mate' : CodeMark D T J ν hJ J' ν' hJ' a a' → CodeMark D T J ν hJ J' ν' hJ' a a'}

include φ in
/-- **The seams stay on strands in the disk exactly when they do on the codes.** -/
theorem staysOnStrands_iff (hend : ∀ q, ∃ x, L.arcs.pair (Sum.inl q) = Sum.inr x)
    (hmate : ∀ m n, IsHoleMark D T J ν hJ J' ν' hJ' a a' m n →
      IsHoleMark D T J ν hJ J' ν' hJ' a a' (mate m) (mate' n)) :
    StaysOnStrands L L' (pieceState (withActive L T) a 0) (pieceState (withActive L' T) a' 0)
        mate ↔
      ∀ n, IsHoleEnd D T J ν hJ J' ν' hJ' a a' n →
        Relation.EqvGen (CodeStep D φ T J ν hJ J' ν' hJ' a a')
          (markEnd D T J ν hJ J' ν' hJ' a a' n)
          (markEnd D T J ν hJ J' ν' hJ' a a' (mate' n)) := by
  constructor
  · intro hs n hn
    obtain ⟨m, hm⟩ := exists_isHoleMark D T J ν hJ J' ν' hJ' a a' hn
    obtain ⟨x, hx, hxe⟩ := exists_liesAtDart D T J ν hJ J' ν' hJ' a a' hm
    obtain ⟨y, hy, hxy⟩ := hs m _ hx
    obtain ⟨z, hz, hze⟩ := exists_liesAtDart D T J ν hJ J' ν' hJ' a a' (hmate m n hm)
    rw [hxe, hze, eqvGen_localStep_iff D φ T J ν hJ J' ν' hJ' a a' hend]
    exact hxy.trans _ _ _ (eqvGen_liesAtDart D T J ν hJ J' ν' hJ' a a' hy hz)
  · intro hs m x hx
    obtain ⟨n, hn⟩ := exists_codeMark D T J ν hJ J' ν' hJ' a a' hx
    obtain ⟨y, hy, hye⟩ := exists_liesAtDart D T J ν hJ J' ν' hJ' a a' hn
    obtain ⟨z, hz, hze⟩ := exists_liesAtDart D T J ν hJ J' ν' hJ' a a' (hmate m n hn)
    refine ⟨_, hz, (eqvGen_liesAtDart D T J ν hJ J' ν' hJ' a a' hx hy).trans _ _ _ ?_⟩
    have hend' : IsHoleEnd D T J ν hJ J' ν' hJ' a a' n := by
      rcases m with ⟨c, t⟩ | ⟨c, t⟩ <;> rcases n with n | n <;>
        first | exact hn.elim | exact ⟨c, hn.1.symm⟩
    have h := hs n hend'
    rwa [hye, hze, eqvGen_localStep_iff D φ T J ν hJ J' ν' hJ' a a' hend] at h

end ClarkMorrisonWalker
