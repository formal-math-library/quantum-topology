/-
The marks at the crossings of a hole, on the code of the composite.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeSlots
import Canon.Bridge.Proofs.BarNatan.TriangleStep
import Canon.ClarkMorrisonWalker.MoveThree
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.StateSmoothing

/-!
# The marks in a hole on the codes

A crossing in the hole is resolved in the disoriented way on the code of the composite exactly
when its smoothing goes against its strands in the hole, and a mark there lies on the arc between
the two darts with the direction of its kind.

## Main results

* `ClarkMorrisonWalker.isDisorientedAt_hole_iff`: the disoriented crossings;
* `ClarkMorrisonWalker.exists_markSlot_hole`, `pair_eq_of_start_eq`: the darts of a mark.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace ClarkMorrisonWalker

open BarNatan BarNatan.ArcDiagram BarNatan.OrientedPlanarArcCode

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  (a : (D.composite (withActive L T) J ν hJ).State)

/-- The crossing of the composite at a crossing in the hole. -/
abbrev holeIndex (c : Fin L.numCrossings) :
    Fin (D.composite (withActive L T) J ν hJ).numCrossings :=
  finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (withActive L T i).numCrossings)

/-- **The disoriented crossings in the hole.** -/
theorem isDisorientedAt_hole_iff (c : Fin L.numCrossings) :
    Canon.ClarkMorrisonWalker.IsDisorientedAt (D.composite (withActive L T) J ν hJ).linkCode
        ((D.composite (withActive L T) J ν hJ).stateSet a) (holeIndex D T J ν hJ c) ↔
      IsDisorientedIn L (pieceState (withActive L T) a 0) c := by
  have h := D.isPositive_composite (withActive L T) J ν hJ 0 c
  have hs : decide (L.sign c = 1) =
      positiveBit (L.oddOver c) (L.start (Sum.inr ⟨c, 0⟩)) (L.start (Sum.inr ⟨c, 1⟩)) := by
    unfold OrientedTangleDiagram.sign positiveBit
    split <;> simp_all
  show decide (_ ∈ _) = _ ↔ pieceState (withActive L T) a 0 c = decide (L.sign c = 1)
  rw [hs]
  refine Iff.of_eq (congrArg₂ Eq ?_ h)
  exact congrFun ((D.composite (withActive L T) J ν hJ).decide_mem_stateSet a) _

/-- A slot of the hole leaves its crossing exactly when its dart does. -/
theorem isOutgoing_holeSlot (x : Σ _ : Fin L.numCrossings, Fin 4) :
    (D.composite (withActive L T) J ν hJ).linkCode.isOutgoing
        (D.slotOf (withActive L T) J ν hJ ⟨0, x⟩) = L.start (Sum.inr x) := by
  refine Eq.trans ?_ (D.out_composite (withActive L T) J ν hJ 0 x.1 x.2)
  rw [← OrientedTangleDiagram.slotDart_dartSlot (D.composite (withActive L T) J ν hJ)
    (holeIndex D T J ν hJ x.1) x.2]
  exact (Diagram.PD.out_slotDart _ _ _).symm

/-- **The slot of a mark in the hole is a dart with the direction of its kind.** -/
theorem exists_markSlot_hole (c : Fin L.numCrossings) (t b : Bool)
    (hc : Canon.ClarkMorrisonWalker.IsDisorientedAt (D.composite (withActive L T) J ν hJ).linkCode
      ((D.composite (withActive L T) J ν hJ).stateSet a) (holeIndex D T J ν hJ c)) :
    ∃ p, Canon.ClarkMorrisonWalker.markSlot (D.composite (withActive L T) J ν hJ).linkCode
        ((D.composite (withActive L T) J ν hJ).stateSet a) (⟨_, hc⟩, t) b =
          D.slotOf (withActive L T) J ν hJ ⟨0, c, p⟩ ∧
      L.start (Sum.inr ⟨c, p⟩) = !t := by
  set y := Canon.ClarkMorrisonWalker.markSlot (D.composite (withActive L T) J ν hJ).linkCode
    ((D.composite (withActive L T) J ν hJ).stateSet a) (⟨_, hc⟩, t) b with hy
  obtain ⟨⟨i, ⟨k, p⟩⟩, hp⟩ := D.slotOf_surjective (withActive L T) J ν hJ y
  have e : (⟨i, k⟩ : Σ i, Fin (withActive L T i).numCrossings) = ⟨0, c⟩ :=
    finSigmaFinEquiv.injective ((congrArg Prod.fst hp).trans rfl)
  obtain ⟨rfl, e'⟩ := Sigma.mk.inj e
  obtain rfl := eq_of_heq e'
  refine ⟨p, hp.symm, ?_⟩
  rw [← isOutgoing_holeSlot D T J ν hJ ⟨k, p⟩, hp, hy]
  exact Canon.ClarkMorrisonWalker.isOutgoing_markSlot _ _

/-- At a disoriented crossing the two darts of one direction are on one arc of the smoothing. -/
theorem pair_eq_of_start_eq {v : L.State} {c : Fin L.numCrossings} (hc : IsDisorientedIn L v c)
    {p q : Fin 4} (h : L.start (Sum.inr ⟨c, p⟩) = L.start (Sum.inr ⟨c, q⟩)) :
    q = p ∨ q = (crossingSmoothing (L.oddOver c) (v c)).pair p := by
  have key : ∀ (f : Fin 4 → Bool) (o : Bool), f 2 = (!f 0) → f 3 = (!f 1) →
      ∀ p q, f p = f q →
      q = p ∨ q = (crossingSmoothing o ((f 0 == f 1) != o)).pair p := by
    decide
  have hs : v c =
      ((L.start (Sum.inr ⟨c, 0⟩) == L.start (Sum.inr ⟨c, 1⟩)) != L.oddOver c) := by
    rw [hc]
    unfold OrientedTangleDiagram.sign
    split <;> simp_all
  rw [hs]
  exact key (fun p => L.start (Sum.inr ⟨c, p⟩)) _ (L.start_opp c 0) (L.start_opp c 1) p q h

end ClarkMorrisonWalker
