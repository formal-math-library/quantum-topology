/-
The slots and signs of the crossings of a composite, read in the pieces.
-/
import Canon.Bridge.Proofs.BarNatan.CompositeStrands
import Canon.Lemmas.BarNatan.SubstAssoc

/-!
# Crossings of a composite, read in the pieces

The crossings of a composite keep the directions and heights that they have in their pieces, so
the slot of a dart and the sign of a crossing are read there.

## Main definitions and results

* `BarNatan.OrientedPlanarArcCode.inPosition`, `positiveBit`: slot and sign from the directions;
* `BarNatan.OrientedPlanarArcCode.dartSlot_composite`: the slot of a dart of a piece;
* `BarNatan.OrientedPlanarArcCode.isPositive_composite`: the sign of a crossing of a piece;
* `BarNatan.OrientedPlanarArcCode.subst_pair_of_pair`: an arc inside a piece.
-/

namespace BarNatan.OrientedPlanarArcCode

open ArcDiagram

variable {d : ℕ} {ss : Fin d → List Bool} (D : OrientedPlanarArcCode (Fin d) ss [])
  (T : ∀ i, OrientedTangleDiagram (ss i)) {m : ℕ} (J : D.PieceRegion T → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) (hJ : D.IsRegionGluing T J)

/-- The position at which the lower strand runs into a crossing with the given height bit and
the given directions at its darts `0` and `1`. -/
def inPosition (b a₀ a₁ : Bool) : Fin 4 :=
  bif b then (bif a₀ then 2 else 0) else (bif a₁ then 3 else 1)

/-- The sign of a crossing with the given height bit and directions at its darts `0` and `1`. -/
def positiveBit (b a₀ a₁ : Bool) : Bool := (a₀ == a₁) != b

/-- The height bit of a crossing of the composite is that in its piece. -/
theorem oddOver_composite (i : Fin d) (c : Fin (T i).numCrossings) :
    (OrientedTangleDiagram.toPD (D.composite T J ν hJ)).oddOver (finSigmaFinEquiv ⟨i, c⟩) =
      (T i).oddOver c := by
  have h : (D.composite T J ν hJ).oddOver (finSigmaFinEquiv ⟨i, c⟩) = (T i).oddOver c := by
    show (fun x : Σ i, Fin (T i).numCrossings => (T x.1).oddOver x.2)
      (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, c⟩)) = _
    rw [Equiv.symm_apply_apply]
  rw [← h]
  simp [Diagram.PD.oddOver, OrientedTangleDiagram.toPD, Diagram.PD.overOfOdd]

/-- The direction at a dart of the composite is that in its piece. -/
theorem out_composite (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    (OrientedTangleDiagram.toOrientation (D.composite T J ν hJ)).out
        (finSigmaFinEquiv ⟨i, c⟩, p) = (T i).start (Sum.inr ⟨c, p⟩) := by
  show (fun w : Σ k, Fin (T k).numCrossings => (T w.1).start (Sum.inr ⟨w.2, p⟩))
    (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨i, c⟩)) = _
  rw [Equiv.symm_apply_apply]

/-- The slot of a dart, read in its piece. -/
theorem dartSlot_composite (i : Fin d) (c : Fin (T i).numCrossings) (p : Fin 4) :
    (D.composite T J ν hJ).dartSlot (finSigmaFinEquiv ⟨i, c⟩) p =
      (finSigmaFinEquiv ⟨i, c⟩, p - inPosition ((T i).oddOver c)
        ((T i).start (Sum.inr ⟨c, 0⟩)) ((T i).start (Sum.inr ⟨c, 1⟩))) := by
  refine Prod.ext rfl ?_
  show (ZMod.finEquiv 4).symm (_ - (OrientedTangleDiagram.toPD
    (D.composite T J ν hJ)).underInPos _ _) = _
  rw [← D.oddOver_composite T J ν hJ i c, ← D.out_composite T J ν hJ i c 0,
    ← D.out_composite T J ν hJ i c 1]
  rfl

/-- The sign of a crossing, read in its piece. -/
theorem isPositive_composite (i : Fin d) (c : Fin (T i).numCrossings) :
    (D.composite T J ν hJ).linkCode.isPositive (finSigmaFinEquiv ⟨i, c⟩) =
      positiveBit ((T i).oddOver c) ((T i).start (Sum.inr ⟨c, 0⟩))
        ((T i).start (Sum.inr ⟨c, 1⟩)) := by
  rw [← D.oddOver_composite T J ν hJ i c, ← D.out_composite T J ν hJ i c 0,
    ← D.out_composite T J ν hJ i c 1]
  rfl

/-- An arc between two darts of a piece is an arc of the composite. -/
theorem subst_pair_of_pair (i : Fin d) (c c' : Fin (T i).numCrossings) (p p' : Fin 4)
    (h : (T i).arcs.pair (Sum.inr ⟨c, p⟩) = Sum.inr ⟨c', p'⟩) :
    (D.toPlanarArcCode.toArcDiagram.subst fun i => (T i).arcs).pair
      (Sum.inr ⟨(⟨i, c⟩ : Σ i, Fin (T i).numCrossings), p⟩) =
      Sum.inr ⟨(⟨i, c'⟩ : Σ i, Fin (T i).numCrossings), p'⟩ := by
  let z : Place T := Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩
  show substProj _ (through _ substSeam z) = _
  have ha : substArc D.toPlanarArcCode.toArcDiagram (fun i => (T i).arcs) z =
      Sum.inr ⟨i, Sum.inr ⟨c', p'⟩⟩ :=
    congrArg (fun x => (Sum.inr ⟨i, x⟩ : Place T)) h
  rw [through_eq_of_apply_eq (z := z) (by rw [ha]; rfl), ha]
  rfl

end BarNatan.OrientedPlanarArcCode
