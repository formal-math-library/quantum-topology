/-
The saddle onto the state after the small circle of the cyclic closed third move undone.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveRelations

/-!
# The saddle onto the state after the small circle undone

The surface back onto the small circle followed by that saddle is a turn.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.SplitTurn

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

/-- The surface with the seams of a saddle between two states that joins every dart away from the
small circle with itself. -/
abbrev cutSaddle (a b : frame₀.toCode.1.State) : DisorientedSurface (S₀ a) (S₀ b) :=
  stateSurface (frame₀.toCode.1.isSeamPairing_saddleMate _ a b) (dartJoin awayFromCircle)

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The regions of `cutHighCirc`. -/
def cutHighCircRegions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ circ₀)
    (dartJoin awayFromCircle) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `cutHighCirc`. -/
def cutHighCircCurves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ circ₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `010` to `110`. -/
def saddle0_010_110Regions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ high₀)
    (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `010` to `110`. -/
def saddle0_010_110Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ high₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `turn2`. -/
def turn2Regions : PointLabelling (seams₀₀ turn2Mate high₀ high₀) (dartJoin offTurn2) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1, 0, 3, 4, 3, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `turn2`. -/
def turn2Curves : PointLabelling (seams₀₀ turn2Mate high₀ high₀) (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1, 0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `110` to `110`. -/
def saddle0_110_110Regions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ high₀)
    (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 1, 0, 1, 0, 2, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 2, 1, 1, 2, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `110` to `110`. -/
def saddle0_110_110Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ high₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 0, 3, 1, 1, 0, 0]
    ![0, 1, 0, 1, 0, 2, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 0, 2, 1, 1, 2, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two composites of `highCirc_turn` have the same seams and regions. -/
theorem highCirc_turn :
    (DisCob.ofSurface (cutSaddle high₀ circ₀) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ high₀) =
      DisCob.ofSurface turn2 ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 high₀ high₀) := by
  simp only [saddle₀_eq]
  unfold turn2
  exact ofSurface_comp_eq
    (glueTable cutHighCircRegions saddle0_010_110Regions (![0, 1, 2, 3, 3, 1, 2] : Fin 7 → Fin 4)
      (![99, 99, 99, 99, 0, 2, 4] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
    (glueTable turn2Regions saddle0_110_110Regions (![0, 1, 2, 3, 3, 1, 2] : Fin 7 → Fin 4)
      (![99, 99, 99, 99, 0, 2, 4] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] : Fin 18 → Fin 2)
      ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0] : Fin 18 → Fin 2)
      ![![0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    cutHighCircCurves saddle0_010_110Curves turn2Curves saddle0_110_110Curves
    ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 0, 1, 2]
    ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.SplitTurn

end
