/-
The two inclusions onto the small circle differ by a turn.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins

/-!
# The two inclusions onto the small circle

The inclusion with the other seams on the strands differs from the inclusion by a turn.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure

open BarNatan CategoryTheory Sum Function Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

/-- The other seams on the strands of `inclusion`. -/
def inclusionAltMate : HoleMark L₀ L₀ → HoleMark L₀ L₀ :=
  pairing [(inl ((0 : Fin 3), true), inl ((1 : Fin 3), false)),
    (inl ((1 : Fin 3), true), inl ((0 : Fin 3), false))]

/-- The other seams of `inclusion` pair the marks. -/
theorem isSeamPairing_inclusionAlt :
    IsSeamPairing (stateMate (seams₀₀ inclusionAltMate straight₀ circ₀)) :=
  isSeamPairing_of_startsAt (by decide +kernel)

/-- The inclusion with the other seams. -/
def inclusionAlt : DisorientedSurface (S₀ straight₀) (S₀ circ₀) :=
  stateSurface isSeamPairing_inclusionAlt (dartJoin sameArc₀₀)

namespace Alt

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The regions of `turn7`. -/
def turn7Regions : PointLabelling (seams₀₀ turn7Mate straight₀ straight₀) (dartJoin offTurn7)
    (Fin 4) :=
  regionTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 1, 3, 2, 2, 2, 1, 1]
    ![0, 0, 0, 1, 1, 1, 1, 3, 2, 1, 1, 2, 0, 3, 3, 1, 1, 1, 1, 3, 2, 1, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `turn7`. -/
def turn7Curves : PointLabelling (seams₀₀ turn7Mate straight₀ straight₀) (fun _ _ => False) (Fin 4)
    :=
  curveTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 3, 1, 2, 2, 2, 1, 3, 2, 2, 2, 1, 1]
    ![0, 0, 0, 1, 1, 1, 1, 3, 2, 1, 1, 2, 0, 3, 3, 1, 1, 1, 1, 3, 2, 1, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `inclusion`. -/
def inclusionRegions : PointLabelling (seams₀₀ inclusionMate straight₀ circ₀) (dartJoin sameArc₀₀)
    (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 3, 0, 3, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 2, 1, 4, 2, 4, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `inclusion`. -/
def inclusionCurves : PointLabelling (seams₀₀ inclusionMate straight₀ circ₀) (fun _ _ => False)
    (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 3, 0, 3, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `inclusionAlt`. -/
def inclusionAltRegions : PointLabelling (seams₀₀ inclusionAltMate straight₀ circ₀)
    (dartJoin sameArc₀₀) (Fin 4) :=
  regionTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 3, 3, 2, 2, 2, 3, 3, 2, 2, 2, 3, 3]
    ![0, 0, 0, 1, 3, 3, 1, 1, 2, 1, 1, 1, 0, 2, 4, 2, 4, 2, 1, 4, 2, 4, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `inclusionAlt`. -/
def inclusionAltCurves : PointLabelling (seams₀₀ inclusionAltMate straight₀ circ₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 0, 0, 1, 3, 3, 1, 1, 2, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `010` to `010`. -/
def saddle0_010_010Regions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ circ₀)
    (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 4, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `010` to `010`. -/
def saddle0_010_010Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ circ₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two composites of `inclusion_turn` have the same seams and regions. -/
theorem inclusion_turn :
    (DisCob.ofSurface turn7 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface inclusion =
      DisCob.ofSurface inclusionAlt ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ circ₀) := by
  simp only [saddle₀_eq]
  unfold inclusion inclusionAlt turn7
  exact ofSurface_comp_eq
    (glueTable turn7Regions inclusionRegions (![0, 1, 2, 1, 1, 2, 2, 3] : Fin 8 → Fin 4)
      (![99, 99, 99, 0, 1, 2, 4, 99] : Fin 8 → ℕ) (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
    (glueTable inclusionAltRegions saddle0_010_010Regions (![0, 1, 2, 3, 3, 2, 2] : Fin 7 → Fin 4)
      (![99, 99, 99, 99, 0, 2, 4] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
        (by decide +kernel))
    (seamTable (![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 18 → Fin 2)
      ![![0, 0, 1, 1, 0, 0, 1, 2, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : Fin 18 → Fin 2)
      ![![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    turn7Curves inclusionCurves inclusionAltCurves saddle0_010_010Curves
    ![0, 1, 2, 3] ![0, 1, 2, 3, 1, 2]
    ![0, 1, 2, 3, 2, 2] ![0, 1, 2, 0, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end Alt

end ClarkMorrisonWalker.CyclicClosure

end
