/-
Composites of surfaces of the cyclic closed third move: Circle.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins

/-!
# Equal composites in the cyclic closed third move: Circle

Composites of the surfaces of the move with equal seams and regions, checked by tables.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.Circle

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The regions of the saddle of frame 0 from `000` to `010`. -/
def saddle0_000_010Regions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 low₀ circ₀)
    (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1, 4, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `000` to `010`. -/
def saddle0_000_010Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 low₀ circ₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `capCircle`. -/
def capCircleRegions : PointLabelling (seams₀₀ capCircleMate circ₀ low₀) (dartJoin awayFromCircle)
    (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `capCircle`. -/
def capCircleCurves : PointLabelling (seams₀₀ capCircleMate circ₀ low₀) (fun _ _ => False) (Fin 6)
    :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `turn1`. -/
def turn1Regions : PointLabelling (seams₀₀ turn1Mate low₀ low₀) (dartJoin offTurn1) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 1, 1, 2, 3, 3, 2, 1, 1, 3, 3]
    ![0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 4, 2, 4, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `turn1`. -/
def turn1Curves : PointLabelling (seams₀₀ turn1Mate low₀ low₀) (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `000` to `000`. -/
def saddle0_000_000Regions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 low₀ low₀)
    (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 1, 1, 1, 1, 1, 1, 2, 4, 2, 4, 2, 3, 1, 1, 1, 1, 1, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `000` to `000`. -/
def saddle0_000_000Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 low₀ low₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 3, 3, 2, 0, 0, 2, 3, 3, 0, 0]
    ![0, 2, 0, 2, 0, 1, 1, 1, 1, 1, 1, 2, 1, 2, 0, 2, 3, 3, 3, 1, 1, 1, 1, 1]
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

/-- The regions of the saddle of frame 0 from `010` to `110`. -/
def saddle0_010_110Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ high₀) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `010` to `110`. -/
def saddle0_010_110Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ high₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `100` to `110`. -/
def saddle0_100_110Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 straight₀ high₀) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 1, 0, 1, 0, 3, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 2, 1, 1, 2, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `100` to `110`. -/
def saddle0_100_110Curves : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 straight₀ high₀) (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 0, 3, 1, 1, 0, 0]
    ![0, 1, 0, 1, 0, 3, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 0, 2, 1, 1, 2, 1, 2, 1]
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

/-- The regions of `birthEdge`. -/
def birthEdgeRegions : PointLabelling (seams₀₁ birthEdgeMate high₀ isoV₁) (dartJoin sameArc₀₁)
    (Fin 6) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 2, 1, 3, 4, 3, 1, 1, 5, 4, 5, 1, 2]
    ![0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1, 4, 3, 0, 0, 1, 4, 4, 0, 1, 1, 3, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `birthEdge`. -/
def birthEdgeCurves : PointLabelling (seams₀₁ birthEdgeMate high₀ isoV₁) (fun _ _ => False) (Fin 8)
    :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 4, 5, 6, 5, 4, 4, 7, 6, 7, 4, 3]
    ![0, 3, 0, 3, 0, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 3, 1, 0, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `010` to `011`. -/
def saddle0_010_011Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ isoU₀) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 4, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `010` to `011`. -/
def saddle0_010_011Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 circ₀ isoU₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 3, 4, 4, 5, 3, 3, 5, 4, 4, 3, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `slideU`. -/
def slideURegions : PointLabelling (seams₀₁ slideUMate isoU₀ isoV₁) (dartJoin sameArc₀₁) (Fin 6) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 2, 1, 3, 4, 3, 1, 1, 5, 4, 5, 1, 2]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 4, 3, 0, 0, 1, 4, 4, 0, 1, 1, 3, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideU`. -/
def slideUCurves : PointLabelling (seams₀₁ slideUMate isoU₀ isoV₁) (fun _ _ => False) (Fin 8) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 3, 4, 5, 6, 5, 4, 4, 7, 6, 7, 4, 3]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 3, 1, 0, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two composites of `capIdent` have the same seams and regions. -/
theorem capIdent :
    (DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 low₀ circ₀) : (DisCob.of _
        : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface capCircle =
      DisCob.ofSurface turn1 ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 low₀ low₀) := by
  simp only [saddle₀_eq]
  unfold capCircle turn1
  exact ofSurface_comp_eq
    (glueTable saddle0_000_010Regions capCircleRegions (![0, 1, 2, 0, 1, 2, 3] : Fin 7 → Fin 4)
      (![99, 99, 99, 0, 2, 4, 99] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable turn1Regions saddle0_000_000Regions (![0, 1, 2, 3, 3, 1, 2] : Fin 7 → Fin 4)
      (![99, 99, 99, 99, 0, 2, 4] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0] : Fin 18 → Fin 2)
      ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0] : Fin 18 → Fin 2)
      ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    saddle0_000_010Curves capCircleCurves turn1Curves saddle0_000_000Curves
    ![0, 1, 2, 0, 1, 2] ![0, 1, 2, 3, 1, 2]
    ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `inclusionEdge` have the same seams and regions. -/
theorem inclusionEdge :
    (DisCob.ofSurface inclusion : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ high₀) =
      DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 straight₀ high₀) ≫
        DisCob.ofSurface turn2 := by
  simp only [saddle₀_eq]
  unfold inclusion turn2
  exact ofSurface_comp_eq
    (glueTable inclusionRegions saddle0_010_110Regions (![0, 1, 2, 3, 3, 1, 2] : Fin 7 → Fin 4)
      (![99, 99, 99, 99, 0, 2, 4] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable saddle0_100_110Regions turn2Regions (![0, 1, 2, 0, 1, 2, 3] : Fin 7 → Fin 4)
      (![99, 99, 99, 0, 2, 4, 99] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0] : Fin 18 → Fin 3)
      ![![0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0] : Fin 18 → Fin 3)
      ![![0, 1, 0, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    inclusionCurves saddle0_010_110Curves saddle0_100_110Curves turn2Curves
    ![0, 1, 2, 3, 1, 2] ![0, 1, 2, 0, 1, 2]
    ![0, 1, 2, 2] ![0, 1, 2, 3, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `circleU` have the same seams and regions. -/
theorem circleU :
    (DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ high₀) : (DisCob.of _
        : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface birthEdge =
      DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 circ₀ isoU₀) ≫
        DisCob.ofSurface slideU := by
  simp only [saddle₀_eq]
  unfold birthEdge slideU
  exact ofSurface_comp_eq
    (glueTable saddle0_010_110Regions birthEdgeRegions (![0, 1, 2, 0, 1, 2, 3, 4, 5]
        : Fin 9 → Fin 6)
      (![99, 99, 99, 0, 2, 4, 99, 99, 99] : Fin 9 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable saddle0_010_011Regions slideURegions (![0, 1, 2, 0, 1, 2, 3, 4, 5] : Fin 9 → Fin 6)
      (![99, 99, 99, 0, 2, 4, 99, 99, 99] : Fin 9 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 3, 3, 0, 0, 0, 0, 0, 1, 2, 0, 1, 2] : Fin 18 → Fin 4)
      ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 1, 2, 0, 1, 2] : Fin 18 → Fin 4)
      ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    saddle0_010_110Curves birthEdgeCurves saddle0_010_011Curves slideUCurves
    ![0, 1, 2, 0, 1, 2] ![0, 1, 2, 2, 1, 3, 4, 5]
    ![0, 1, 2, 0, 1, 2] ![0, 1, 2, 2, 1, 3, 4, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.Circle

end
