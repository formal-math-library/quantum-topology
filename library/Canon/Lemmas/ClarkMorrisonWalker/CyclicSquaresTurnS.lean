/-
Composites of surfaces of the cyclic closed third move: TurnS.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins

/-!
# Equal composites in the cyclic closed third move: TurnS

Composites of the surfaces of the move with equal seams and regions, checked by tables.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.TurnS

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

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

/-- The regions of `straightULeft`. -/
def straightULeftRegions : PointLabelling (seams₀₀ straightULeftMate straight₀ high₀)
    (dartJoin joinStraightULeft) (Fin 3) :=
  regionTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 1, 1, 2, 2, 2, 1, 1]
    ![0, 0, 0, 4, 3, 3, 1, 4, 2, 1, 1, 2, 4, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `straightULeft`. -/
def straightULeftCurves : PointLabelling (seams₀₀ straightULeftMate straight₀ high₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 3, 1, 1, 3, 2, 2, 1, 1]
    ![0, 0, 0, 1, 1, 1, 1, 3, 2, 1, 1, 2, 3, 3, 3, 1, 0, 1, 1, 1, 2, 1, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `110` to `110`. -/
def saddle0_110_110Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ high₀) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 1, 0, 1, 0, 2, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 2, 1, 1, 2, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `110` to `110`. -/
def saddle0_110_110Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ high₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 0, 3, 1, 1, 0, 0]
    ![0, 1, 0, 1, 0, 2, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 0, 2, 1, 1, 2, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 1 from `100` to `101`. -/
def saddle1_100_101Regions : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 straight₁ isoV₁) (dartJoin sameDart) (Fin 4) :=
  regionTable ![0, 0, 1, 2, 1, 3, 3, 2, 2, 2, 0, 0, 0, 0, 1, 2, 1, 3, 3, 2, 2, 2, 0, 0]
    ![0, 1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 1, 3, 1, 3, 3, 1, 3, 1, 1, 1, 3, 3, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `100` to `101`. -/
def saddle1_100_101Curves : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 straight₁ isoV₁) (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 2, 1, 3, 3, 2, 2, 2, 0, 0, 0, 0, 1, 2, 1, 3, 3, 2, 2, 2, 0, 0]
    ![0, 1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 1, 3, 1, 3, 3, 1, 3, 1, 1, 1, 3, 3, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `turn8`. -/
def turn8Regions : PointLabelling (seams₁₁ turn8Mate isoV₁ isoV₁) (dartJoin offTurn8) (Fin 7) :=
  regionTable ![0, 1, 2, 3, 2, 4, 4, 5, 3, 5, 1, 0, 0, 1, 2, 6, 2, 4, 4, 5, 6, 5, 1, 0]
    ![0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 4, 3, 3, 0, 1, 3, 1, 3, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `turn8`. -/
def turn8Curves : PointLabelling (seams₁₁ turn8Mate isoV₁ isoV₁) (fun _ _ => False) (Fin 8) :=
  curveTable ![0, 1, 2, 3, 2, 4, 4, 5, 3, 5, 1, 0, 6, 1, 2, 7, 2, 4, 4, 5, 7, 5, 1, 6]
    ![0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 0, 3, 3, 0, 1, 3, 1, 3, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `straightURight`. -/
def straightURightRegions : PointLabelling (seams₁₁ straightURightMate straight₁ isoV₁)
    (dartJoin joinStraightURight) (Fin 5) :=
  regionTable ![0, 0, 1, 2, 1, 3, 3, 2, 2, 2, 0, 0, 0, 0, 1, 4, 1, 3, 3, 2, 4, 2, 0, 0]
    ![0, 3, 0, 0, 1, 0, 1, 3, 1, 2, 2, 1, 4, 4, 3, 0, 4, 3, 4, 4, 1, 3, 3, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `straightURight`. -/
def straightURightCurves : PointLabelling (seams₁₁ straightURightMate straight₁ isoV₁)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 2, 1, 3, 3, 2, 2, 2, 0, 0, 4, 0, 1, 5, 1, 3, 3, 2, 5, 2, 0, 4]
    ![0, 1, 0, 0, 1, 0, 1, 1, 1, 2, 2, 1, 0, 1, 3, 0, 1, 3, 1, 1, 1, 3, 3, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 1 from `101` to `101`. -/
def saddle1_101_101Regions : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 isoV₁ isoV₁) (dartJoin sameDart) (Fin 6) :=
  regionTable ![0, 1, 2, 3, 2, 4, 4, 5, 3, 5, 1, 0, 0, 1, 2, 3, 2, 4, 4, 5, 3, 5, 1, 0]
    ![0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `101` to `101`. -/
def saddle1_101_101Curves : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 isoV₁ isoV₁)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 1, 2, 3, 2, 4, 4, 5, 3, 5, 1, 0, 0, 1, 2, 3, 2, 4, 4, 5, 3, 5, 1, 0]
    ![0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 3, 3, 3, 3, 1, 3, 1, 3, 1, 1, 1, 1]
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

/-- The regions of `slideS`. -/
def slideSRegions : PointLabelling (seams₀₁ slideSMate straight₀ straight₁) (dartJoin sameArc₀₁)
    (Fin 5) :=
  regionTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 2, 2, 3, 4, 3, 2, 2, 4, 4, 4, 2, 2]
    ![0, 0, 0, 1, 3, 3, 1, 1, 2, 1, 1, 1, 3, 3, 0, 0, 1, 4, 4, 3, 1, 1, 1, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideS`. -/
def slideSCurves : PointLabelling (seams₀₁ slideSMate straight₀ straight₁) (fun _ _ => False)
    (Fin 6) :=
  curveTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 3, 3, 4, 5, 4, 3, 3, 5, 5, 5, 3, 3]
    ![0, 0, 0, 1, 3, 3, 1, 1, 2, 1, 1, 1, 0, 1, 0, 0, 1, 1, 3, 3, 1, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two composites of `straightULeft_eq` have the same seams and regions. -/
theorem straightULeft_eq :
    (DisCob.ofSurface turn7 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 straight₀ high₀) =
      DisCob.ofSurface straightULeft ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 high₀ high₀) := by
  simp only [saddle₀_eq]
  unfold straightULeft turn7
  exact ofSurface_comp_eq
    (glueTable turn7Regions saddle0_100_110Regions (![0, 1, 2, 1, 1, 2, 2] : Fin 7 → Fin 3)
      (![99, 99, 99, 0, 1, 2, 4] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable straightULeftRegions saddle0_110_110Regions (![0, 1, 2, 1, 2, 2] : Fin 6 → Fin 3)
      (![99, 99, 99, 0, 2, 4] : Fin 6 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 1, 1, 2, 0, 0, 0, 2, 2, 2, 0, 0, 0, 2, 0, 0, 0, 0] : Fin 18 → Fin 3)
      ![![0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 1, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0] : Fin 18 → Fin 3)
      ![![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    turn7Curves saddle0_100_110Curves straightULeftCurves saddle0_110_110Curves
    ![0, 1, 2, 3] ![0, 1, 2, 2]
    ![0, 1, 2, 2] ![0, 1, 2, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `straightURight_eq` have the same seams and regions. -/
theorem straightURight_eq :
    (DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 straight₁ isoV₁) :
        (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface turn8 =
      DisCob.ofSurface straightURight ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 isoV₁ isoV₁) := by
  simp only [saddle₁_eq]
  unfold straightURight turn8
  exact ofSurface_comp_eq
    (glueTable saddle1_100_101Regions turn8Regions (![0, 1, 2, 3, 0, 0, 1, 2, 3, 2, 4]
        : Fin 11 → Fin 5)
      (![99, 99, 99, 99, 0, 1, 2, 3, 5, 7, 99] : Fin 11 → ℕ) (by decide +kernel)
          (by decide +kernel) (by decide +kernel))
    (glueTable straightURightRegions saddle1_101_101Regions (![0, 1, 2, 3, 4, 0, 0, 1, 4, 3, 2]
        : Fin 11 → Fin 5)
      (![99, 99, 99, 99, 99, 0, 1, 2, 3, 5, 7] : Fin 11 → ℕ) (by decide +kernel)
          (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 2, 3, 0, 0, 0, 1, 2, 3, 1, 1, 0, 4, 2, 3, 4, 1] : Fin 18 → Fin 5)
      ![![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 1, 2, 1, 0, 1, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 2, 3, 0, 0, 0, 4, 2, 3, 4, 1, 0, 4, 2, 3, 4, 1] : Fin 18 → Fin 5)
      ![![0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    saddle1_100_101Curves turn8Curves straightURightCurves saddle1_101_101Curves
    ![0, 1, 2, 3] ![0, 1, 2, 3, 4, 5, 0, 6]
    ![0, 1, 2, 3, 0, 4] ![0, 1, 2, 3, 4, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `straightU` have the same seams and regions. -/
theorem straightU :
    (DisCob.ofSurface straightULeft : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface birthEdge =
      DisCob.ofSurface slideS ≫
        DisCob.ofSurface straightURight := by
  unfold birthEdge slideS straightULeft straightURight
  exact ofSurface_comp_eq
    (glueTable straightULeftRegions birthEdgeRegions (![0, 1, 2, 1, 2, 2, 3, 4, 5] : Fin 9 → Fin 6)
      (![99, 99, 99, 0, 2, 4, 99, 99, 99] : Fin 9 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable slideSRegions straightURightRegions (![0, 1, 2, 3, 5, 2, 3, 5, 2, 4]
        : Fin 10 → Fin 6)
      (![99, 99, 99, 99, 99, 0, 2, 3, 5, 99] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 4, 2, 3, 4] : Fin 18 → Fin 5)
      ![![0, 0, 1, 1, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 1, 0, 0, 0, 2, 4, 4, 2, 0, 0, 2, 3, 4, 2, 3, 4] : Fin 18 → Fin 5)
      ![![0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 1, 0, 1, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    straightULeftCurves birthEdgeCurves slideSCurves straightURightCurves
    ![0, 1, 2, 2] ![0, 1, 2, 2, 1, 3, 4, 5]
    ![0, 1, 2, 2, 3, 4] ![0, 1, 2, 3, 0, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.TurnS

end
