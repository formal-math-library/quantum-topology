/-
Composites of surfaces of the cyclic closed third move: TurnP.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins

/-!
# Equal composites in the cyclic closed third move: TurnP

Composites of the surfaces of the move with equal seams and regions, checked by tables.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.TurnP

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The regions of `turn3`. -/
def turn3Regions : PointLabelling (seams₀₀ turn3Mate iso₀ iso₀) (dartJoin offTurn3) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 2, 3, 3, 1, 1, 1, 2, 3, 1, 1, 1, 3, 2]
    ![0, 2, 0, 2, 1, 0, 1, 3, 1, 1, 1, 1, 0, 2, 4, 2, 1, 3, 1, 3, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `turn3`. -/
def turn3Curves : PointLabelling (seams₀₀ turn3Mate iso₀ iso₀) (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 2, 3, 3, 1, 1, 1, 2, 3, 1, 1, 1, 3, 2]
    ![0, 2, 0, 2, 1, 0, 1, 3, 1, 1, 1, 1, 0, 2, 2, 1, 3, 3, 1, 1, 3, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `001` to `011`. -/
def saddle0_001_011Regions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 iso₀ isoU₀)
    (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1, 4, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `001` to `011`. -/
def saddle0_001_011Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 iso₀ isoU₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 0, 3, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 3, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1, 3, 3, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `squarePULeft`. -/
def squarePULeftRegions : PointLabelling (seams₀₀ squarePULeftMate iso₀ isoU₀)
    (dartJoin joinSquarePULeft) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 2, 2, 2, 1, 1, 1, 2, 2, 1, 1, 1, 2, 2]
    ![0, 2, 0, 2, 3, 0, 1, 3, 1, 1, 1, 1, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 3, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `squarePULeft`. -/
def squarePULeftCurves : PointLabelling (seams₀₀ squarePULeftMate iso₀ isoU₀) (fun _ _ => False)
    (Fin 4) :=
  curveTable ![0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 2, 2, 2, 1, 1, 3, 2, 2, 3, 1, 1, 2, 2]
    ![0, 2, 0, 2, 1, 0, 1, 3, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1, 3, 3, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `011` to `011`. -/
def saddle0_011_011Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 isoU₀ isoU₀) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 4, 2, 4, 2, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `011` to `011`. -/
def saddle0_011_011Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 isoU₀ isoU₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 0, 3, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 2, 1, 1, 1, 0, 1, 1, 1, 3, 3, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 1 from `001` to `101`. -/
def saddle1_001_101Regions : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 iso₁ isoV₁)
    (dartJoin sameDart) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 1, 2, 2, 3, 1, 3, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 1, 3, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 0, 1, 1, 1, 1, 4, 3, 4, 3, 1, 3, 1, 3, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `001` to `101`. -/
def saddle1_001_101Curves : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 iso₁ isoV₁)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 1, 2, 2, 3, 1, 3, 0, 0, 0, 0, 1, 1, 1, 2, 2, 3, 1, 3, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 1, 3, 3, 1, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `turn4`. -/
def turn4Regions : PointLabelling (seams₁₁ turn4Mate isoV₁ isoV₁) (dartJoin offTurn4) (Fin 6) :=
  regionTable ![0, 1, 2, 3, 2, 1, 1, 4, 3, 4, 1, 0, 0, 1, 5, 3, 5, 1, 1, 4, 3, 4, 1, 0]
    ![0, 0, 0, 0, 1, 3, 1, 0, 1, 1, 1, 1, 3, 4, 0, 3, 1, 3, 1, 3, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `turn4`. -/
def turn4Curves : PointLabelling (seams₁₁ turn4Mate isoV₁ isoV₁) (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 1, 2, 3, 2, 1, 1, 4, 3, 4, 1, 0, 0, 1, 5, 3, 5, 1, 1, 4, 3, 4, 1, 0]
    ![0, 0, 0, 0, 1, 3, 1, 0, 1, 1, 1, 1, 3, 1, 0, 3, 1, 1, 3, 3, 1, 1, 3, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `squarePURight`. -/
def squarePURightRegions : PointLabelling (seams₁₁ squarePURightMate iso₁ isoV₁)
    (dartJoin joinSquarePURight) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 1, 0, 0, 2, 1, 2, 0, 0, 0, 0, 3, 1, 3, 0, 0, 2, 1, 2, 0, 0]
    ![0, 2, 0, 2, 1, 3, 3, 0, 1, 1, 1, 1, 4, 4, 0, 4, 1, 4, 4, 3, 4, 4, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `squarePURight`. -/
def squarePURightCurves : PointLabelling (seams₁₁ squarePURightMate iso₁ isoV₁) (fun _ _ => False)
    (Fin 4) :=
  curveTable ![0, 0, 1, 1, 1, 0, 0, 2, 1, 2, 0, 0, 0, 0, 3, 1, 3, 0, 0, 2, 1, 2, 0, 0]
    ![0, 2, 0, 2, 1, 3, 1, 0, 1, 1, 1, 1, 1, 1, 0, 3, 1, 3, 1, 3, 1, 1, 3, 3]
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

/-- The regions of `slideP`. -/
def slidePRegions : PointLabelling (seams₀₁ slidePMate iso₀ iso₁) (dartJoin sameArc₀₁) (Fin 5) :=
  regionTable ![0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 2, 1, 1, 3, 3, 3, 1, 1, 4, 3, 4, 1, 1]
    ![0, 2, 0, 2, 1, 0, 1, 3, 1, 1, 1, 1, 1, 4, 0, 2, 1, 4, 4, 0, 1, 1, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideP`. -/
def slidePCurves : PointLabelling (seams₀₁ slidePMate iso₀ iso₁) (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 1, 2, 0, 1, 1, 1, 0, 2, 3, 3, 4, 4, 4, 3, 3, 5, 4, 5, 3, 3]
    ![0, 2, 0, 2, 1, 0, 1, 3, 1, 1, 1, 1, 0, 2, 0, 2, 1, 3, 1, 0, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two composites of `squarePULeft_eq` have the same seams and regions. -/
theorem squarePULeft_eq :
    (DisCob.ofSurface turn3 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 iso₀ isoU₀) =
      DisCob.ofSurface squarePULeft ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 isoU₀ isoU₀) := by
  simp only [saddle₀_eq]
  unfold squarePULeft turn3
  exact ofSurface_comp_eq
    (glueTable turn3Regions saddle0_001_011Regions (![0, 1, 2, 2, 2, 1, 1] : Fin 7 → Fin 3)
      (![99, 99, 99, 0, 5, 2, 4] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable squarePULeftRegions saddle0_011_011Regions (![0, 1, 2, 2, 1, 1] : Fin 6 → Fin 3)
      (![99, 99, 99, 0, 2, 4] : Fin 6 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 0, 1, 2, 0, 0, 0, 1, 1, 2, 1, 0, 0, 0, 0, 2, 1] : Fin 18 → Fin 3)
      ![![0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 0, 0, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 2, 1] : Fin 18 → Fin 3)
      ![![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    turn3Curves saddle0_001_011Curves squarePULeftCurves saddle0_011_011Curves
    ![0, 1, 2, 3] ![0, 1, 2, 2]
    ![0, 1, 2, 1] ![0, 1, 2, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `squarePURight_eq` have the same seams and regions. -/
theorem squarePURight_eq :
    (DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 iso₁ isoV₁) : (DisCob.of _
        : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface turn4 =
      DisCob.ofSurface squarePURight ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 isoV₁ isoV₁) := by
  simp only [saddle₁_eq]
  unfold squarePURight turn4
  exact ofSurface_comp_eq
    (glueTable saddle1_001_101Regions turn4Regions (![0, 1, 0, 2, 0, 0, 1, 1, 2, 3]
        : Fin 10 → Fin 4)
      (![99, 99, 5, 99, 0, 1, 2, 3, 7, 99] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable squarePURightRegions saddle1_101_101Regions (![0, 1, 2, 3, 0, 0, 3, 1, 0, 2]
        : Fin 10 → Fin 4)
      (![99, 99, 99, 99, 0, 1, 2, 3, 5, 7] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 0, 1, 2, 3, 1, 1, 0, 1, 2, 3, 4, 1, 0, 4, 2, 3] : Fin 18 → Fin 5)
      ![![0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 1, 2, 3, 4, 1, 0, 4, 2, 3, 4, 1, 0, 4, 2, 3] : Fin 18 → Fin 5)
      ![![0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    saddle1_001_101Curves turn4Curves squarePURightCurves saddle1_101_101Curves
    ![0, 1, 2, 3] ![0, 1, 2, 3, 4, 5]
    ![0, 1, 2, 3] ![0, 1, 2, 3, 4, 5]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `squarePU` have the same seams and regions. -/
theorem squarePU :
    (DisCob.ofSurface squarePULeft : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface slideU =
      DisCob.ofSurface slideP ≫
        DisCob.ofSurface squarePURight := by
  unfold slideP slideU squarePULeft squarePURight
  exact ofSurface_comp_eq
    (glueTable squarePULeftRegions slideURegions (![0, 1, 2, 2, 1, 1, 3, 4, 5] : Fin 9 → Fin 6)
      (![99, 99, 99, 0, 2, 4, 99, 99, 99] : Fin 9 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable slidePRegions squarePURightRegions (![0, 1, 2, 4, 5, 1, 4, 5, 3] : Fin 9 → Fin 6)
      (![99, 99, 99, 99, 99, 0, 2, 7, 99] : Fin 9 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 1, 2, 3, 4, 2, 3, 4] : Fin 18 → Fin 5)
      ![![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 1, 1, 0, 0, 0, 4, 3, 3, 4, 2, 3, 4, 2, 3, 4] : Fin 18 → Fin 5)
      ![![0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 1, 1, 1, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    squarePULeftCurves slideUCurves slidePCurves squarePURightCurves
    ![0, 1, 2, 1] ![0, 1, 2, 2, 1, 3, 4, 5]
    ![0, 1, 2, 1, 3, 4] ![0, 1, 2, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.TurnP

end
