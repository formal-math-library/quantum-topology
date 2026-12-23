/-
Composites of surfaces of the cyclic closed third move: TurnT.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins

/-!
# Equal composites in the cyclic closed third move: TurnT

Composites of the surfaces of the move with equal seams and regions, checked by tables.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.TurnT

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The regions of `turn5`. -/
def turn5Regions : PointLabelling (seams₀₀ turn5Mate isoV₀ isoV₀) (dartJoin offTurn5) (Fin 6) :=
  regionTable ![0, 1, 2, 3, 3, 4, 0, 3, 3, 2, 1, 4, 5, 1, 2, 3, 3, 4, 5, 3, 3, 2, 1, 4]
    ![0, 0, 0, 0, 1, 0, 1, 3, 1, 1, 1, 1, 0, 3, 3, 4, 1, 3, 1, 3, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `turn5`. -/
def turn5Curves : PointLabelling (seams₀₀ turn5Mate isoV₀ isoV₀) (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 1, 2, 3, 3, 4, 0, 3, 3, 2, 1, 4, 5, 1, 2, 3, 3, 4, 5, 3, 3, 2, 1, 4]
    ![0, 0, 0, 0, 1, 0, 1, 3, 1, 1, 1, 1, 0, 3, 3, 1, 3, 3, 1, 1, 3, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `101` to `111`. -/
def saddle0_101_111Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 isoV₀ isoT₀) (dartJoin sameDart) (Fin 5) :=
  regionTable ![0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0]
    ![0, 0, 0, 0, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `101` to `111`. -/
def saddle0_101_111Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 isoV₀ isoT₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0, 0, 1, 2, 3, 5, 0, 0, 5, 3, 2, 1, 0]
    ![0, 0, 0, 0, 0, 3, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `squareVTLeft`. -/
def squareVTLeftRegions : PointLabelling (seams₀₀ squareVTLeftMate isoV₀ isoT₀)
    (dartJoin joinSquareVTLeft) (Fin 5) :=
  regionTable ![0, 1, 2, 3, 3, 4, 0, 3, 3, 2, 1, 4, 4, 1, 2, 3, 3, 4, 4, 3, 3, 2, 1, 4]
    ![0, 0, 0, 0, 1, 0, 1, 3, 1, 1, 1, 1, 3, 3, 3, 4, 4, 4, 4, 4, 4, 4, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `squareVTLeft`. -/
def squareVTLeftCurves : PointLabelling (seams₀₀ squareVTLeftMate isoV₀ isoT₀) (fun _ _ => False)
    (Fin 6) :=
  curveTable ![0, 1, 2, 3, 3, 4, 0, 3, 3, 2, 1, 4, 4, 1, 2, 3, 5, 4, 4, 5, 3, 2, 1, 4]
    ![0, 0, 0, 0, 1, 0, 1, 3, 1, 1, 1, 1, 3, 3, 3, 1, 0, 1, 1, 1, 3, 1, 1, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `111` to `111`. -/
def saddle0_111_111Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 isoT₀ isoT₀) (dartJoin sameDart) (Fin 5) :=
  regionTable ![0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0, 0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0]
    ![0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `111` to `111`. -/
def saddle0_111_111Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 isoT₀ isoT₀)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0, 0, 1, 2, 3, 5, 0, 0, 5, 3, 2, 1, 0]
    ![0, 0, 0, 0, 0, 2, 1, 1, 1, 1, 1, 1, 3, 3, 3, 3, 0, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 1 from `011` to `111`. -/
def saddle1_011_111Regions : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 isoU₁ isoT₁) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1, 4, 3, 4, 3, 1, 4, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `011` to `111`. -/
def saddle1_011_111Curves : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 isoU₁ isoT₁)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1, 1, 1, 3, 1, 1, 0, 1, 1, 3, 3, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `turn6`. -/
def turn6Regions : PointLabelling (seams₁₁ turn6Mate isoT₁ isoT₁) (dartJoin offTurn6) (Fin 6) :=
  regionTable ![0, 1, 2, 3, 2, 4, 4, 2, 3, 2, 1, 0, 0, 1, 5, 3, 5, 4, 4, 5, 3, 5, 1, 0]
    ![0, 0, 0, 0, 1, 0, 1, 1, 1, 3, 1, 1, 3, 4, 0, 3, 1, 4, 1, 1, 1, 3, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `turn6`. -/
def turn6Curves : PointLabelling (seams₁₁ turn6Mate isoT₁ isoT₁) (fun _ _ => False) (Fin 8) :=
  curveTable ![0, 1, 2, 3, 2, 4, 4, 2, 3, 2, 1, 0, 0, 5, 6, 3, 6, 7, 7, 6, 3, 6, 5, 0]
    ![0, 0, 0, 0, 1, 0, 1, 1, 1, 3, 1, 1, 3, 0, 0, 3, 1, 0, 1, 1, 1, 3, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `squareVTRight`. -/
def squareVTRightRegions : PointLabelling (seams₁₁ squareVTRightMate isoU₁ isoT₁)
    (dartJoin joinSquareVTRight) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 3, 1, 3, 2, 2, 3, 1, 3, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 2, 1, 3, 1, 1, 4, 4, 0, 4, 1, 4, 4, 1, 4, 3, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `squareVTRight`. -/
def squareVTRightCurves : PointLabelling (seams₁₁ squareVTRightMate isoU₁ isoT₁) (fun _ _ => False)
    (Fin 6) :=
  curveTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 3, 4, 1, 4, 5, 5, 4, 1, 4, 3, 0]
    ![0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 3, 3, 1, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 1 from `111` to `111`. -/
def saddle1_111_111Regions : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 isoT₁ isoT₁) (dartJoin sameDart) (Fin 5) :=
  regionTable ![0, 1, 2, 3, 2, 4, 4, 2, 3, 2, 1, 0, 0, 1, 2, 3, 2, 4, 4, 2, 3, 2, 1, 0]
    ![0, 0, 0, 0, 1, 0, 1, 2, 1, 1, 1, 1, 3, 3, 3, 3, 1, 4, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `111` to `111`. -/
def saddle1_111_111Curves : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 isoT₁ isoT₁)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 1, 2, 3, 2, 4, 4, 2, 3, 2, 1, 0, 0, 1, 2, 3, 2, 5, 5, 2, 3, 2, 1, 0]
    ![0, 0, 0, 0, 1, 0, 1, 2, 1, 1, 1, 1, 3, 3, 3, 3, 1, 0, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `slideT`. -/
def slideTRegions : PointLabelling (seams₀₁ slideTMate isoT₀ isoT₁) (dartJoin sameArc₀₁) (Fin 7) :=
  regionTable ![0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0, 4, 3, 5, 6, 5, 2, 2, 5, 6, 5, 3, 4]
    ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 3, 4, 4, 0, 0, 1, 4, 4, 1, 1, 3, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideT`. -/
def slideTCurves : PointLabelling (seams₀₁ slideTMate isoT₀ isoT₁) (fun _ _ => False) (Fin 10) :=
  curveTable ![0, 1, 2, 3, 4, 0, 0, 4, 3, 2, 1, 0, 5, 6, 7, 8, 7, 9, 9, 7, 8, 7, 6, 5]
    ![0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 3, 0, 0, 0, 0, 1, 0, 1, 1, 1, 3, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of `slideV`. -/
def slideVRegions : PointLabelling (seams₀₁ slideVMate isoV₀ isoU₁) (dartJoin sameArc₀₁) (Fin 6) :=
  regionTable ![0, 1, 2, 3, 3, 4, 0, 3, 3, 2, 1, 4, 3, 3, 5, 5, 5, 2, 2, 5, 5, 5, 3, 3]
    ![0, 0, 0, 0, 1, 0, 1, 3, 1, 1, 1, 1, 2, 4, 0, 2, 1, 4, 4, 2, 1, 1, 4, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideV`. -/
def slideVCurves : PointLabelling (seams₀₁ slideVMate isoV₀ isoU₁) (fun _ _ => False) (Fin 8) :=
  curveTable ![0, 1, 2, 3, 3, 4, 0, 3, 3, 2, 1, 4, 5, 5, 6, 6, 6, 7, 7, 6, 6, 6, 5, 5]
    ![0, 0, 0, 0, 1, 0, 1, 3, 1, 1, 1, 1, 0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two composites of `squareVTLeft_eq` have the same seams and regions. -/
theorem squareVTLeft_eq :
    (DisCob.ofSurface turn5 : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 isoV₀ isoT₀) =
      DisCob.ofSurface squareVTLeft ≫
        DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 isoT₀ isoT₀) := by
  simp only [saddle₀_eq]
  unfold squareVTLeft turn5
  exact ofSurface_comp_eq
    (glueTable turn5Regions saddle0_101_111Regions (![0, 1, 2, 3, 4, 4, 4, 1, 2, 3, 3]
        : Fin 11 → Fin 5)
      (![99, 99, 99, 99, 99, 0, 5, 1, 2, 3, 4] : Fin 11 → ℕ) (by decide +kernel)
          (by decide +kernel) (by decide +kernel))
    (glueTable squareVTLeftRegions saddle0_111_111Regions (![0, 1, 2, 3, 4, 4, 1, 2, 3, 3]
        : Fin 10 → Fin 5)
      (![99, 99, 99, 99, 99, 0, 1, 2, 3, 4] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 1, 1, 2, 3, 4, 0, 2, 2, 2, 3, 4, 0, 2, 0, 0, 3, 4] : Fin 18 → Fin 5)
      ![![0, 0, 1, 0, 0, 0, 1, 1, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 1, 1, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 1, 2, 3, 4, 0, 2, 0, 0, 3, 4, 0, 2, 0, 0, 3, 4] : Fin 18 → Fin 5)
      ![![0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    turn5Curves saddle0_101_111Curves squareVTLeftCurves saddle0_111_111Curves
    ![0, 1, 2, 3, 4, 5] ![0, 1, 2, 3, 4, 4]
    ![0, 1, 2, 3, 4, 3] ![0, 1, 2, 3, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `squareVTRight_eq` have the same seams and regions. -/
theorem squareVTRight_eq :
    (DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 isoU₁ isoT₁) : (DisCob.of _
        : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface turn6 =
      DisCob.ofSurface squareVTRight ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 isoT₁ isoT₁) := by
  simp only [saddle₁_eq]
  unfold squareVTRight turn6
  exact ofSurface_comp_eq
    (glueTable saddle1_011_111Regions turn6Regions (![0, 1, 2, 0, 0, 1, 1, 2, 3] : Fin 9 → Fin 4)
      (![99, 99, 99, 0, 1, 2, 3, 5, 99] : Fin 9 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable squareVTRightRegions saddle1_111_111Regions (![0, 1, 2, 3, 0, 0, 3, 1, 2]
        : Fin 9 → Fin 4)
      (![99, 99, 99, 99, 0, 1, 2, 3, 5] : Fin 9 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 1, 2, 1, 0, 0, 0, 2] : Fin 18 → Fin 3)
      ![![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 2, 0, 1, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 2, 2, 1, 0, 0, 0, 2] : Fin 18 → Fin 3)
      ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 2, 2, 1, 1, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    saddle1_011_111Curves turn6Curves squareVTRightCurves saddle1_111_111Curves
    ![0, 1, 2, 2] ![0, 1, 2, 3, 4, 1, 5, 4]
    ![0, 1, 2, 0, 3, 2] ![0, 1, 2, 3, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `squareVT` have the same seams and regions. -/
theorem squareVT :
    (DisCob.ofSurface squareVTLeft : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface slideT =
      DisCob.ofSurface slideV ≫
        DisCob.ofSurface squareVTRight := by
  unfold slideT slideV squareVTLeft squareVTRight
  exact ofSurface_comp_eq
    (glueTable squareVTLeftRegions slideTRegions (![0, 1, 2, 3, 4, 4, 1, 2, 3, 3, 5, 6]
        : Fin 12 → Fin 7)
      (![99, 99, 99, 99, 99, 0, 1, 2, 3, 4, 99, 99] : Fin 12 → ℕ) (by decide +kernel)
          (by decide +kernel) (by decide +kernel))
    (glueTable slideVRegions squareVTRightRegions (![0, 1, 2, 3, 4, 6, 3, 6, 2, 5] : Fin 10 → Fin 7)
      (![99, 99, 99, 99, 99, 99, 0, 2, 5, 99] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 1, 1, 2, 2, 0, 0, 2, 0, 0, 2, 0, 3, 4, 0, 0, 4, 3] : Fin 18 → Fin 5)
      ![![0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 1, 2, 2, 0, 0, 0, 0, 0, 4, 4, 3, 4, 0, 0, 4, 3] : Fin 18 → Fin 5)
      ![![0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 1, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    squareVTLeftCurves slideTCurves slideVCurves squareVTRightCurves
    ![0, 1, 2, 3, 4, 3] ![0, 1, 2, 3, 4, 4, 3, 5, 6, 2]
    ![0, 1, 2, 3, 4, 3, 5, 2] ![0, 1, 2, 0, 3, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.TurnT

end
