/-
Composites of surfaces of the cyclic closed third move: Isotopy.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins

/-!
# Equal composites in the cyclic closed third move: Isotopy

Composites of the surfaces of the move with equal seams and regions, checked by tables.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.Isotopy

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The regions of the saddle of frame 0 from `001` to `101`. -/
def saddle0_001_101Regions : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 iso₀ isoV₀)
    (dartJoin sameDart) (Fin 4) :=
  regionTable ![0, 0, 1, 1, 2, 3, 0, 2, 1, 1, 0, 3, 0, 0, 1, 1, 2, 3, 0, 2, 1, 1, 0, 3]
    ![0, 2, 0, 2, 0, 0, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `001` to `101`. -/
def saddle0_001_101Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 iso₀ isoV₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 3, 0, 2, 1, 1, 0, 3, 0, 0, 1, 1, 2, 3, 0, 2, 1, 1, 0, 3]
    ![0, 2, 0, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 3, 3, 3, 1, 3, 3, 3, 1]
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

/-- The regions of the saddle of frame 1 from `001` to `011`. -/
def saddle1_001_011Regions : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 iso₁ isoU₁)
    (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 3, 1, 1, 1, 1, 4, 2, 4, 2, 1, 4, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `001` to `011`. -/
def saddle1_001_011Curves : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 iso₁ isoU₁)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 3, 1, 1, 1, 1, 1, 1, 2, 1, 1, 0, 1, 1, 3, 3, 3, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `011` to `111`. -/
def saddle0_011_111Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 isoU₀ isoT₀) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 4, 3, 4, 3, 4, 2, 1, 1, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `011` to `111`. -/
def saddle0_011_111Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 isoU₀ isoT₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 0, 3, 1, 1, 0, 0]
    ![0, 2, 0, 2, 0, 2, 1, 1, 1, 1, 1, 1, 3, 1, 1, 1, 0, 1, 1, 1, 3, 3, 3, 3]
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

/-- The regions of the saddle of frame 1 from `101` to `111`. -/
def saddle1_101_111Regions : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 isoV₁ isoT₁) (dartJoin sameDart) (Fin 5) :=
  regionTable ![0, 1, 2, 3, 2, 4, 4, 2, 3, 2, 1, 0, 0, 1, 2, 3, 2, 4, 4, 2, 3, 2, 1, 0]
    ![0, 0, 0, 0, 1, 0, 1, 3, 1, 1, 1, 1, 3, 3, 3, 3, 1, 4, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `101` to `111`. -/
def saddle1_101_111Curves : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 isoV₁ isoT₁)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 1, 2, 3, 2, 4, 4, 2, 3, 2, 1, 0, 0, 1, 2, 3, 2, 5, 5, 2, 3, 2, 1, 0]
    ![0, 0, 0, 0, 1, 0, 1, 3, 1, 1, 1, 1, 3, 3, 3, 3, 1, 0, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two composites of `squarePV` have the same seams and regions. -/
theorem squarePV :
    (DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 iso₀ isoV₀) : (DisCob.of _
        : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface slideV =
      DisCob.ofSurface slideP ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 iso₁ isoU₁) := by
  simp only [saddle₀_eq, saddle₁_eq]
  unfold slideP slideV
  exact ofSurface_comp_eq
    (glueTable saddle0_001_101Regions slideVRegions (![0, 1, 1, 2, 0, 0, 1, 1, 2, 3]
        : Fin 10 → Fin 4)
      (![99, 99, 4, 99, 0, 1, 2, 3, 5, 99] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable slidePRegions saddle1_001_011Regions (![0, 1, 2, 3, 3, 1, 3, 1] : Fin 8 → Fin 4)
      (![99, 99, 99, 99, 7, 0, 2, 5] : Fin 8 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 2, 2] : Fin 18 → Fin 3)
      ![![0, 0, 0, 0, 1, 1, 1, 2, 1, 1, 2, 2, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 1, 1, 0, 0, 0, 0, 0, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 1, 1, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2] : Fin 18 → Fin 3)
      ![![0, 0, 0, 0, 1, 1, 0, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 2, 2, 0, 0, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    saddle0_001_101Curves slideVCurves slidePCurves saddle1_001_011Curves
    ![0, 1, 2, 3] ![0, 1, 2, 3, 4, 3, 5, 2]
    ![0, 1, 2, 1, 3, 4] ![0, 1, 2, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `squareUT` have the same seams and regions. -/
theorem squareUT :
    (DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 isoU₀ isoT₀) : (DisCob.of _
        : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface slideT =
      DisCob.ofSurface slideU ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 isoV₁ isoT₁) := by
  simp only [saddle₀_eq, saddle₁_eq]
  unfold slideT slideU
  exact ofSurface_comp_eq
    (glueTable saddle0_011_111Regions slideTRegions (![0, 1, 2, 0, 0, 1, 1, 2, 3, 4]
        : Fin 10 → Fin 5)
      (![99, 99, 99, 0, 1, 2, 3, 4, 99, 99] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable slideURegions saddle1_101_111Regions (![0, 1, 2, 3, 4, 3, 2, 1, 3, 4, 1]
        : Fin 11 → Fin 5)
      (![99, 99, 99, 99, 99, 7, 0, 1, 2, 3, 5] : Fin 11 → ℕ) (by decide +kernel)
          (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 1] : Fin 18 → Fin 3)
      ![![0, 0, 0, 0, 0, 1, 1, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 1, 2, 0, 0, 2, 1] : Fin 18 → Fin 3)
      ![![0, 0, 0, 0, 0, 1, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 1, 1, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    saddle0_011_111Curves slideTCurves slideUCurves saddle1_101_111Curves
    ![0, 1, 2, 2] ![0, 1, 2, 3, 4, 4, 3, 5, 6, 2]
    ![0, 1, 2, 2, 1, 3, 4, 5] ![0, 1, 2, 3, 4, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.Isotopy

end
