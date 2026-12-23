/-
Composites of surfaces of the cyclic closed third move: StraightHigh.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins

/-!
# Equal composites in the cyclic closed third move: StraightHigh

Composites of the surfaces of the move with equal seams and regions, checked by tables.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.StraightHigh

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- The regions of `slideCircle`. -/
def slideCircleRegions : PointLabelling (seams₀₁ slideCircleMate straight₀ circ₁)
    (dartJoin sameArc₀₁) (Fin 4) :=
  regionTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 2, 2, 3, 3, 3, 2, 2, 3, 3, 3, 2, 2]
    ![0, 0, 0, 1, 3, 3, 1, 1, 2, 1, 1, 1, 4, 2, 0, 2, 1, 4, 4, 2, 1, 1, 2, 4]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of `slideCircle`. -/
def slideCircleCurves : PointLabelling (seams₀₁ slideCircleMate straight₀ circ₁) (fun _ _ => False)
    (Fin 6) :=
  curveTable ![0, 1, 2, 2, 2, 1, 0, 2, 2, 2, 1, 1, 3, 3, 4, 4, 4, 5, 5, 4, 4, 4, 3, 3]
    ![0, 0, 0, 1, 3, 3, 1, 1, 2, 1, 1, 1, 0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 1 from `010` to `110`. -/
def saddle1_010_110Regions : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 circ₁ high₁) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1, 4, 3, 4, 3, 1, 4, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `010` to `110`. -/
def saddle1_010_110Curves : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 circ₁ high₁)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 3, 3, 4, 4, 4, 5, 5, 4, 4, 4, 3, 3]
    ![0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1, 0, 3, 0, 3, 1, 0, 1, 2, 1, 1, 1, 1]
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

/-- The regions of the saddle of frame 1 from `100` to `110`. -/
def saddle1_100_110Regions : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 straight₁ high₁) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0]
    ![0, 1, 0, 1, 1, 0, 1, 3, 2, 1, 2, 1, 3, 1, 3, 1, 1, 4, 1, 2, 2, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `100` to `110`. -/
def saddle1_100_110Curves : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 straight₁ high₁) (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 3, 3, 1, 1, 1, 0, 0]
    ![0, 1, 0, 1, 1, 0, 1, 3, 2, 1, 2, 1, 3, 1, 3, 1, 1, 0, 1, 2, 2, 1, 2, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The regions of the saddle of frame 0 from `100` to `101`. -/
def saddle0_100_101Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 straight₀ isoV₀) (dartJoin sameDart) (Fin 4) :=
  regionTable ![0, 1, 2, 2, 3, 1, 0, 3, 2, 2, 1, 1, 0, 1, 2, 2, 3, 1, 0, 3, 2, 2, 1, 1]
    ![0, 0, 0, 1, 0, 1, 1, 1, 2, 1, 1, 2, 3, 3, 3, 1, 3, 1, 1, 1, 3, 1, 1, 3]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `100` to `101`. -/
def saddle0_100_101Curves : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 straight₀ isoV₀) (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 1, 2, 2, 3, 1, 0, 3, 2, 2, 1, 1, 0, 1, 2, 2, 3, 1, 0, 3, 2, 2, 1, 1]
    ![0, 0, 0, 1, 0, 1, 1, 1, 2, 1, 1, 2, 3, 3, 3, 1, 3, 1, 1, 1, 3, 1, 1, 3]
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

/-- The regions of the saddle of frame 1 from `010` to `011`. -/
def saddle1_010_011Regions : PointLabelling
    (frame₁.toCode.1.saddleMate frame₁.toCode.2 circ₁ isoU₁) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0]
    ![0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1, 4, 2, 4, 2, 1, 4, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 1 from `010` to `011`. -/
def saddle1_010_011Curves : PointLabelling (frame₁.toCode.1.saddleMate frame₁.toCode.2 circ₁ isoU₁)
    (fun _ _ => False) (Fin 6) :=
  curveTable ![0, 0, 1, 1, 1, 2, 2, 1, 1, 1, 0, 0, 3, 3, 4, 4, 4, 5, 5, 4, 4, 4, 3, 3]
    ![0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1, 0, 2, 0, 2, 1, 0, 1, 2, 1, 1, 1, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The two composites of `straightHigh` have the same seams and regions. -/
theorem straightHigh :
    (DisCob.ofSurface slideCircle : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 circ₁ high₁) =
      DisCob.ofSurface slideS ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 straight₁ high₁) := by
  simp only [saddle₁_eq]
  unfold slideCircle slideS
  exact ofSurface_comp_eq
    (glueTable slideCircleRegions saddle1_010_110Regions (![0, 1, 2, 3, 2, 3, 2] : Fin 7 → Fin 4)
      (![99, 99, 99, 99, 0, 2, 5] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable slideSRegions saddle1_100_110Regions (![0, 1, 2, 3, 3, 2, 3, 2] : Fin 8 → Fin 4)
      (![99, 99, 99, 99, 3, 0, 2, 5] : Fin 8 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0] : Fin 18 → Fin 3)
      ![![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 1, 0, 0, 0, 2, 2, 2, 2, 0, 0, 2, 2, 0, 0, 0, 0] : Fin 18 → Fin 3)
      ![![0, 0, 1, 1, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 0, 0, 1, 1, 0, 0, 0, 0]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    slideCircleCurves saddle1_010_110Curves slideSCurves saddle1_100_110Curves
    ![0, 1, 2, 2, 3, 2] ![0, 1, 2, 0, 1, 2]
    ![0, 1, 2, 2, 3, 4] ![0, 1, 2, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The two composites of `straightV` have the same seams and regions. -/
theorem straightV :
    (DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 straight₀ isoV₀) :
        (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface slideV =
      DisCob.ofSurface slideCircle ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 circ₁ isoU₁) := by
  simp only [saddle₀_eq, saddle₁_eq]
  unfold slideCircle slideV
  exact ofSurface_comp_eq
    (glueTable saddle0_100_101Regions slideVRegions (![0, 1, 2, 2, 0, 1, 2, 2, 1, 3]
        : Fin 10 → Fin 4)
      (![99, 99, 99, 4, 0, 1, 2, 3, 5, 99] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (glueTable slideCircleRegions saddle1_010_011Regions (![0, 1, 2, 3, 2, 3, 2] : Fin 7 → Fin 4)
      (![99, 99, 99, 99, 0, 2, 5] : Fin 7 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 2] : Fin 18 → Fin 3)
      ![![0, 0, 1, 1, 0, 0, 1, 1, 2, 2, 1, 2, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 1, 0, 0, 0, 0, 0, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2] : Fin 18 → Fin 3)
      ![![0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    saddle0_100_101Curves slideVCurves slideCircleCurves saddle1_010_011Curves
    ![0, 1, 2, 3] ![0, 1, 2, 3, 4, 3, 5, 2]
    ![0, 1, 2, 2, 3, 2] ![0, 1, 2, 0, 1, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.StraightHigh

end
