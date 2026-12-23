/-
Composites of surfaces of the cyclic closed third move: Last.
-/
import Canon.Lemmas.ClarkMorrisonWalker.CyclicMoveJoins

/-!
# Equal composites in the cyclic closed third move: Last

Composites of the surfaces of the move with equal seams and regions, checked by tables.
-/

noncomputable section

namespace ClarkMorrisonWalker.CyclicClosure.Last

open BarNatan CategoryTheory Sum Diagram Diagram.PD TableLabels

set_option synthInstance.maxSize 32768

variable {R : Type} [CommRing R] {ω : Rˣ}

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

/-- The regions of the saddle of frame 0 from `110` to `111`. -/
def saddle0_110_111Regions : PointLabelling
    (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ isoT₀) (dartJoin sameDart) (Fin 3) :=
  regionTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0]
    ![0, 1, 0, 1, 0, 2, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 2, 1, 1, 3, 1, 3, 1]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The boundary curves of the saddle of frame 0 from `110` to `111`. -/
def saddle0_110_111Curves : PointLabelling (frame₀.toCode.1.saddleMate frame₀.toCode.2 high₀ isoT₀)
    (fun _ _ => False) (Fin 4) :=
  curveTable ![0, 0, 1, 1, 2, 0, 0, 2, 1, 1, 0, 0, 0, 0, 1, 1, 3, 0, 0, 3, 1, 1, 0, 0]
    ![0, 1, 0, 1, 0, 2, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 0, 2, 1, 1, 3, 1, 3, 1]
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

/-- The two composites of `highT` have the same seams and regions. -/
theorem highT :
    (DisCob.ofSurface birthEdge : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of _) ≫
        DisCob.ofSurface (frame₁.toCode.1.saddleSurface frame₁.toCode.2 isoV₁ isoT₁) =
      DisCob.ofSurface (frame₀.toCode.1.saddleSurface frame₀.toCode.2 high₀ isoT₀) ≫
        DisCob.ofSurface slideT := by
  simp only [saddle₀_eq, saddle₁_eq]
  unfold birthEdge slideT
  exact ofSurface_comp_eq
    (glueTable birthEdgeRegions saddle1_101_111Regions (![0, 1, 2, 3, 4, 3, 2, 1, 3, 4, 1]
        : Fin 11 → Fin 5)
      (![99, 99, 99, 99, 99, 7, 0, 1, 2, 3, 5] : Fin 11 → ℕ) (by decide +kernel)
          (by decide +kernel) (by decide +kernel))
    (glueTable saddle0_110_111Regions slideTRegions (![0, 1, 2, 0, 0, 1, 1, 2, 3, 4]
        : Fin 10 → Fin 5)
      (![99, 99, 99, 0, 1, 2, 3, 4, 99, 99] : Fin 10 → ℕ) (by decide +kernel) (by decide +kernel)
          (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 1, 2, 0, 0, 2, 1] : Fin 18 → Fin 3)
      ![![0, 1, 0, 0, 0, 0, 0, 0, 2, 1, 1, 1, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 2, 2, 1, 1, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (seamTable (![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 2, 1] : Fin 18 → Fin 3)
      ![![0, 1, 0, 0, 0, 0, 1, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0],
        ![0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 2, 1, 0, 0, 0, 0, 1, 1]]
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    birthEdgeCurves saddle1_101_111Curves saddle0_110_111Curves slideTCurves
    ![0, 1, 2, 2, 1, 3, 4, 5] ![0, 1, 2, 3, 4, 4]
    ![0, 1, 2, 2] ![0, 1, 2, 3, 4, 4, 3, 5, 6, 2]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end ClarkMorrisonWalker.CyclicClosure.Last

end
