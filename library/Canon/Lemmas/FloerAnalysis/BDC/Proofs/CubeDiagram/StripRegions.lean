/-
Two regions at a crossing of a layout in strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSheets

/-!
# The square at a crossing and its neighbours

The square at a crossing lies over the part of the discs of the two stubs on the over strand
before the under strand: on both sheets inside the smaller disc, where it branches at the end of
the gap, and on the sheet not taken by the lift of the smaller loop in the rest of the larger.
Across one of its sides lies a square over the part of these discs beyond the under strand, above
the over strand on one sheet and below it on the other, joined along that strand.

## Main definitions

* `FloerAnalysis.BDC.StripLayout.squareSet`, `FloerAnalysis.BDC.StripLayout.sideSet`: the two
  regions.
-/

open Set Topology BranchedCover.BridgeModel

noncomputable section

namespace FloerAnalysis.BDC

namespace StripModel

variable {n : ℕ} (e : ℤˣ)

/-- Before the under strand inside the disc of the stub after the gap. -/
def westInner : Set ℂ :=
  {z | z.re < 0 ∧ z ∈ openRectangle (discSides (UpperRole.east : UpperRole 0))}

/-- Before the under strand inside the disc of the stub after the crossing, below its bend, off
the upper arcs. -/
def westOuter (n : ℕ) : Set ℂ :=
  {z | z.re < 0 ∧ z.im < 21 / 50 ∧ z ∈ upperInside e (.north : UpperRole n) ∧ z ∉ upperSet e n}

/-- Beyond the under strand inside the disc of the stub after the gap, above that stub. -/
def eastHigh : Set ℂ :=
  {z | 0 < z.re ∧ 0 < z.im ∧ z ∈ openRectangle (discSides (UpperRole.east : UpperRole 0))}

/-- Beyond the under strand inside the disc of the stub after the crossing, below the over
strand. -/
def eastLow (n : ℕ) : Set ℂ :=
  {z | 0 < z.re ∧ z.im < 0 ∧ z ∈ upperInside e (.north : UpperRole n)}

end StripModel

namespace StripLayout

open StripModel

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s : Fin 2 → C(L.data.upperOff, Y))

/-- The points on one sheet over a set of a strip. -/
def liftSet (i : Fin 2) (x : X) (A : Set ℂ) : Set Y :=
  L.onSheet s i x '' (A \ upperSet (L.turn x) (L.num x))

/-- The square at a crossing. -/
def squareSet (x : X) : Set Y :=
  π ⁻¹' (L.stripPoint x '' westInner) ∪
    L.liftSet s (parity (L.num x + 1)) x (westOuter (L.turn x) (L.num x))

/-- The square across a side of the square at a crossing. -/
def sideSet (x : X) : Set Y :=
  L.liftSet s (parity (L.num x)) x eastHigh ∪
    L.liftSet s (parity (L.num x + 1)) x (eastLow (L.turn x) (L.num x)) ∪
      (π ⁻¹' (L.stripPoint x '' {z | z.im = 0 ∧ z.re ∈ Ioo 0 2}) ∩
        closure (L.liftSet s (parity (L.num x)) x eastHigh))

end StripLayout

end FloerAnalysis.BDC

end
