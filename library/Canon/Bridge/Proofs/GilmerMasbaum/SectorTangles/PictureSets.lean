/-
The sets in the window round a hole along which the flat pictures of the lollipops and sticks run.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.Pictures
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PetalNet

/-!
# The sets of lollipops and sticks

A lollipop below the hole is a tangle at the legs of a petal with the strands of the petal and
the lines down to the lower edge; one above the hole is the same hung from the upper edge; a
stick is a tangle of the strip round the hole with the lines to both edges.

## Main definitions

* `GilmerMasbaum.lowerSet`, `GilmerMasbaum.upperSet`, `GilmerMasbaum.stickSet`
-/

noncomputable section

open Set
open Canon.BHMVPlanar (petalStrand mirror netHeight sectorMap)

namespace GilmerMasbaum

/-- A lollipop below the hole: the tangle `T` at the legs of a petal of colour `e`, the strands of
the petal and the lines of `c` strands down to the lower edge. -/
def lowerSet (e c : ℕ) (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  T ∪ (⋃ i, petalStrand ![e] 0 i) ∪ strandLines c (Icc (-24) (-2))

/-- A lollipop above the hole: the tangle `T`, the strands of a petal turned upside down and the
lines of `c` strands up to the upper edge. -/
def upperSet (e c : ℕ) (T : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  T ∪ mirror (netHeight 1) '' (⋃ i, petalStrand ![e] 0 i) ∪ strandLines c (Icc 9 24)

/-- A stick: the tangle `W` of the strip round the hole with the lines of `c` strands to both
edges. -/
def stickSet (c : ℕ) (W : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  sectorMap '' W ∪ strandLines c (Icc (-24) (-2)) ∪ strandLines c (Icc 9 24)

end GilmerMasbaum

end
