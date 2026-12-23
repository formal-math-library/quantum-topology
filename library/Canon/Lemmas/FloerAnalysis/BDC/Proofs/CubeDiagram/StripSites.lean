/-
The named crossings next to the crossing of a layout in strips.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.StripSheets

/-!
# The crossings at a site

The corners of the square at a crossing of a layout, the two further corners of the square across
its side, and the crossings beyond these corners on the lower circles through them: the branch
point at the end of the lower arc through the crossing and a point of the bend.

## Main definitions

* `FloerAnalysis.BDC.StripModel.sitePlace`, `FloerAnalysis.BDC.StripLayout.sitePoint`.
-/

open Set BranchedCover.BridgeModel Function

noncomputable section

namespace FloerAnalysis.BDC

namespace StripModel

/-- The places of the named crossings. -/
def sitePlace : Fin 8 → ℂ :=
  ![⟨0, -(2 / 5)⟩, ⟨0, 67 / 160⟩, ⟨0, 7 / 20⟩, ⟨0, -(9 / 20)⟩, ⟨11 / 5, 0⟩, ⟨23 / 10, 0⟩, ⟨0, -1⟩,
    ⟨0, 9 / 20⟩]

end StripModel

namespace StripLayout

open StripModel

/-- The sheets of the named crossings off the upper arcs. -/
def siteSheet (n : ℕ) : Fin 8 → Fin 2 :=
  ![parity n, parity (n + 1), parity n, parity (n + 1), parity n, parity (n + 1), parity n,
    parity (n + 1)]

variable {g : ℕ} {X : Type} (L : StripLayout g X) {Y : Type*} [TopologicalSpace Y]
  (π : Y → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (s : Fin 2 → C(L.data.upperOff, Y))

/-- The named crossings. -/
def sitePoint (x : X) (i : Fin 8) : Y :=
  haveI : Nonempty Y := ⟨s 0 ⟨pole, L.pole_mem_upperOff⟩⟩
  if i = 6 then invFun π (L.stripPoint x (sitePlace i))
  else L.onSheet s (siteSheet (L.num x) i) x (sitePlace i)

theorem sitePoint_of_ne {x : X} {i : Fin 8} (hi : i ≠ 6) :
    L.sitePoint π s x i = L.onSheet s (siteSheet (L.num x) i) x (sitePlace i) :=
  if_neg hi

end StripLayout

end FloerAnalysis.BDC

end
