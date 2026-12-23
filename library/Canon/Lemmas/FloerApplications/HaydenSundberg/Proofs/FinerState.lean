/-
States in a finer unit.
-/
import Canon.Lemmas.Knot.PolygonChain.Isotopy

/-!
# States in a finer unit

The placed cores are given in the unit `1/200000` and the polygons along their images in the unit
`1/4000000000`, twenty thousand times finer.

## Main definitions and results

* `FarFloer.HaydenSundberg.finerState`, `FarFloer.HaydenSundberg.polyLink_finerState`.
-/

open Knot Knot.PolygonChain

noncomputable section

namespace FarFloer.HaydenSundberg

/-- A state in a unit twenty thousand times finer. -/
def finerState (S : List (List Point)) : List (List Point) :=
  S.map (List.map fun p => (20000 * p.1, 20000 * p.2.1, 20000 * p.2.2))

/-- A finer state in the finer unit is the state. -/
theorem polyLink_finerState (S : List (List Point)) :
    polyLink 2 (1 / 4000000000) (finerState S) = polyLink 2 (1 / 200000) S := by
  funext i
  have h : (finerState S).getD i [] =
      (S.getD i []).map fun p => (20000 * p.1, 20000 * p.2.1, 20000 * p.2.2) :=
    List.getD_map (l := S) (d := []) (n := (i : ℕ))
      (f := List.map fun p : Point => (20000 * p.1, 20000 * p.2.1, 20000 * p.2.2))
  simp only [polyLink, h, List.map_map]
  refine List.map_congr_left fun p _ => ?_
  ext l
  fin_cases l <;> simp [point] <;> ring

end FarFloer.HaydenSundberg
