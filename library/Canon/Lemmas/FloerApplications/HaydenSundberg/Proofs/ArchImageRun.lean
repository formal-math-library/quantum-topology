/-
A checked run from the polygons along the carried cores on side 1.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImagePolygons
import Canon.Lemmas.FloerApplications.HaydenSundberg.RunBlocks
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.PlacedCoresRun
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.FinerState

/-!
# The run on side `1`

Checked triangle moves carry the polygons along the images of the lower parallels on side `1`
to the triangles at the end of
the run of the placed cores, in the finer unit.

## Main results

* `FarFloer.HaydenSundberg.archImage_run`.
-/

open Knot Knot.PolygonChain

namespace FarFloer.HaydenSundberg

/-- The checked moves from the polygons along the images on side `1` to two triangles. -/
def archImageSteps : List Step := [
  .delete 0 0, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 3, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 5, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 4, .delete 0 5, .delete 0 2, .delete 0 2,
  .delete 0 6, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 5, .delete 0 4,
  .delete 0 2, .delete 0 5, .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 4, .delete 0 2,
  .delete 0 2, .delete 0 2, .delete 0 2, .delete 0 3, .delete 0 13, .delete 0 3, .delete 0 2,
  .delete 0 7, .delete 0 12, .delete 0 3, .delete 0 6, .delete 0 16, .delete 0 3, .delete 1 0,
  .delete 1 2, .delete 1 2, .delete 1 4, .delete 1 3, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 3, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 3, .delete 1 2, .delete 1 3, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 4, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 3, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 3, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 3, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 3, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 4, .delete 1 4, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 3, .delete 1 2, .delete 1 3, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 4, .delete 1 2, .delete 1 2, .delete 1 5,
  .delete 1 2, .delete 1 5, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 3,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 6, .delete 1 2, .delete 1 2, .delete 1 4, .delete 1 3, .delete 1 3, .delete 1 2,
  .delete 1 8, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 2,
  .delete 1 2, .delete 1 8, .delete 1 2, .delete 1 4, .delete 1 2, .delete 1 3, .delete 1 12,
  .delete 1 2, .delete 1 2, .delete 1 2, .delete 1 10, .delete 1 3, .delete 1 2, .delete 1 12,
  .delete 1 2, .delete 1 2, .delete 1 27, .delete 1 2, .delete 1 27, .delete 1 0, .delete 1 26,
  .delete 1 23, .delete 1 2, .delete 1 23, .delete 1 22, .delete 1 21, .delete 1 0, .delete 1 13,
  .delete 1 5, .delete 1 12, .delete 1 5, .delete 1 7, .delete 1 7, .delete 0 6, .delete 0 2,
  .delete 0 15, .delete 0 2, .delete 0 13, .insert 1 5 (645358849159, 4483122738961, -27417709494),
  .insert 0 6 (83419040943, 2523137281277, -23), .delete 0 0, .delete 1 0,
  .insert 1 8 (1399388905759, 3201230048062, -8700143710),
  .insert 0 8 (624818586387, 3886885987460, -12277108736), .delete 0 14, .delete 0 1, .delete 0 12,
  .delete 1 0, .delete 1 2, .delete 1 3, .delete 1 4, .delete 1 3, .delete 1 7, .delete 1 2,
  .delete 1 7, .delete 1 6, .delete 1 0, .delete 0 11,
  .insert 1 1 (706591144054, 3782786281098, -35255485214), .delete 1 5,
  .insert 0 10 (1399036854715, 3199999799927, -26854348740), .delete 0 0,
  .insert 1 3 (1570374922470, 1760440980565, -90),
  .insert 1 2 (1643917389669, 9102771409421, 4219516010),
  .insert 0 1 (1370548561035, 3368283800457, 13196446754), .delete 0 0, .delete 1 0, .delete 1 3,
  .insert 0 7 (2817605084214, 8913085314928, 514840), .delete 0 11,
  .insert 1 0 (1106348761554, 8795710544650, -19468642922), .delete 1 5, .delete 0 2, .delete 0 9,
  .delete 1 4, .insert 1 1 (1335060868177, 3805424874121, -10478538569),
  .insert 0 2 (523374337168, 3525601756879, 3602422299), .delete 0 0, .delete 1 0,
  .insert 1 3 (1502961039809, 8263371852746, -410847053),
  .insert 0 0 (1372783858624, 3208483982264, 1200845913), .delete 0 9, .delete 0 5, .delete 0 4,
  .delete 0 3, .delete 0 3, .delete 0 2, .delete 0 3, .delete 1 0, .delete 1 0,
  .insert 0 1 (995592000000, 14199996600000, 4340000), .delete 0 1,
  .insert 1 1 (2045395340000, 6464495880000, -56256880000), .delete 1 1,
  .insert 0 1 (1200000260000, 840000600000, 340000), .delete 0 1,
  .insert 1 0 (1398628580000, 3200000240000, -40000180000), .delete 1 1,
  .insert 0 1 (260000, 3240000600000, 340000), .delete 0 1,
  .insert 1 0 (996072000000, 14200000600000, 340000), .delete 1 1,
  .insert 0 2 (497796130000, 8719998600000, 2340000), .delete 0 0,
  .insert 1 1 (1722011960000, 4832248060000, -48128530000), .delete 1 0]

set_option maxRecDepth 100000 in
/-- The moves on side `1` are checked. -/
theorem archImage_run :
    run archImageSteps (imagePolygons 1 (-1)) = some (finerState archMovedTriangles) :=
  eq_some_of_runsFastB (K := 60000000000000) (by decide +kernel)

end FarFloer.HaydenSundberg
