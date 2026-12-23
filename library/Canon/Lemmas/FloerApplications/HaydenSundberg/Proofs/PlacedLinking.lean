/-
The polygons along the two carried parallels of each core do not link.
-/
import Canon.Lemmas.FloerApplications.HaydenSundberg.Proofs.ImagePolygons
import Canon.Lemmas.FloerApplications.HaydenSundberg.RegularCheck

/-!
# The linking of the carried parallels

For each side and each core the perturbed polygons along the carried parallels `K - ν` and `K + ν`
form an embedded link with a regular projection, and the signs of the crossings at which the first
passes over the second sum to zero.

## Main results

* `FarFloer.HaydenSundberg.embedded_perturbedPair`,
  `FarFloer.HaydenSundberg.isGeneric_perturbedPair`,
  `FarFloer.HaydenSundberg.crossingSum_perturbedPair`.
-/

open Knot.PolygonChain

namespace FarFloer.HaydenSundberg

set_option maxRecDepth 100000 in
private theorem unlinkedB_band₀ :
    unlinkedB (perturbedPolygon 0 (-1) 0) (perturbedPolygon 0 1 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem unlinkedB_band₁ :
    unlinkedB (perturbedPolygon 0 (-1) 1) (perturbedPolygon 0 1 1) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem unlinkedB_arch₀ :
    unlinkedB (perturbedPolygon 1 (-1) 0) (perturbedPolygon 1 1 0) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
private theorem unlinkedB_arch₁ :
    unlinkedB (perturbedPolygon 1 (-1) 1) (perturbedPolygon 1 1 1) = true := by
  decide +kernel

/-- The checks of the four pairs. -/
private theorem check_perturbedPair (s i : Fin 2) :
    unlinkedB (perturbedPolygon s (-1) i) (perturbedPolygon s 1 i) = true :=
  match s, i with
  | 0, 0 => unlinkedB_band₀
  | 0, 1 => unlinkedB_band₁
  | 1, 0 => unlinkedB_arch₀
  | 1, 1 => unlinkedB_arch₁

/-- **The two carried parallels of a core form an embedded polygonal link.** -/
theorem embedded_perturbedPair (s i : Fin 2) {r : ℝ} (hr : 0 < r) :
    (polyLink 2 r [perturbedPolygon s (-1) i, perturbedPolygon s 1 i]).Embedded :=
  have h := of_unlinkedB (check_perturbedPair s i)
  h.2.1.embedded hr rfl h.1

/-- **Their projection is regular.** -/
theorem isGeneric_perturbedPair (s i : Fin 2) :
    IsGeneric [perturbedPolygon s (-1) i, perturbedPolygon s 1 i] :=
  (of_unlinkedB (check_perturbedPair s i)).2.1.isGeneric

/-- **The signs of the crossings of the two carried parallels of a core sum to zero.** -/
theorem crossingSum_perturbedPair (s i : Fin 2) :
    crossingSum (perturbedPolygon s (-1) i) (perturbedPolygon s 1 i) = 0 :=
  (of_unlinkedB (check_perturbedPair s i)).2.2

end FarFloer.HaydenSundberg
