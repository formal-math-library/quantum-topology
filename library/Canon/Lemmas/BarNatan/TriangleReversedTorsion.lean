/-
The disks between the retracts of the triangles with the heights reversed.
-/
import Canon.Lemmas.BarNatan.ReidemeisterThreeMonkey

/-!
# The retracts for the heights `2`, `1`, `0`

For three strands at the heights `2`, `1`, `0` the smoothings `011` of the two triangles are the
two retracts; the cobordism made of disks between them, in the direction back from the second
triangle, is not zero, nor is any multiple of it.

## Main results

* `BarNatan.eq_zero_of_zsmul_homMk_disks_triangle_reversed`.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- For three strands at the heights `2`, `1`, `0`: the arcs of the smoothings `011`, the odd
strands being over. -/
theorem triangle_reversed_smoothing :
    (triangle' (Equiv.swap 0 2)).smoothing ![false, true, true] =
        triArcs'.smoothing (triO ![true, false, false]) ∧
      (triangle (Equiv.swap 0 2)).smoothing ![false, true, true] =
        triArcs.smoothing (triO ![true, false, false]) := by
  have e : (fun c => (![false, true, true] : Fin 3 → Bool) c ==
      (![decide (Equiv.swap (0 : Fin 3) 2 0 < Equiv.swap (0 : Fin 3) 2 1),
        decide (Equiv.swap (0 : Fin 3) 2 0 < Equiv.swap (0 : Fin 3) 2 2),
        decide (Equiv.swap (0 : Fin 3) 2 1 < Equiv.swap (0 : Fin 3) 2 2)] : Fin 3 → Bool) c) =
      ![true, false, false] := by
    decide +kernel
  constructor
  · refine ((triangle' (Equiv.swap 0 2)).smoothing_eq_overState _).trans ?_
    exact congrArg (fun u => triArcs'.smoothing (triO u)) e
  · refine ((triangle (Equiv.swap 0 2)).smoothing_eq_overState _).trans ?_
    exact congrArg (fun u => triArcs.smoothing (triO u)) e

set_option maxRecDepth 100000 in
/-- Closed up by nested arcs the disks between the two models have the entry `1`. -/
theorem khovanovEntry_disks_reversed :
    (closeSixNested.map (O := fun _ => triModelR ![true, false, false])
      (O' := fun _ => triModelL ![true, false, false])
      fun _ => Cobordism.disks (triModelR ![true, false, false])
        (triModelL ![true, false, false])).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- **No multiple of the disks between the two retracts vanishes**, for three strands at the
heights `2`, `1`, `0`. -/
theorem eq_zero_of_zsmul_homMk_disks_triangle_reversed {n : ℤ}
    (h : n • Cob3l.homMk
      (Cobordism.disks ((triangle' (Equiv.swap 0 2)).smoothing ![false, true, true])
        ((triangle (Equiv.swap 0 2)).smoothing ![false, true, true])) = 0) : n = 0 := by
  rw [triangle_reversed_smoothing.1, triangle_reversed_smoothing.2] at h
  exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSixNested closeSixNested_isDrawable _ _ _
    khovanovEntry_disks_reversed
    (Cob3l.zsmul_homMk_disks_eq_zero_of_iso
      (Smoothing.Iso.ofCard (O' := triModelR ![true, false, false]) triVertexR_100.1
        triVertexR_100.2)
      (Smoothing.Iso.ofCard (O' := triModelL ![true, false, false]) triVertexL_100.1
        triVertexL_100.2) h)

end BarNatan
