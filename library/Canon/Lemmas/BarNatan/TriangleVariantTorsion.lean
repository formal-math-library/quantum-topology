/-
The disks between two exchanged smoothings of the triangles with the middle strand `0`.
-/
import Canon.Lemmas.BarNatan.ReidemeisterThreeMonkey

/-!
# The exchanged smoothings for the heights `1`, `2`, `0`

For three strands at the heights `1`, `2`, `0`, where the strand `0` is the middle one, the
smoothing `011` of the triangle and `110` of the triangle after the move are loop-free, and the
cobordism made of disks between them is not zero, nor is any multiple of it.

## Main results

* `BarNatan.eq_zero_of_zsmul_homMk_disks_triangle_rotate`.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- For three strands at the heights `1`, `2`, `0`: the arcs of the smoothings `011` and `110'`,
the odd strands being over. -/
theorem triangle_rotate_smoothing :
    (triangle (finRotate 3)).smoothing ![false, true, true] =
        triArcs.smoothing (triO ![false, false, false]) ∧
      (triangle' (finRotate 3)).smoothing ![true, true, false] =
        triArcs'.smoothing (triO ![true, false, true]) := by
  have e : ∀ s : Fin 3 → Bool, (fun c => s c ==
      (![decide (finRotate 3 0 < finRotate 3 1), decide (finRotate 3 0 < finRotate 3 2),
        decide (finRotate 3 1 < finRotate 3 2)] : Fin 3 → Bool) c) =
      ![s 0, !s 1, !s 2] := by
    decide +kernel
  constructor
  · refine ((triangle (finRotate 3)).smoothing_eq_overState _).trans ?_
    exact congrArg (fun u => triArcs.smoothing (triO u)) (e _)
  · refine ((triangle' (finRotate 3)).smoothing_eq_overState _).trans ?_
    exact congrArg (fun u => triArcs'.smoothing (triO u)) (e _)

set_option maxRecDepth 100000 in
/-- Closed up by nested arcs the disks between the two models have the entry `1`. -/
theorem khovanovEntry_disks_rotate :
    (closeSixNested.map (O := fun _ => triModelL ![false, false, false])
      (O' := fun _ => triModelR ![true, false, true])
      fun _ => Cobordism.disks (triModelL ![false, false, false])
        (triModelR ![true, false, true])).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- **No multiple of the disks between the smoothings `011` and `110'` vanishes**, for three
strands at the heights `1`, `2`, `0`. -/
theorem eq_zero_of_zsmul_homMk_disks_triangle_rotate {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks ((triangle (finRotate 3)).smoothing ![false, true, true])
      ((triangle' (finRotate 3)).smoothing ![true, true, false])) = 0) : n = 0 := by
  rw [triangle_rotate_smoothing.1, triangle_rotate_smoothing.2] at h
  exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSixNested closeSixNested_isDrawable _ _ _
    khovanovEntry_disks_rotate
    (Cob3l.zsmul_homMk_disks_eq_zero_of_iso
      (Smoothing.Iso.ofCard (O' := triModelL ![false, false, false]) triVertexL_000.1
        triVertexL_000.2)
      (Smoothing.Iso.ofCard (O' := triModelR ![true, false, true]) triVertexR_101.1
        triVertexR_101.2) h)

end BarNatan
