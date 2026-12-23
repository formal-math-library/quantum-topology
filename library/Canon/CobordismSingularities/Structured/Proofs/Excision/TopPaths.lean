import Canon.CobordismSingularities.Structured.Proofs.Excision.WallMove
import Canon.CobordismSingularities.Reduction.Proofs.EmptyTop
import Canon.Lemmas.CobordismSingularities.Structured.Shift

/-!
# The paths that forget the radial coordinate of the greatest codimension

In length `k + 1` the path along `bulkCoord k`, in length `k` the one along `bulkBody k`, and the
end of the first with the first coordinate forgotten, match the coordinates of all walls of
codimension at most `k`.

## Main definitions

* `CobordismSingularities.Structured.Excision.tailWall k`: the map of identifications of walls
  back to length `k`.

## Main results

* `isWallPath_bulkCoord`, `isWallPath_bulkBody`, `isWallPath_topTail`.
* `image_shift_tailWall`, `tailWall_shift`: the maps back and the shift.
-/

open CategoryTheory Set Bundle HigherBord
open CobordismSingularities.Reduction (topTail enumPath strictMono_bulkCoord strictMono_bulkBody
  bulkCoord_mem_stratumCoords bulkBody_mem_stratumCoords radialCoord_ne_bulkCoord
  radialCoord_ne_bulkBody enumPath_apply_eq_zero enumPath_apply_zero enumPath_apply_succ
  enumPath_apply_of_notMem enumPath_add_of_vanish enumPath_one enumShift_bulkCoord
  topTail_shiftInf)
open CobordismSingularities.Collar (bulkCoord bulkBody)

noncomputable section

namespace CobordismSingularities.Structured.Excision

variable {n k l : ℕ}

/-- The part in a set of coordinates containing the enumerated ones passes through the path. -/
theorem indicator_enumPath {e : ℕ → ℕ} (he : Function.Injective e) {S : Set ℕ}
    (hS : ∀ q, e q ∈ S) {c : ℝ} (t : ℝ) (v : ℕ → ℝ) :
    S.indicator (enumPath e t c v) = enumPath e t c (S.indicator v) := by
  funext p
  by_cases hp : p ∈ S
  · rw [Set.indicator_of_mem hp]
    by_cases h : ∃ q, e q = p
    · obtain ⟨q, rfl⟩ := h
      cases q with
      | zero => rw [enumPath_apply_zero he, enumPath_apply_zero he, Set.indicator_of_mem (hS 0)]
      | succ q =>
        rw [enumPath_apply_succ he, enumPath_apply_succ he, Set.indicator_of_mem (hS _),
          Set.indicator_of_mem (hS _)]
    · rw [not_exists] at h
      rw [enumPath_apply_of_notMem h, enumPath_apply_of_notMem h, Set.indicator_of_mem hp]
  · rw [Set.indicator_of_notMem hp,
      enumPath_apply_eq_zero hS t c hp (Set.indicator_of_notMem hp _)]

/-- A path along coordinates of the stratum other than its radial one matches a wall. -/
theorem isWallPath_enumPath {e : ℕ → ℕ} (he : Function.Injective e) {kk i : ℕ}
    (hS : ∀ q, e q ∈ stratumCoords kk (i + 1)) (hr : ∀ q, e q ≠ radialCoord kk i) (c : ℝ) :
    IsWallPath kk kk i (fun t => enumPath e t c) fun t => enumPath e t 0 where
  coord t v := indicator_enumPath he hS t v
  coord_linear t v := indicator_enumPath he hS t v
  radial t v := enumPath_apply_of_notMem hr t c v
  radial_linear t v := enumPath_apply_of_notMem hr t 0 v

/-- The path along a set of coordinates keeps units of the other coordinates. -/
theorem keepsSingle_enumPath {e : ℕ → ℕ} (he : Function.Injective e) {kk i : ℕ}
    (hr : ∀ q, e q ≠ radialCoord kk i) (c : ℝ) : KeepsSingle kk kk i fun t => enumPath e t c :=
  fun t a v => enumPath_add_of_vanish he (fun q => by simp [hr q]) t c v

/-- The path of length `k + 1` matches the walls of codimension at most `k`. -/
theorem isWallPath_bulkCoord {i : ℕ} (hi : i < k) (c : ℝ) :
    IsWallPath (k + 1) (k + 1) i (fun t => enumPath (bulkCoord k) t c)
      fun t => enumPath (bulkCoord k) t 0 :=
  isWallPath_enumPath (strictMono_bulkCoord k).injective (bulkCoord_mem_stratumCoords hi)
    (radialCoord_ne_bulkCoord hi) c

/-- The path of length `k` matches all walls. -/
theorem isWallPath_bulkBody {i : ℕ} (hi : i < k) (c : ℝ) :
    IsWallPath k k i (fun t => enumPath (bulkBody k) t c) fun t => enumPath (bulkBody k) t 0 :=
  isWallPath_enumPath (strictMono_bulkBody k).injective (bulkBody_mem_stratumCoords hi)
    (radialCoord_ne_bulkBody hi) c

/-- The forgotten end of the path in coordinates. -/
theorem topTail_eq (k : ℕ) (c : ℝ) (v : ℕ → ℝ) :
    topTail k c v = fun p => enumPath (bulkCoord k) 1 c v (p + 1) := by
  rw [enumPath_one]
  rfl

/-- The forgotten end of the path matches the walls of codimension at most `k`. -/
theorem isWallPath_topTail {i : ℕ} (hi : i < k) (c : ℝ) :
    IsWallPath (k + 1) k i (fun _ => topTail k c) fun _ => topTail k 0 := by
  classical
  have hind : ∀ X : ℕ → ℝ, (stratumCoords k (i + 1)).indicator (fun p => X (p + 1)) =
      fun p => (stratumCoords (k + 1) (i + 1)).indicator X (p + 1) := fun X => funext fun p => by
    simp only [Set.indicator_apply, succ_mem_stratumCoords_iff (show i + 1 ≤ k from hi)]
  have h := isWallPath_bulkCoord hi c
  have hs : radialCoord k i + 1 = radialCoord (k + 1) i := (radialCoord_succ hi).symm
  refine ⟨fun _ v => ?_, fun _ v => ?_, fun _ v => ?_, fun _ v => ?_⟩
  · simp only [topTail_eq, hind, h.coord]
  · simp only [topTail_eq, hind, h.coord_linear]
  · simp only [topTail_eq, hs, h.radial]
  · simp only [topTail_eq, hs, h.radial_linear]

/-- The forgotten end of the path keeps units of the radial coordinates of the walls of
codimension at most `k`. -/
theorem keepsSingle_topTail {i : ℕ} (hi : i < k) (c : ℝ) :
    KeepsSingle (k + 1) k i fun _ => topTail k c := fun _ a v => funext fun p => by
  have h := congrFun (keepsSingle_enumPath (strictMono_bulkCoord k).injective
    (radialCoord_ne_bulkCoord hi) c 1 a v) (p + 1)
  simp only [topTail_eq]
  refine h.trans ?_
  simp only [Pi.add_apply, add_left_inj, radialCoord_succ hi]
  simp [Pi.single_apply]

/-- The map of graphs of identifications of walls from length `k + 1` back to length `k`. -/
abbrev tailWall (k : ℕ) : WallGraph n l → WallGraph n l :=
  pathWall (fun _ => topTail k 1) (fun _ => topTail k 0) fun _ => 0

/-- Shifting the map back by one gives the end of the path. -/
theorem image_shift_tailWall (W : Set (WallGraph n l)) :
    WallGraph.shift '' (tailWall k '' W) = pathWall (fun t => enumPath (bulkCoord k) t 1)
      (fun t => enumPath (bulkCoord k) t 0) (fun _ => 1) '' W := by
  rw [Set.image_image]
  refine Set.image_congr fun x _ => ?_
  simp only [WallGraph.shift, tailWall, pathWall, pathSource, pathTime, ExtSimplex.stepTime_one,
    enumPath_one, enumShift_bulkCoord]

/-- After the shift the map back is the shift along the body coordinates. -/
theorem tailWall_shift (x : WallGraph n l) :
    tailWall k (WallGraph.shift x) = pathWall (fun t => enumPath (bulkBody k) t 1)
      (fun t => enumPath (bulkBody k) t 0) (fun _ => 1) x := by
  simp only [WallGraph.shift, tailWall, pathWall, pathSource, pathTime, ExtSimplex.stepTime_one,
    enumPath_one, topTail_shiftInf]

end CobordismSingularities.Structured.Excision
