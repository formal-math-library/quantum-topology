import Canon.CobordismGeneral.Values.Proofs.CapBoundary.StraightenedCollar
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Collar
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.Straightened
import Canon.CobordismProgram.Wall.Proofs.Base.Cap.TurnedSlice

/-!
# The last collar across the wall is the turned collar

At the last stage the collar across the wall is the moving collar turned towards the wall, so its
slice is the turned cut sphere.  Straightened, it gives on the boundary of the corner the product
of that sphere with the interval.

## Main results

* `CobordismProgram.Walls.wallCollarField_one`: the last collar is the turned one.
* `CobordismProgram.Walls.turnSliced_sphereEdge`: its slice is the turned cut sphere.
-/

open CategoryTheory Simplicial Opposite Set Function HigherCat Canon.Bordism Matrix
open CobordismLow.Opens (value fieldBord)
open CobordismGeneral.Values
open CobordismGeneral.Slices (slice forgetLast slicedType)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

variable {n : ℕ}

/-- A turned point of the last moving collar is one of the collar across the wall. -/
theorem place_inclLinear_collarShift (v t : Fin (n + 1 + 1) → ℝ) :
    (turnPositions n).place (n + 1 + 1) (inclLinear (n + 1 + 1) (n + 1 + 1) (collarShift 1 v, t)) =
      inclLinear (n + 1 + 1) (n + 1 + 1) (wallShift 1 v, t) := by
  refine Prod.ext (funext fun r ↦ ?_) rfl
  rw [CobordismGeneral.Sites.inclLinear_fst]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · rw [turnPositions_place_zero, CobordismGeneral.Sites.inclLinear_fst,
      dif_pos (by omega : n < n + 1 + 1), dif_pos (Nat.succ_pos _)]
    change -collarShift 1 v (cutDir n) = wallShift 1 v 0
    simp [collarShift, wallShift_zero]
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rcases lt_or_ge r n with h | h
  · rw [turnPositions_place_succ _ h, CobordismGeneral.Sites.inclLinear_fst,
      dif_pos (by omega : r < n + 1 + 1), dif_pos (by omega : r + 1 < n + 1 + 1)]
    obtain ⟨r, rfl⟩ : ∃ i : Fin n, (i : ℕ) = r := ⟨⟨r, h⟩, rfl⟩
    change collarShift 1 v r.castSucc.castSucc = wallShift 1 v r.castSucc.succ
    simp [collarShift, wallShift, cutDir, levelDir]
  · rw [turnPositions_place_of_lt _ (Nat.lt_succ_of_le h), CobordismGeneral.Sites.inclLinear_fst]
    by_cases h' : r + 1 < n + 1 + 1
    · obtain rfl : r = n := by omega
      rw [dif_pos h', dif_pos h']
      change collarShift 1 v (levelDir r) = wallShift 1 v (Fin.last r).succ
      simp [collarShift, wallShift, cutDir_ne_levelDir.symm]
    · rw [dif_neg h', dif_neg h']

/-- The turned frame of the last collar is the standard one. -/
theorem timeSign_smul_collarTurn (j : Fin (n + 1 + 1)) :
    timeSign (Fin.last (n + 1)) j • collarTurn 1 (heightSwap n j) =
      (Pi.single j 1 : Fin (n + 1 + 1) → ℝ) := by
  have hne : cutDir n ≠ levelDir n := cutDir_ne_levelDir
  induction j using Fin.lastCases with
  | last =>
    rw [timeSign_self, heightSwap, Equiv.swap_apply_right]
    change (-1 : ℝ) • collarTurn 1 (cutDir n) = Pi.single (levelDir n) 1
    simp [collarTurn]
  | cast j =>
    rw [timeSign_of_ne _ (Fin.castSucc_ne_last _), one_smul]
    induction j using Fin.lastCases with
    | last =>
      rw [heightSwap, Equiv.swap_apply_left]
      change collarTurn 1 (levelDir n) = Pi.single (cutDir n) 1
      simp [collarTurn, hne.symm]
    | cast j =>
      have h₁ : j.castSucc.castSucc ≠ cutDir n :=
        fun e ↦ Fin.castSucc_ne_last j (Fin.castSucc_injective _ e)
      have h₂ : j.castSucc.castSucc ≠ levelDir n := Fin.castSucc_ne_last _
      rw [heightSwap, Equiv.swap_apply_of_ne_of_ne h₁ h₂]
      exact (if_neg h₁).trans (if_neg h₂)

/-- **The last collar across the wall is the turned last collar.** -/
theorem wallCollarField_one :
    wallCollarField (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 1) =
      (((turnFrames n).app (collarIndex n)).app (op ⦋0⦌)
        (collarField (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 1)) :
          StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1 (collarLen n)
            ⦋0⦌) := by
  let T := turnPositions n
  let g : C(Canon.TopologicalSimplex 0, I) := ContinuousMap.const _ 1
  have hpt : ∀ v : Fin (n + 1 + 1) → ℝ, T.place (n + 1 + 1)
      ((collarPatches n).point (0 : Fin 1) (v, 1)) =
        (wallCollarPatches n).point (0 : Fin 1) (v, 1) := fun v ↦
    place_inclLinear_collarShift v (collarTimes (v, 1))
  refine StructuredFamily.eq_of_value_eq
    (BordismFamily.ext rfl (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
  · change p ∈ (wallCollarPatches n).piece g (fun i ↦ (wallCollarPatches n).label i = β) ↔
      T.symm.point p ∈ (collarPatches n).piece g (fun i ↦ (collarPatches n).label i = β)
    rw [CobordismLow.Patches.mem_piece_iff, CobordismLow.Patches.mem_piece_iff]
    refine exists_congr fun i ↦ exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr_right
      fun _ ↦ ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    change (wallCollarPatches n).point (0 : Fin 1) (u, 1) = p.1 ↔
      (collarPatches n).point (0 : Fin 1) (u, 1) = T.symm.place _ p.1
    rw [← hpt]
    exact ⟨fun h ↦ by rw [← h, T.symm_place_place], fun h ↦ by rw [h, T.place_symm_place]⟩
  · obtain ⟨i, v, hv, he⟩ := ((isPlaced_wallCollar n).mem_total_family_iff g p).1 hp
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    have hold : (collarPatches n).point (0 : Fin 1) (v, g p.2) = T.symm.place _ p.1 := by
      rw [← he]
      exact (T.symm_place_place _).symm.trans (congrArg (T.symm.place _) (hpt v))
    refine (value_patchField (isPlaced_wallCollar n) _ _ g ⟨p, hp⟩ hv he).trans ?_
    refine Eq.trans ?_ (congrArg (fun w ↦ turnedFrame n
      ((frameType (n + 1 + 1) (n + 1 + 1)).map
        (T.place (n + 1 + 1) : Ambient (n + 1 + 1) →ₗ[ℝ] Ambient (n + 1 + 1)) w))
      (value_patchField (isPlaced_collar n) _ _ g
        (T.oldPoint ⟨p, hp'⟩) (i := (0 : Fin 1)) hv hold)).symm
    funext j
    change inclLinear (n + 1 + 1) (n + 1 + 1)
        ((wallCollarPatches n).deriv (0 : Fin 1) (v, 1) (Pi.single j 1)) =
      timeSign (Fin.last (n + 1)) j • T.place (n + 1 + 1) (inclLinear (n + 1 + 1) (n + 1 + 1)
        ((collarPatches n).deriv (0 : Fin 1) (v, 1) (collarTurn 1 (heightSwap n j))))
    rw [← map_smul, ← map_smul, ← map_smul, timeSign_smul_collarTurn, deriv_wallCollar]
    change _ = T.place (n + 1 + 1) (inclLinear (n + 1 + 1) (n + 1 + 1)
      ((collarPatches n).deriv (0 : Fin 1) (v, 1) (Pi.single j 1)))
    rw [deriv_collar]
    exact (place_inclLinear_collarShift _ _).symm

/-- The collar across the wall at the last stage, as a framed family with regular walls. -/
def wallCollarFraming (n : ℕ) :
    ((regularWallSub (n + 1)).toDiagram.obj (collarIndex n)) _⦋0⦌ :=
  ⟨frameFraming (wallCollarField (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 1)), by
    have h := mem_regularClass_wallCollarField (n := n) (a := ⦋0⦌) (fun _ _ ↦ True)
      (fun _ _ _ ↦ trivial) (ContinuousMap.const _ 1)
    exact ⟨⟨(isRegular_iff_lastTimes_ne_zero _).2 fun p ↦ (h.2 p).2.1, h.1,
      fun q ↦ (h.2 q).1⟩, fun q ↦ trivial⟩⟩

/-- Read with frames as fields it is that collar. -/
theorem toRegularClass_wallCollarFraming :
    (((toRegularClass (fun _ _ ↦ True)).app (collarIndex n)).app (op ⦋0⦌)
      (wallCollarFraming n)).1 =
        wallCollarField (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 1) :=
  StructuredFamily.eq_of_value_eq rfl fun _ _ _ ↦ rfl

/-- **Its slice is the turned cut sphere.** -/
theorem turnSliced_sphereEdge :
    ((turnSliced n).app ((forgetLast (n + 1)).obj (collarIndex n))).app (op ⦋0⦌) (sphereEdge n) =
      (((ofRegularWall (collarIndex n)).app (op ⦋0⦌) (wallCollarFraming n)).1 :
        ((fieldBord (slicedType (n + 1))).obj ((forgetLast (n + 1)).obj (collarIndex n))).obj
          (op ⦋0⦌)) := by
  have h := isRegular_collarMember (n := n) (a := ⦋0⦌) (ContinuousMap.const _ 1)
  have key : ∀ (x y : StructuredFamily (fieldStructure (frameType (n + 1 + 1) (n + 1 + 1))) 1
      (collarLen n) ⦋0⦌) (_ : x = y) (hx : CobordismLow.Slices.IsRegular (frameFraming x).family)
      (hy : CobordismLow.Slices.IsRegular (frameFraming y).family),
      slice (frameFraming x) hx = slice (frameFraming y) hy := by
    rintro x _ rfl hx hy
    rfl
  refine (slice_turnFrames (d := collarIndex n) (L := op ⦋0⦌) (collarField _) h ?_).symm.trans
    (key _ _ wallCollarField_one.symm _ _)
  rw [← wallCollarField_one]
  exact (wallCollarFraming n).2.1.regular

end CobordismProgram.Walls
