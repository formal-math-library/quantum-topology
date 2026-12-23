/-
The untwistings of a row.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.CornerPictures.Untwists
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.CrossMatch
import Canon.Bridge.Proofs.ShadowStateSum.Pattern.TwistCut.Untwist

/-!
# Untwistings exist

Only the finger `1` of a cross or of a shift is twisted.  The slots turn there by the half turns of
the arcs ending in them, and each band has one end at such a finger at most.

## Main definitions

* `Canon.ShadowRow.RowShape.twistTurns`: the half turns of the slots.

## Main results

* `Canon.ShadowRow.exists_shiftUntwist`: the untwisting of a shift;
* `Canon.ShadowRow.exists_crossUntwist`: the untwisting of a cross;
* `Canon.ShadowRow.nonempty_rowUntwist_of_cross`: untwistings of a row, given those of crosses;
* `Canon.ShadowRow.nonempty_rowUntwist`: untwistings of a row.
-/

open Geometry Geometry.SimplicialComplex
open Canon Canon.GluingSpines Canon.CraneYetter Geometry.SimplicialComplex.ShadowPicture
open scoped Real

noncomputable section

namespace Canon.ShadowRow

namespace RowShape

/-- The half turns of the slots at a finger when its twist is undone. -/
def twistTurns : RowShape → Fin 5 → Fin 4 → ℤ
  | cross high _ c, k, m =>
    if k = 1 then (if Equiv.swap (crossColumn high c).castSucc (crossColumn high c).succ m = m
      then 1 else -1) else 0
  | shift, k, m => if k = 1 ∧ m = 3 then -2 else 0
  | _, _, _ => 0

/-- The turns at the two ends of an arc add up to its half turns. -/
theorem twistTurns_add (s : RowShape) (j : Fin 10) (hj : (j : ℕ) < s.arcCount) :
    s.twistTurns (s.planar.endAt j false).1 (s.planar.endAt j false).2 +
      s.twistTurns (s.planar.endAt j true).1 (s.planar.endAt j true).2 = s.halves j := by
  revert hj
  cases s with
  | cross high a c => revert high a c j; decide
  | shift => revert j; decide
  | theta a c => intro _; rfl
  | mid => intro _; rfl
  | circle => intro _; rfl
  | bar => intro _; rfl

/-- The strands at the twisted finger of a cross. -/
theorem exists_endAt_cross_iff (high a c : Bool) (m : Fin 4) :
    (∃ j : Fin 10, (j : ℕ) < (cross high a c).arcCount ∧
      ∃ e, (cross high a c).planar.endAt j e = (1, m)) ↔ m ∈ threeSlots c := by
  revert high a c m; decide

end RowShape

/-- **The untwisting of a shift.** -/
theorem exists_shiftUntwist (S : Finset (Fin 4)) :
    ∃ g H H', IsUntwist shiftTwist S (RowShape.shift.slotPerm 1) false
      (RowShape.shift.twistTurns 1) g H H' := by
  obtain ⟨M⟩ := nonempty_shiftMatch
  obtain ⟨H, H', h⟩ := M.exists_isUntwist (S := S) (π' := RowShape.shift.slotPerm 1)
    (turns := RowShape.shift.twistTurns 1) bijOn_shiftTwist.mapsTo
    (fun m _ he => shiftTwist_slot m he) (by funext m; simp [RowShape.slotPerm]) fun m _ => by
      fin_cases m <;> simp [RowShape.twistTurns]
      ring
  exact ⟨M.plane, H, H', h⟩

/-- **The untwisting of a cross.** -/
theorem exists_crossUntwist (high a c : Bool) :
    ∃ g H H', IsUntwist (crossTwist (crossColumn high c)) (threeSlots c)
      ((RowShape.cross high a c).slotPerm 1) true ((RowShape.cross high a c).twistTurns 1)
      g H H' := by
  obtain ⟨M⟩ := nonempty_crossMatch high c
  set π' := (RowShape.cross high a c).slotPerm 1 with hπ
  have hπ' : π' = Equiv.swap (crossColumn high c).castSucc (crossColumn high c).succ := by
    simp [hπ, RowShape.slotPerm]
  have himage : (threeSlots c).image π' = threeSlots c := by
    rw [hπ']; clear_value π'; clear hπ' hπ M; revert high c; decide
  have hin : ∀ m ∈ threeSlots c, π' m ∈ threeSlots c := fun m hm =>
    himage ▸ Finset.mem_image_of_mem _ hm
  obtain ⟨H, H', h⟩ := exists_isUntwist_of_isotopy (τ := crossTwist (crossColumn high c))
    (S := threeSlots c) (π' := π') (swap := true)
    (turns := (RowShape.cross high a c).twistTurns 1) (g := M.plane) (H := M.isotopyInv)
    (H' := M.isotopy) (angle := M.angle) M.continuousOn_plane (by rw [himage]; exact M.bijOn_plane)
    (fun t => (M.isSlotSymmetry t).mapsTo_inv) (fun t => (M.isSlotSymmetry t).mapsTo)
    (fun t => (M.isSlotSymmetry t).rightInvOn) (fun t => (M.isSlotSymmetry t).leftInvOn)
    M.continuousOn_isotopyInv M.continuousOn_isotopy
    (fun x hx => by conv_lhs => rw [← M.isotopy_zero x hx]
                    exact (M.isSlotSymmetry 0).leftInvOn hx)
    (bijOn_crossTwist _).mapsTo (fun b q hq => by rw [himage, Bool.xor_true]; exact M.coord b q hq)
    (fun m hm t => ((M.isSlotSymmetry t).keeps _ (hin m hm)).symm)
    (fun m hm => M.isotopy_point _ (hin m hm)) (fun m hm => M.continuous_angle _ (hin m hm))
    (fun m hm => M.angle_zero _ (hin m hm)) (fun m hm => M.isotopy_angle _ (hin m hm))
    fun m hm => by
      rw [M.angle_one _ (hin m hm), ← hπ']
      by_cases h : π' m = m
      · simp [RowShape.twistTurns, ← hπ', h]
      · have h2 : π' (π' m) ≠ π' m := fun e => h (π'.injective e)
        simp [RowShape.twistTurns, ← hπ', h, h2]
  exact ⟨M.plane, H, H', h⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {T : SimplicialComplex ℝ E} (ε : T.RegionOrientation) (F : T.GermFrame) [Nonempty (Triangle T)]

/-- The slots at the twisted finger of a cross in its planar pattern. -/
theorem planarSlots_cross {ξ : RowBlock ε F} {high a c : Bool}
    (hs : blockShape ε F ξ = .cross high a c) : planarSlots ε F ξ 1 = threeSlots c := by
  ext m
  simp only [planarSlots, usedSlots, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_blockArcSet, planarPattern, BlockPattern.arcs_endAt, hs,
    ← RowShape.exists_endAt_cross_iff high a c m]
  constructor
  · rintro ⟨j, hj, e, he⟩
    exact ⟨j, hj, _, he⟩
  · rintro ⟨j, hj, e, he⟩
    exact ⟨j, hj, xor e ((arcStrand ε F ξ j).2), by simpa [BlockPattern.turn] using he⟩

/-- **Untwistings of a row**, given those of the crosses. -/
theorem nonempty_rowUntwist_of_cross
    (hcross : ∀ high a c, ∃ g H H', IsUntwist (crossTwist (crossColumn high c)) (threeSlots c)
      ((RowShape.cross high a c).slotPerm 1) true ((RowShape.cross high a c).twistTurns 1) g H H') :
    Nonempty (RowUntwist ε F) := by
  have key : ∀ ξ k, ∃ g H H',
      (k ∈ blockFingers ε F ξ → IsUntwist (fingerTwist ε F ξ k) (planarSlots ε F ξ k)
        (fingerPerm ε F ξ k) (isCrossFinger ε F ξ k) ((blockShape ε F ξ).twistTurns k) g H H') ∧
      (fingerTwist ε F ξ k = id → fingerPerm ε F ξ k = 1 → g = id) := by
    intro ξ k
    have plain : (blockShape ε F ξ).twist k = id → (blockShape ε F ξ).slotPerm k = 1 →
        isCrossFinger ε F ξ k = false → (blockShape ε F ξ).twistTurns k = 0 → ∃ g H H',
        (k ∈ blockFingers ε F ξ → IsUntwist (fingerTwist ε F ξ k) (planarSlots ε F ξ k)
          (fingerPerm ε F ξ k) (isCrossFinger ε F ξ k) ((blockShape ε F ξ).twistTurns k) g H H') ∧
        (fingerTwist ε F ξ k = id → fingerPerm ε F ξ k = 1 → g = id) := fun h1 h2 h3 h4 =>
      ⟨id, fun _ => id, fun _ => id, fun _ => by
        rw [fingerTwist, fingerPerm, h1, h2, h3, h4]
        exact isUntwist_id _, fun _ _ => rfl⟩
    by_cases hk : k = 1
    swap
    · refine plain ?_ ?_ ?_ ?_ <;> rcases hs : blockShape ε F ξ <;>
        simp [RowShape.twist, RowShape.slotPerm, isCrossFinger, hs, hk, funext_iff,
          RowShape.twistTurns]
    subst hk
    rcases hs : blockShape ε F ξ with ⟨a, c⟩ | ⟨high, a, c⟩ | _ | _ | _ | _
    case cross =>
      obtain ⟨g, H, H', h⟩ := hcross high a c
      refine ⟨g, H, H', fun _ => ?_, fun _ hp => ?_⟩
      · simpa [fingerTwist, fingerPerm, isCrossFinger, hs, planarSlots_cross ε F hs,
          RowShape.twist] using h
      · exfalso
        have := Equiv.ext_iff.1 hp (crossColumn high c).castSucc
        simp [fingerPerm, hs, RowShape.slotPerm, Fin.castSucc_lt_succ.ne'] at this
    case shift =>
      obtain ⟨g, H, H', h⟩ := exists_shiftUntwist (planarSlots ε F ξ 1)
      refine ⟨g, H, H', fun _ => ?_, fun _ hp => ?_⟩
      · simpa [fingerTwist, fingerPerm, isCrossFinger, hs, RowShape.twist] using h
      · exfalso
        simpa [fingerPerm, hs, RowShape.slotPerm] using Equiv.ext_iff.1 hp 0
    all_goals
      rw [hs] at plain
      exact plain rfl rfl (by simp [isCrossFinger, hs]) rfl
  choose g H H' hu hid using key
  refine ⟨⟨fun ξ k => (blockShape ε F ξ).twistTurns k, g, H, H', hu, hid, fun ξ j => ?_⟩⟩
  have h := (blockShape ε F ξ).twistTurns_add j j.2
  show RowShape.twistTurns _ ((blockShape ε F ξ).planar.endAt j (xor false _)).1
      ((blockShape ε F ξ).planar.endAt j (xor false _)).2 +
    RowShape.twistTurns _ ((blockShape ε F ξ).planar.endAt j (xor true _)).1
      ((blockShape ε F ξ).planar.endAt j (xor true _)).2 = _
  dsimp only
  cases (arcStrand ε F ξ j.1).2
  · exact h
  · exact (add_comm _ _).trans h

/-- **Untwistings of a row exist.** -/
theorem nonempty_rowUntwist : Nonempty (RowUntwist ε F) :=
  nonempty_rowUntwist_of_cross ε F exists_crossUntwist

end Canon.ShadowRow

end
