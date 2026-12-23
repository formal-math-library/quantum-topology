/-
The square map of a bicoloured dart map.
-/
import Canon.Bridge.Proofs.Sutured.Nice.Distance
import Canon.Lemmas.FloerAnalysis.NICE.DartMap

/-!
# The square map of a dart map

A dart also names the corner that follows it, so the darts are the quadrants at the crossings.
The edges of the first colour are the alpha edges: from the corner of a dart of the first colour
the next corner of the region lies across the alpha edge, from one of the second colour the
previous corner.  So the faces of the square map are the orbits of `next`.

## Main definitions and results

* `Sutured.Nice.dartSquares`: the square map.
* `Sutured.Nice.sameFace_dartSquares_iff`: its faces are the orbits of `next`.
* `Sutured.Nice.next_pow_two_or_four`: a face of at most two pairs is a bigon or a square.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap

namespace Sutured.Nice

variable {H : Type} [Finite H] (M : FloerAnalysis.DartMap H) (marked : H → Prop)
  (hmarked : ∀ x, marked (M.next x) ↔ marked x)

omit [Finite H] in
/-- A turn back is three turns. -/
theorem rot_symm_eq (x : H) : M.rot.symm x = M.rot (M.rot (M.rot x)) := by
  rw [Equiv.symm_apply_eq, M.rot_four]

omit [Finite H] in
/-- The corner before the corner of a dart follows the other end of the next dart. -/
theorem next_symm_eq (x : H) : M.next.symm x = M.flip (M.rot x) := by
  rw [Equiv.symm_apply_eq, M.next_apply, M.flip_flip, M.rot_four]

omit [Finite H] in
/-- The colour after a turn back. -/
theorem colour_rot_symm (x : H) : M.colour (M.rot.symm x) = !M.colour x := by
  have h := M.colour_rot (M.rot.symm x)
  rw [Equiv.apply_symm_apply] at h
  rw [h, Bool.not_not]

omit [Finite H] in
/-- The colour of the corner before. -/
theorem colour_next_symm (x : H) : M.colour (M.next.symm x) = !M.colour x := by
  rw [next_symm_eq, M.colour_flip, M.colour_rot]

omit [Finite H] in
/-- A turn back moves a dart to another one than a turn does. -/
theorem rot_symm_ne_rot (x : H) : M.rot.symm x ≠ M.rot x := fun h => by
  rw [Equiv.symm_apply_eq] at h
  exact M.rot_rot_ne x h.symm

/-- The square map whose quadrants are the corners of the darts, alpha being the first colour. -/
def dartSquares : SquareMap where
  Dart := H
  sA x := bif M.colour x then M.next.symm x else M.next x
  sB x := bif M.colour x then M.next x else M.next.symm x
  fA x := bif M.colour x then M.rot x else M.rot.symm x
  fB x := bif M.colour x then M.rot.symm x else M.rot x
  parity := M.colour
  marked := marked
  sA_sA x := by cases h : M.colour x <;> simp [h, M.colour_next, colour_next_symm]
  sB_sB x := by cases h : M.colour x <;> simp [h, M.colour_next, colour_next_symm]
  fA_fA x := by cases h : M.colour x <;> simp [h, M.colour_rot, colour_rot_symm]
  fB_fB x := by cases h : M.colour x <;> simp [h, M.colour_rot, colour_rot_symm]
  fA_fB x := by
    cases h : M.colour x <;> simp [h, M.colour_rot, rot_symm_eq, M.rot_four]
  sA_fA x := by
    cases h : M.colour x <;>
      simp [h, M.colour_rot, next_symm_eq, M.next_apply, M.colour_flip, rot_symm_eq, M.rot_four]
  sB_fB x := by
    cases h : M.colour x <;>
      simp [h, M.colour_rot, next_symm_eq, M.next_apply, M.colour_flip, rot_symm_eq, M.rot_four]
  parity_sA x := by cases h : M.colour x <;> simp [h, M.colour_next, colour_next_symm]
  parity_sB x := by cases h : M.colour x <;> simp [h, M.colour_next, colour_next_symm]
  parity_fA x := by cases h : M.colour x <;> simp [h, M.colour_rot, colour_rot_symm]
  parity_fB x := by cases h : M.colour x <;> simp [h, M.colour_rot, colour_rot_symm]
  sA_ne_fA x h := by
    cases hc : M.colour x <;> simp [hc, next_symm_eq, M.next_apply, rot_symm_eq] at h
    · exact M.flip_ne x h
    · exact M.flip_ne _ h
  sB_ne_fB x h := by
    cases hc : M.colour x <;> simp [hc, next_symm_eq, M.next_apply, rot_symm_eq] at h
    · exact M.flip_ne _ h
    · exact M.flip_ne x h
  fA_ne_fB x h := by
    cases hc : M.colour x <;> simp [hc] at h
    · exact rot_symm_ne_rot M x h
    · exact rot_symm_ne_rot M x h.symm
  marked_sA x := by
    cases h : M.colour x <;> simp [hmarked]
    simpa using (hmarked (M.next.symm x)).symm
  marked_sB x := by
    cases h : M.colour x <;> simp [hmarked]
    simpa using (hmarked (M.next.symm x)).symm

/-- The faces are the orbits of `next`. -/
theorem sameFace_dartSquares_iff {x y : H} :
    (dartSquares M marked hmarked).SameFace x y ↔ M.next.SameCycle x y := by
  set L := dartSquares M marked hmarked
  have hstep : ∀ z : H, (L.FaceStep z (M.next z)) ∧ L.FaceStep z (M.next.symm z) := fun z => by
    cases h : M.colour z <;> simp [L, FaceStep, dartSquares, h]
  constructor
  · intro h
    induction h with
    | refl => exact Equiv.Perm.SameCycle.refl _ _
    | @tail b c _ s ih =>
      refine ih.trans ?_
      have hb : c = M.next b ∨ c = M.next.symm b := by
        cases h : M.colour b <;> simp [FaceStep, dartSquares, h] at s <;> tauto
      rcases hb with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
  · rintro ⟨n, rfl⟩
    induction n with
    | zero => exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
      exact ih.tail (hstep _).1
    | pred n ih =>
      rw [sub_eq_neg_add, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      exact ih.tail (hstep _).2

/-- A face of at most two pairs is a bigon or a square: two or four steps lead back. -/
theorem next_pow_two_or_four {x : H} (h : (dartSquares M marked hmarked).half x ≤ 2) :
    M.next (M.next x) = x ∨ M.next (M.next (M.next (M.next x))) = x := by
  have hrot : ∀ y : H, (dartSquares M marked hmarked).rot y =
      bif M.colour y then M.next.symm (M.next.symm y) else M.next (M.next y) := fun y => by
    cases h : M.colour y <;>
      simp [SquareMap.rot, dartSquares, h, M.colour_next, colour_next_symm]
  have hp : 0 < (dartSquares M marked hmarked).half x :=
    minimalPeriod_pos_of_mem_periodicPts <| Injective.mem_periodicPts
      ((dartSquares M marked hmarked).sB_injective.comp
        (dartSquares M marked hmarked).sA_injective) x
  have hper := isPeriodicPt_minimalPeriod (dartSquares M marked hmarked).rot x
  replace hper : (dartSquares M marked hmarked).rot^[(dartSquares M marked hmarked).half x] x = x :=
    hper
  have h12 : (dartSquares M marked hmarked).half x = 1 ∨
      (dartSquares M marked hmarked).half x = 2 := by
    revert h hp
    generalize (dartSquares M marked hmarked).half x = n
    omega
  rcases h12 with h1 | h1 <;> rw [h1] at hper
  · left
    rw [iterate_one, hrot] at hper
    cases hc : M.colour x <;> simp only [hc, cond_false, cond_true] at hper
    · exact hper
    · calc M.next (M.next x) = M.next (M.next (M.next.symm (M.next.symm x))) := by rw [hper]
        _ = x := by simp
  · right
    have h2 : (dartSquares M marked hmarked).rot ((dartSquares M marked hmarked).rot x) = x := hper
    rw [hrot x] at h2
    cases hc : M.colour x <;> simp only [hc, cond_false, cond_true] at h2
    · have h3 := hrot (M.next (M.next x))
      simp [M.colour_next, hc] at h3
      exact h3.symm.trans h2
    · have h3 := hrot (M.next.symm (M.next.symm x))
      simp [colour_next_symm, hc] at h3
      have h4 := h3.symm.trans h2
      calc M.next (M.next (M.next (M.next x))) = M.next (M.next (M.next (M.next
            (M.next.symm (M.next.symm (M.next.symm (M.next.symm x))))))) := by rw [h4]
        _ = x := by simp

end Sutured.Nice
