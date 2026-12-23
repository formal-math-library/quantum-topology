/-
The braids of slot caps.
-/
import Canon.Lemmas.Braid.NatFamily
import Canon.Lemmas.Braid.PureInclusion
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms
import Canon.Lemmas.FiniteTypeFoundations.QTangle.BraidInsertion

/-!
# The braids of slot caps

The crossings of the slot cap of a pure braid are the conjugate of the braid, with straight
strands beside it, by the braid that carries the first strands to the left legs.

## Main definitions

* `FiniteTypeFoundations.slabBraid`: the braid of a word of crossings at positions.

## Main results

* `FiniteTypeFoundations.slabBraid_slotCap`: the braid of a slot cap.
* `FiniteTypeFoundations.toPerm_slabBraid_gatherLegs`: the strand `a` comes from the leg `2a`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Braid BraidGroup
open Autonomous.WordCat (Slab Gen)
open TangleB (RibbonCat)

variable {N n m : ℕ}

/-- The braid of a word of crossings at positions, the last one the upper. -/
def slabBraid (N : ℕ) (w : List (ℕ × Bool)) : BraidGroup N :=
  (w.map fun c => if c.2 then σNat N c.1 else (σNat N c.1)⁻¹).reverse.prod

theorem slabBraid_append (u v : List (ℕ × Bool)) :
    slabBraid N (u ++ v) = slabBraid N v * slabBraid N u := by
  simp [slabBraid]

theorem slabBraid_singleton (c : ℕ × Bool) :
    slabBraid N [c] = if c.2 then σNat N c.1 else (σNat N c.1)⁻¹ := by
  simp [slabBraid]

theorem slabBraid_undoCrossings (w : List (ℕ × Bool)) :
    slabBraid N (undoCrossings w) = (slabBraid N w)⁻¹ := by
  induction w with
  | nil => simp [slabBraid, undoCrossings]
  | cons c w ih =>
    rw [show undoCrossings (c :: w) = undoCrossings w ++ [(c.1, !c.2)] by simp [undoCrossings],
      show c :: w = [c] ++ w from rfl, slabBraid_append, slabBraid_append, ih, mul_inv_rev,
      slabBraid_singleton, slabBraid_singleton]
    cases c.2 <;> simp

/-- The positions of a braid word give its braid with straight strands beside it. -/
theorem slabBraid_positions (h : n ≤ N) (v : List (Fin (n - 1) × Bool)) :
    slabBraid N (positions v) =
      mk N (FreeGroup.map (Fin.castLE (Nat.sub_le_sub_right h 1)) (FreeGroup.mk v)) := by
  induction v with
  | nil => rw [← FreeGroup.one_eq_mk, map_one, map_one]; rfl
  | cons c v ih =>
    obtain ⟨i, b⟩ := c
    rw [positions_cons, slabBraid_append, slabBraid_singleton, ih,
      show FreeGroup.mk ((i, b) :: v) = FreeGroup.mk [(i, b)] * FreeGroup.mk v from rfl,
      map_mul, map_mul]
    refine congrArg (· * _) ?_
    have hi : (i : ℕ) < N - 1 := by omega
    cases b
    · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv, map_inv,
        FreeGroup.map.of, mk_of, if_neg (by simp), σNat_of_lt hi]
      rfl
    · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, FreeGroup.map.of, mk_of,
        if_pos rfl, σNat_of_lt hi]
      rfl

/-- The crossings on a sign word are crossings. -/
theorem isBraidWord_crossingSlabs : ∀ (w : List (ℕ × Bool)) (M : List Bool),
    IsBraidWord (crossingSlabs w M)
  | [], _ => fun _ h => absurd h List.not_mem_nil
  | c :: w, M => fun s hs => by
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨_, rfl⟩
    · exact isBraidWord_crossingSlabs w _ s hs

/-- The crossings on a sign word give their braid. -/
theorem wordBraid_crossingSlabs : ∀ (w : List (ℕ × Bool)) {M : List Bool}, M.length = N →
    wordBraid (σNat N) (crossingSlabs w M) = slabBraid N w
  | [], _, _ => rfl
  | c :: w, M, hM => by
    rw [show crossingSlabs (c :: w) M = [crossingSlab c.1 c.2 M] ++ crossingSlabs w (swapAt c.1 M)
      from rfl, wordBraid_append, wordBraid_singleton,
      wordBraid_crossingSlabs w ((length_swapAt _ _).trans hM),
      show c :: w = [c] ++ w from rfl, slabBraid_append, slabBraid_singleton]
    refine congrArg (slabBraid N w * ·) ?_
    simp only [slabCrossing, crossingSlab, List.length_take, hM]
    rcases Nat.le_total c.1 N with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, σNat_of_le (by omega : N - 1 ≤ N),
        σNat_of_le (by omega : N - 1 ≤ c.1)]

/-- **The braid of a slot cap.** -/
theorem slabBraid_slotCap (h : n ≤ N) {v : List (Fin (n - 1) × Bool)} {p : ↥(PureBraidGroup n)}
    (hv : mk n (FreeGroup.mk v) = (p : BraidGroup n)) (u : List (ℕ × Bool)) :
    slabBraid N (u ++ positions v ++ undoCrossings u) =
      (pureConj (slabBraid N u)⁻¹ (PureBraidGroup.inclLE h p) : BraidGroup N) := by
  obtain ⟨p, hp⟩ := p
  obtain rfl : mk n (FreeGroup.mk v) = p := hv
  rw [slabBraid_append, slabBraid_append, slabBraid_undoCrossings, slabBraid_positions h,
    ← PureBraidGroup.coe_inclLE_mk h _ hp]
  simp [pureConj, mul_assoc]

/-- The position to which a word of crossings carries a position from the bottom up. -/
def trackPosition (w : List (ℕ × Bool)) (x : ℕ) : ℕ :=
  w.foldl (fun x c => Equiv.swap c.1 (c.1 + 1) x) x

/-- The permutation of a word of crossings on the strands. -/
theorem toPerm_slabBraid : ∀ (w : List (ℕ × Bool)), (∀ c ∈ w, c.1 + 1 < N) → ∀ x : Fin N,
    (toPerm N (slabBraid N w) x : ℕ) = trackPosition w x
  | [], _, x => by simp [slabBraid, trackPosition]
  | c :: w, h, x => by
    have hc : c.1 + 1 < N := h c List.mem_cons_self
    rw [show c :: w = [c] ++ w from rfl, slabBraid_append, slabBraid_singleton, map_mul,
      Equiv.Perm.mul_apply,
      toPerm_slabBraid w (fun d hd => h d (List.mem_cons_of_mem _ hd))]
    refine congrArg (trackPosition w) ?_
    have e : toPerm N (if c.2 then σNat N c.1 else (σNat N c.1)⁻¹) =
        Equiv.swap ⟨c.1, by omega⟩ ⟨c.1 + 1, hc⟩ := by
      rw [σNat_of_lt (by omega : c.1 < N - 1)]
      cases c.2 <;> simp [toPerm_σ, adjSwap]
    rw [e]
    simp only [Equiv.swap_apply_def, Fin.ext_iff]
    split_ifs <;> simp_all

theorem trackPosition_append (u v : List (ℕ × Bool)) (x : ℕ) :
    trackPosition (u ++ v) x = trackPosition v (trackPosition u x) := by
  simp [trackPosition]

theorem gatherLegs_succ (m : ℕ) :
    gatherLegs (m + 1) = gatherLegs m ++ (List.range m).map fun i => (2 * m - 1 - i, true) := by
  simp [gatherLegs, List.range_succ]

/-- Gathering carries the leg `2a` to the place `a` and does not move what is further right. -/
theorem trackPosition_gatherLegs : ∀ m, (∀ a < m, trackPosition (gatherLegs m) (2 * a) = a) ∧
    ∀ x, 2 * m - 1 ≤ x → trackPosition (gatherLegs m) x = x
  | 0 => ⟨fun a ha => absurd ha (by omega), fun _ _ => rfl⟩
  | m + 1 => by
    obtain ⟨h1, h2⟩ := trackPosition_gatherLegs m
    have hblock : ∀ j ≤ m,
        trackPosition ((List.range j).map fun i => (2 * m - 1 - i, true)) (2 * m) = 2 * m - j ∧
          ∀ x, x < 2 * m - j ∨ 2 * m < x →
            trackPosition ((List.range j).map fun i => (2 * m - 1 - i, true)) x = x := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨rfl, fun _ _ => rfl⟩
      | succ j ih =>
        intro hj
        obtain ⟨e, e'⟩ := ih (by omega)
        rw [List.range_succ, List.map_append]
        refine ⟨?_, fun x hx => ?_⟩
        · rw [trackPosition_append, e]
          simp only [trackPosition, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
            Equiv.swap_apply_def]
          split_ifs <;> omega
        · rw [trackPosition_append, e' x (by omega)]
          simp only [trackPosition, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
            Equiv.swap_apply_def]
          split_ifs <;> omega
    obtain ⟨e, e'⟩ := hblock m le_rfl
    refine ⟨fun a ha => ?_, fun x hx => ?_⟩
    · rw [gatherLegs_succ, trackPosition_append]
      rcases Nat.lt_or_ge a m with h | h
      · rw [h1 a h, e' a (by omega)]
      · obtain rfl : a = m := by omega
        rw [h2 _ (by omega), e]
        omega
    · rw [gatherLegs_succ, trackPosition_append, h2 x (by omega), e' x (by omega)]

/-- The gathered strand `a` comes from the leg `2a`. -/
theorem toPerm_slabBraid_gatherLegs (a : Fin m) :
    toPerm (2 * m) (slabBraid (2 * m) (gatherLegs m))⁻¹ ⟨a, by omega⟩ = ⟨2 * a, by omega⟩ := by
  rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
  refine Fin.ext (((toPerm_slabBraid _ (fun c hc => ?_) _).trans
    ((trackPosition_gatherLegs m).1 a a.2)).symm)
  simp only [gatherLegs, List.mem_flatMap, List.mem_range, List.mem_map] at hc
  obtain ⟨b, hb, i, hi, rfl⟩ := hc
  dsimp only
  omega

end FiniteTypeFoundations

end
