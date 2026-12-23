/-
The generators of a crossing and a maximum away from it.
-/
import Canon.Lemmas.BorderedKnot.Invariance.FarMaximum.MaximumPush
import Canon.Lemmas.BorderedKnot.CrossingVanishing

/-!
# A crossing and a maximum away from it

A crossing of the points `i`, `i + 1` above a maximum at `d` that does not separate them and the
crossing of their images below the maximum have the same pairs of generators: the corners agree
and so do the counts at the maximum.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `BorderedKnot.CapPast`: corresponding pairs of generators.

## Main results

* `BorderedKnot.exists_capPast_above`, `BorderedKnot.exists_capPast_below`: the correspondence.
-/

namespace BorderedKnot

open SliceState

variable {m k i d : ℕ}

/-- The crossing `Y` below the generator `u` of a maximum corresponds to the generator `z` of the
maximum below the crossing `X`. -/
structure CapPast (Y : CrossingState (m + 2) (k + 1) (shiftUp d i)) (u : MaxGen m k d)
    (X : CrossingState m k i) (z : MaxGen m k d) : Prop where
  corner : Y.corner = X.corner
  upper : Y.upper = u.1
  lower : Y.lower = z.1
  above : aboveMaximum u.1 u.2 = X.upper
  below : aboveMaximum z.1 z.2 = X.lower

/-- A crossing state is fixed by its corner and the state above it. -/
theorem CrossingState.eq_of_corner {X X' : CrossingState m k i} (h : X.corner = X'.corner)
    (h' : X.upper = X'.upper) : X = X' :=
  Subtype.ext (Prod.ext h h')

/-- The positions of a crossing away from a maximum are moved together. -/
theorem shiftUp_succ (hdi : d ≠ i + 1) : shiftUp d (i + 1) = shiftUp d i + 1 := by
  unfold shiftUp; split_ifs <;> omega

/-- A corner that fits below a maximum fits above it. -/
theorem fits_above (hi : 1 ≤ i) (hd : 1 ≤ d) (hdi : d ≠ i + 1) {y y' : Finset ℕ}
    (h : MaxPair d y y') {q : Corner}
    (hq : q.Fits (shiftUp d i) y) : q.Fits i y' := by
  obtain ⟨-, -, hlo, hmid, hhi⟩ := h
  rcases lt_or_ge i d with hid | hid <;>
    cases q <;> simp only [Corner.Fits, shiftUp, hid, hid.not_gt, if_true, if_false] at hq ⊢ <;>
      grind

/-- The states below corresponding crossings correspond. -/
theorem maxPair_lowerState (hi : 1 ≤ i) (hd : 1 ≤ d) (hdi : d ≠ i + 1) {y y' : Finset ℕ}
    (h : MaxPair d y y')    {q : Corner} (hq : q.Fits (shiftUp d i) y) :
    MaxPair d (q.lowerState (shiftUp d i) y) (q.lowerState i y') := by
  obtain ⟨hmem, hone, hlo, hmid, hhi⟩ := h
  rcases lt_or_ge i d with hid | hid <;> constructor <;> cases q <;>
    simp only [Corner.Fits, Corner.lowerState, shiftUp, hid, hid.not_gt, if_true, if_false,
      Finset.mem_insert, Finset.mem_erase] at hq ⊢ <;> grind

/-- The count at a maximum is kept by a crossing away from it. -/
theorem CapPast.count {Y : CrossingState (m + 2) (k + 1) (shiftUp d i)} {u : MaxGen m k d}
    {X : CrossingState m k i} {z : MaxGen m k d} (h : CapPast Y u X z) (hdi : d ≠ i + 1) :
    countFrom z.1.1 d = countFrom u.1.1 d := by
  rw [← h.lower, ← h.upper]
  exact CrossingLocal.OutOK.countFrom_lower Y (shiftUp_ne d i).1.symm
    (by unfold shiftUp; split_ifs <;> omega)

/-- Differences of counts above and below agree at the two positions. -/
theorem CapPast.gap {Y Y' : CrossingState (m + 2) (k + 1) (shiftUp d i)} {u u' : MaxGen m k d}
    {X X' : CrossingState m k i} {z z' : MaxGen m k d} (h : CapPast Y u X z)
    (h' : CapPast Y' u' X' z') (t : ℕ) :
    countFrom Y.upper.1 (shiftUp d t) - countFrom Y'.upper.1 (shiftUp d t) =
      countFrom X.upper.1 t - countFrom X'.upper.1 t := by
  rw [h.upper, h'.upper, ← h.above, ← h'.above]
  exact (maxPair_aboveMaximum u.1 u.2).countFrom_sub_shiftUp (maxPair_aboveMaximum u'.1 u'.2) t

/-- Every crossing below a maximum corresponds to one above it. -/
theorem exists_capPast_above (hi : 1 ≤ i) (him : i + 1 ≤ m) (hdi : d ≠ i + 1)
    (Y : CrossingState (m + 2) (k + 1) (shiftUp d i)) (u : MaxGen m k d) (hu : Y.upper = u.1) :
    ∃ (X : CrossingState m k i) (z : MaxGen m k d), CapPast Y u X z := by
  have hp := maxPair_aboveMaximum u.1 u.2
  have hY : Y.corner.Fits (shiftUp d i) u.1.1 := hu ▸ Y.2.2
  let X : CrossingState m k i :=
    ⟨(Y.corner, aboveMaximum u.1 u.2), ⟨hi, him⟩, fits_above hi u.2.1.1 hdi hp hY⟩
  have hl : MaxPair d Y.lower.1 X.lower.1 := by
    show MaxPair d (Y.corner.lowerState (shiftUp d i) Y.upper.1) _
    rw [hu]
    exact maxPair_lowerState hi u.2.1.1 hdi hp hY
  let z : MaxGen m k d := ⟨Y.lower, u.2.1, hl.mem, hl.one⟩
  exact ⟨X, z, rfl, hu, rfl, rfl,
    Subtype.ext ((maxPair_aboveMaximum z.1 z.2).upper_ext hl)⟩

/-- Every crossing above a maximum corresponds to one below it. -/
theorem exists_capPast_below (hi : 1 ≤ i) (him : i + 1 ≤ m) (hdi : d ≠ i + 1)
    (X : CrossingState m k i) (z : MaxGen m k d) (hz : aboveMaximum z.1 z.2 = X.lower) :
    ∃ (Y : CrossingState (m + 2) (k + 1) (shiftUp d i)) (u : MaxGen m k d), CapPast Y u X z := by
  obtain ⟨hd, hdm⟩ := z.2.1
  have hr := count_mem_range z
  rw [hz] at hr
  have hc : ∀ t, countFrom X.lower.1 t = countFrom X.upper.1 t +
      (if t = i then (if X.corner = .west then 1 else 0)
        else if t = i + 1 then (if X.corner = .east then -1 else 0) else 0) :=
    CrossingLocal.countFrom_lowerState hi X.2.2
  obtain ⟨u, hu, hun⟩ := exists_maxGen X.upper hd hdm (n := countFrom z.1.1 d)
    (by have := hc d; split_ifs at this <;> omega)
    (by have := hc (d - 1); split_ifs at this <;> omega)
  have hp := maxPair_aboveMaximum u.1 u.2
  rw [hu] at hp
  have hq := maxPair_aboveMaximum z.1 z.2
  rw [hz] at hq
  have hfit : X.corner.Fits (shiftUp d i) u.1.1 := by
    have e₁ := hp.countFrom_c
    have e₂ := hq.countFrom_c
    have e₃ := hc d
    have hX : X.corner.Fits i X.upper.1 := X.2.2
    have hmem : ∀ a, a ∈ X.lower.1 ↔ a ∈ X.corner.lowerState i X.upper.1 := fun _ => Iff.rfl
    obtain ⟨-, hone, hlo, hmid, hhi⟩ := hp
    obtain ⟨-, -, -, hmid', -⟩ := hq
    rw [hmem] at hmid'
    generalize X.corner = q at *
    cases q <;>
      simp only [Corner.Fits, Corner.lowerState, shiftUp, ind, Finset.mem_insert,
        Finset.mem_erase, reduceCtorEq, if_true, if_false, ite_self, add_zero] at * <;>
      grind
  let Y : CrossingState (m + 2) (k + 1) (shiftUp d i) :=
    ⟨(X.corner, u.1), ⟨by unfold shiftUp; split_ifs <;> omega,
      by unfold shiftUp; split_ifs <;> omega⟩, hfit⟩
  obtain ⟨X', z', h⟩ := exists_capPast_above hi him hdi Y u rfl
  obtain rfl : X' = X := CrossingState.eq_of_corner h.corner.symm (h.above.symm.trans hu)
  obtain rfl : z' = z := maxGen_ext (h.below.trans hz.symm) ((h.count hdi).trans hun)
  exact ⟨Y, u, h⟩

end BorderedKnot
