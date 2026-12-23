/-
The band of a plat with a braid on the gathered left legs.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Proofs.Slots.LineCap.GatherLayers
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Forms

/-!
# The band of a slot cap

The `2 m` legs of `m` cups, the left ones gathered on the left behind the right ones, braided
there by a pure word and spread out again.

## Main definitions

* `FiniteTypeFoundations.LineCap.bandWord`.

## Main results

* `FiniteTypeFoundations.LineCap.positions_bandWord`, `band_side`, `band_x_lt`, `band_middle`.
-/

open Set
open Canon (BraidWord BraidGroup.left BraidGroup.right BraidGroup.toPerm BraidGroup.ofWord)
open Canon.BraidWord (Layer)

noncomputable section

namespace FiniteTypeFoundations.LineCap

variable {m : ℕ}

/-- The left legs gathered, from the top down. -/
def topWord (m : ℕ) : BraidWord (2 * m) :=
  (List.finRange m).flatMap fun a : Fin m => List.ofFn fun i : Fin (a : ℕ) =>
    (⟨2 * (a : ℕ) - 1 - i, by have := a.isLt; have := i.isLt; omega⟩, false)

/-- The left legs spread out again, from the top down. -/
def lowWord (m : ℕ) : BraidWord (2 * m) := (topWord m).reverse.map fun c => (c.1, !c.2)

/-- A word of the left legs among all legs. -/
def leftWord (w : BraidWord m) : BraidWord (2 * m) :=
  w.map fun c => (⟨c.1, by have := c.1.isLt; omega⟩, c.2)

/-- The whole band. -/
def bandWord (w : BraidWord m) : BraidWord (2 * m) := topWord m ++ leftWord w ++ lowWord m

theorem positions_topWord (m : ℕ) :
    positions (topWord m) = undoCrossings (gatherLegs m) := by
  simp only [positions, topWord, undoCrossings, gatherLegs, List.map_reverse, List.map_flatMap,
    List.map_ofFn, List.map_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  refine congrArg List.reverse (List.flatMap_congr fun a _ => ?_)
  rw [List.ofFn_eq_map]
  rfl

theorem positions_lowWord (m : ℕ) : positions (lowWord m) = gatherLegs m := by
  have h := congrArg undoCrossings (positions_topWord m)
  simp only [positions, lowWord, undoCrossings, List.map_reverse, List.reverse_reverse,
    List.map_map, Function.comp_def, Bool.not_not, List.map_id'] at h ⊢
  exact h

theorem positions_leftWord (w : BraidWord m) : positions (leftWord w) = positions w := by
  simp [positions, leftWord, List.map_reverse, List.map_map, Function.comp_def]

theorem positions_bandWord (w : BraidWord m) :
    positions (bandWord w) = gatherLegs m ++ positions w ++ undoCrossings (gatherLegs m) := by
  have h : ∀ u v : BraidWord (2 * m), positions (u ++ v) = positions v ++ positions u :=
    fun u v => by simp [positions]
  rw [bandWord, h, h, positions_topWord, positions_leftWord, positions_lowWord, List.append_assoc]

/-! ### Sorting -/

/-- The colours of the legs when the first `a` pairs are gathered. -/
def partlyGathered (a p : ℕ) : Bool := if p < 2 * a then decide (p < a) else decide (p % 2 = 0)

/-- The colours of the legs when the pair `a` has moved `i` places. -/
def movingLeg (a i p : ℕ) : Bool :=
  if p < a then true
  else if p ≤ 2 * a then decide (p + i = 2 * a) else decide (p % 2 = 0)

theorem sorts_moving (a : Fin m) :
    ∀ k, k ≤ (a : ℕ) → Sorts (n := 2 * m)
      ((List.ofFn fun i : Fin (a : ℕ) => ((⟨2 * (a : ℕ) - 1 - i, by
        have := a.isLt; have := i.isLt; omega⟩ : Fin (2 * m - 1)), false)).take k)
      (partlyGathered a) (movingLeg a k) := by
  intro k hk
  induction k with
  | zero =>
    intro p _
    simp only [partlyGathered, movingLeg]
    split_ifs <;> simp <;> omega
  | succ k ih =>
    rw [List.take_add_one, List.getElem?_ofFn, dif_pos (by omega : k < (a : ℕ))]
    refine (ih (by omega)).append ⟨?_, ?_, fun p _ => ?_⟩
    · simp only [movingLeg]
      split_ifs <;> first | omega | (simp; omega)
    · simp only [movingLeg]
      split_ifs <;> simp <;> omega
    · simp only [swapColours, movingLeg, Equiv.swap_apply_def]
      split_ifs <;> first | rfl | omega | (simp only [decide_eq_decide]; omega)

theorem sorts_topWord (m : ℕ) :
    Sorts (topWord m) (fun p => decide (p % 2 = 0)) (fun p => decide (p < m)) := by
  have key : ∀ k ≤ m, Sorts (n := 2 * m) (((List.finRange m).take k).flatMap fun a : Fin m =>
      List.ofFn fun i : Fin (a : ℕ) =>
        ((⟨2 * (a : ℕ) - 1 - i, by have := a.isLt; have := i.isLt; omega⟩ : Fin (2 * m - 1)),
          false)) (fun p => decide (p % 2 = 0)) (partlyGathered k) := by
    intro k hk
    induction k with
    | zero => intro p _; simp [partlyGathered]
    | succ k ih =>
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk), Option.toList_some,
        List.flatMap_append, List.flatMap_singleton, List.getElem_finRange]
      refine (ih (by omega)).append ?_
      have h := sorts_moving (Fin.cast (List.length_finRange) ⟨k, by simpa using hk⟩) k le_rfl
      rw [List.take_of_length_le (by simp)] at h
      refine h.congr fun p _ => ?_
      simp only [movingLeg, partlyGathered, Fin.val_cast]
      split_ifs <;> first | rfl | omega | (simp only [decide_eq_decide]; omega) | (simp; omega)
  have h := key m le_rfl
  rw [List.take_of_length_le (by simp)] at h
  refine h.congr fun p hp => ?_
  simp [partlyGathered, hp]

/-- The place of a leg. -/
def legPlace (e : Fin m × Bool) : Fin (2 * m) :=
  ⟨2 * e.1 + if e.2 then 1 else 0, by have := e.1.isLt; split_ifs <;> omega⟩

/-- The place of a leg when they are gathered. -/
def gatheredPlace (e : Fin m × Bool) : Fin (2 * m) :=
  if e.2 then ⟨m + e.1, by have := e.1.isLt; omega⟩ else ⟨e.1, by have := e.1.isLt; omega⟩

theorem colour_legPlace (e : Fin m × Bool) :
    decide ((legPlace e : ℕ) % 2 = 0) = !e.2 := by
  obtain ⟨a, _ | _⟩ := e <;> simp [legPlace, Nat.add_mod]

theorem legPlace_strictMono {a a' : Fin m} (b : Bool) (h : a < a') :
    legPlace (a, b) < legPlace (a', b) := by
  have : (a : ℕ) < a' := h
  simp only [legPlace, Fin.lt_def]
  omega

theorem bottom_topWord (e : Fin m × Bool) :
    Layer.bottom (Layer.ofWord (topWord m)) (legPlace e) = gatheredPlace e := by
  set π := Layer.bottom (Layer.ofWord (topWord m)) with hπ
  have hcol : ∀ e : Fin m × Bool, ((π (legPlace e) : ℕ) < m ↔ e.2 = false) := fun e => by
    have := ((sorts_topWord m).bottom_spec (legPlace e)).1
    rw [colour_legPlace, ← hπ] at this
    cases hb : e.2 <;> simp [hb] at this ⊢ <;> omega
  have hmono : ∀ b : Bool, ∀ a a' : Fin m, a < a' →
      π (legPlace (a, b)) < π (legPlace (a', b)) := fun b a a' h =>
    ((sorts_topWord m).bottom_spec _).2 _
      (by rw [colour_legPlace, colour_legPlace]) (legPlace_strictMono b h)
  obtain ⟨a, b⟩ := e
  cases b
  · let f : Fin m → Fin m := fun a => ⟨π (legPlace (a, false)), (hcol _).2 rfl⟩
    have hf : StrictMono f := fun a a' h => hmono false a a' h
    have := congrFun ((StrictMono.range_inj hf strictMono_id).1 (by
      rw [range_id, range_eq_univ]
      exact (Finite.injective_iff_surjective.1 hf.injective))) a
    exact Fin.ext (by simpa [f, gatheredPlace] using congrArg Fin.val this)
  · have hge : ∀ a : Fin m, m ≤ (π (legPlace (a, true)) : ℕ) := fun a =>
      not_lt.1 fun h => by simpa using (hcol (a, true)).1 h
    let f : Fin m → Fin m := fun a =>
      ⟨(π (legPlace (a, true)) : ℕ) - m, by have := (π (legPlace (a, true))).isLt; omega⟩
    have hf : StrictMono f := fun a a' h => by
      have h1 := hge a
      have h2 : (π (legPlace (a, true)) : ℕ) < π (legPlace (a', true)) := hmono true a a' h
      simp only [f, Fin.lt_def]
      omega
    have := congrFun ((StrictMono.range_inj hf strictMono_id).1 (by
      rw [range_id, range_eq_univ]
      exact (Finite.injective_iff_surjective.1 hf.injective))) a
    have h1 := hge a
    have h2 : (f a : ℕ) = a := congrArg Fin.val this
    refine Fin.ext ?_
    simp only [f] at h2
    simp only [gatheredPlace, if_true]
    omega

/-! ### The strands of the middle word -/

theorem leftWord_strand (w : BraidWord m) (p : Fin (2 * m)) (u : ℝ) :
    (∀ h : (p : ℕ) < m,
      Layer.x (Layer.ofWord (leftWord w)) p u = Layer.x (Layer.ofWord w) ⟨p, h⟩ u ∧
      Layer.y (Layer.ofWord (leftWord w)) p u = Layer.y (Layer.ofWord w) ⟨p, h⟩ u ∧
      (Layer.bottom (Layer.ofWord (leftWord w)) p : ℕ) =
        Layer.bottom (Layer.ofWord w) ⟨p, h⟩) ∧
    (m ≤ (p : ℕ) → Layer.x (Layer.ofWord (leftWord w)) p u = (p : ℝ) + 1 ∧
      Layer.y (Layer.ofWord (leftWord w)) p u = 0 ∧
      Layer.bottom (Layer.ofWord (leftWord w)) p = p) := by
  induction w generalizing p u with
  | nil => simp [leftWord, Layer.ofWord, Layer.x, Layer.y, Layer.bottom]
  | cons c w ih =>
    simp only [leftWord, Layer.ofWord, List.map_cons, Layer.x, Layer.y, Layer.bottom,
      Equiv.Perm.mul_apply, List.map_map] at ih ⊢
    have hc := c.1.isLt
    set q : Fin (2 * m) := Layer.perm (some ((⟨c.1, by omega⟩ : Fin (2 * m - 1)),
      if c.2 then (1 : ℝ) else -1)) p with hq
    have hqv : (q : ℕ) = Equiv.swap (c.1 : ℕ) ((c.1 : ℕ) + 1) (p : ℕ) := coe_swap _ p
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hqlt : (q : ℕ) < m := by
        rw [hqv, Equiv.swap_apply_def]
        split_ifs <;> omega
      have hqq : (⟨q, hqlt⟩ : Fin m) =
          Layer.perm (some (c.1, if c.2 then (1 : ℝ) else -1)) ⟨p, h⟩ :=
        Fin.ext (hqv.trans (coe_perm c ⟨p, h⟩).symm)
      obtain ⟨h1, h2, h3⟩ := (ih q (u - 1)).1 hqlt
      rw [hqq] at h1 h2 h3
      refine ⟨?_, ?_, h3⟩
      · rw [h1, ← hqq]
      · rw [h2]
        simp [Layer.push, BraidGroup.left, BraidGroup.right, Fin.ext_iff]
    · have hqp : q = p := Fin.ext (by rw [hqv, Equiv.swap_apply_def]; split_ifs <;> omega)
      obtain ⟨h1, h2, h3⟩ := (ih q (u - 1)).2 (by rw [hqp]; exact h)
      rw [hqp] at h1 h2 h3 ⊢
      refine ⟨by rw [h1]; ring, ?_, h3⟩
      rw [h2]
      have hp1 : (p : ℕ) ≠ c.1 := by omega
      have hp2 : (p : ℕ) ≠ (c.1 : ℕ) + 1 := by omega
      simp [Layer.push, BraidGroup.left, BraidGroup.right, Fin.ext_iff, hp1, hp2]

/-! ### The strands of the band -/

variable (w : BraidWord m)

/-- The first coordinate of a leg in the band at a depth, in the places of the legs. -/
def bandX (e : Fin m × Bool) (u : ℝ) : ℝ :=
  Layer.x (Layer.ofWord (bandWord w)) (legPlace e) u

/-- The second coordinate of a leg in the band at a depth. -/
def bandY (e : Fin m × Bool) (u : ℝ) : ℝ :=
  Layer.y (Layer.ofWord (bandWord w)) (legPlace e) u

theorem contDiff_bandX (e : Fin m × Bool) : ContDiff ℝ (⊤ : ℕ∞) (bandX w e) :=
  Layer.contDiff_x _ _

theorem contDiff_bandY (e : Fin m × Bool) : ContDiff ℝ (⊤ : ℕ∞) (bandY w e) :=
  Layer.contDiff_y _ _

theorem bandX_of_nonpos (e : Fin m × Bool) {u : ℝ} (h : u ≤ 0) :
    bandX w e u = (legPlace e : ℝ) + 1 := Layer.x_above _ _ h

theorem bandY_of_nonpos (e : Fin m × Bool) {u : ℝ} (h : u ≤ 0) : bandY w e u = 0 :=
  Layer.y_above _ _ h

theorem bandX_mem (e : Fin m × Bool) (u : ℝ) :
    (1 ≤ bandX w e u ∧ bandX w e u ≤ 2 * (m : ℝ)) ∧ |bandY w e u| ≤ 1 / 2 := by
  have h := Layer.bounds (Layer.ofWord (bandWord w)) (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    cases y.2 <;> simp [Layer.coeff]) (legPlace e) u
  simpa [bandX, bandY] using h

theorem band_injective {e e' : Fin m × Bool} {u : ℝ} (hx : bandX w e u = bandX w e' u)
    (hy : bandY w e u = bandY w e' u) : e = e' := by
  have h := Layer.injective_of_coeff_ne_zero _ (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    cases y.2 <;> simp [Layer.coeff]) hx hy
  obtain ⟨a, b⟩ := e
  obtain ⟨a', b'⟩ := e'
  simp only [legPlace, Fin.ext_iff] at h
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, if_false, if_true] at h <;>
    first | (obtain rfl : a = a' := Fin.ext (by omega); rfl) | omega

variable {w} (hw : BraidGroup.toPerm (BraidGroup.ofWord w) = 1)

include hw

theorem bottom_leftWord_gatheredPlace (e : Fin m × Bool) :
    Layer.bottom (Layer.ofWord (leftWord w)) (gatheredPlace e) = gatheredPlace e := by
  obtain ⟨a, _ | _⟩ := e
  · have h := ((leftWord_strand w (gatheredPlace (a, false)) 0).1 a.isLt).2.2
    rw [Layer.bottom_ofWord w, hw] at h
    exact Fin.ext h
  · exact ((leftWord_strand w (gatheredPlace (a, true)) 0).2 (Nat.le_add_right m a)).2.2

/-- The three parts of a leg in the band. -/
theorem band_parts (e : Fin m × Bool) (u : ℝ) :
    (u ≤ (topWord m).length →
      bandX w e u = Layer.x (Layer.ofWord (topWord m)) (legPlace e) u ∧
      bandY w e u = Layer.y (Layer.ofWord (topWord m)) (legPlace e) u) ∧
    ((topWord m).length ≤ u → u ≤ (topWord m).length + w.length →
      bandX w e u = Layer.x (Layer.ofWord (leftWord w)) (gatheredPlace e) (u - (topWord m).length) ∧
      bandY w e u =
        Layer.y (Layer.ofWord (leftWord w)) (gatheredPlace e) (u - (topWord m).length)) ∧
    ((topWord m).length + w.length ≤ u →
      bandX w e u = Layer.x (Layer.ofWord (lowWord m)) (gatheredPlace e)
        (u - (topWord m).length - w.length) ∧
      bandY w e u = Layer.y (Layer.ofWord (lowWord m)) (gatheredPlace e)
        (u - (topWord m).length - w.length)) := by
  have hlen : ∀ {n : ℕ} (v : BraidWord n), (Layer.ofWord v).length = v.length := fun v =>
    List.length_map _
  have hsplit : Layer.ofWord (bandWord w) =
      Layer.ofWord (topWord m) ++ (Layer.ofWord (leftWord w) ++ Layer.ofWord (lowWord m)) := by
    simp [bandWord, Layer.ofWord, List.map_append, List.append_assoc]
  have hll : (leftWord w).length = w.length := List.length_map _
  simp only [bandX, bandY, hsplit, Layer.x_append, Layer.y_append, bottom_topWord,
    bottom_leftWord_gatheredPlace hw, hlen, hll]
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_⟩
  · rw [Layer.x_above _ _ (by linarith : u - (topWord m).length ≤ 0),
      Layer.y_above _ _ (by linarith : u - (topWord m).length ≤ 0),
      Layer.x_above _ _ (by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)] :
        u - (topWord m).length - (w.length : ℝ) ≤ 0),
      Layer.y_above _ _ (by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)] :
        u - (topWord m).length - (w.length : ℝ) ≤ 0)]
    exact ⟨by ring, by ring⟩
  · rw [Layer.x_below (Layer.ofWord (topWord m)) _ (by rw [hlen]; exact h1),
      Layer.y_below (Layer.ofWord (topWord m)) _ (by rw [hlen]; exact h1), bottom_topWord,
      Layer.x_above (Layer.ofWord (lowWord m)) _ (by linarith),
      Layer.y_above (Layer.ofWord (lowWord m)) _ (by linarith)]
    exact ⟨by ring, by ring⟩
  · rw [Layer.x_below (Layer.ofWord (topWord m)) _ (by rw [hlen]; linarith
        [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]),
      Layer.y_below (Layer.ofWord (topWord m)) _ (by rw [hlen]; linarith
        [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]), bottom_topWord,
      Layer.x_below (Layer.ofWord (leftWord w)) _ (by rw [hlen, hll]; linarith),
      Layer.y_below (Layer.ofWord (leftWord w)) _ (by rw [hlen, hll]; linarith),
      bottom_leftWord_gatheredPlace hw]
    exact ⟨by ring, by ring⟩

/-- Left legs are never in front of the plane outside the word, right legs never behind it. -/
theorem band_side (a : Fin m) (u : ℝ) :
    bandY w (a, true) u ≤ 0 ∧
      ((topWord m).length ≤ u ∧ u ≤ (topWord m).length + w.length ∨
        0 ≤ bandY w (a, false) u) := by
  obtain ⟨t1, t2, t3⟩ := band_parts hw (a, true) u
  obtain ⟨f1, -, f3⟩ := band_parts hw (a, false) u
  rcases le_total u (topWord m).length with h | h
  · refine ⟨(t1 h).2 ▸ ((sorts_topWord m).side _ u).2 ?_, Or.inr
      ((f1 h).2 ▸ ((sorts_topWord m).side _ u).1 ?_)⟩ <;> simp [legPlace, Nat.add_mod]
  rcases le_total u ((topWord m).length + w.length) with h' | h'
  · refine ⟨?_, Or.inl ⟨h, h'⟩⟩
    rw [(t2 h h').2, ((leftWord_strand w _ _).2 (Nat.le_add_right m a)).2.1]
  · refine ⟨(t3 h').2 ▸ ((sorts_topWord m).undo.side _ _).2 ?_, Or.inr
      ((f3 h').2 ▸ ((sorts_topWord m).undo.side _ _).1 ?_)⟩ <;> simp [gatheredPlace]

/-- Legs on one side keep their order outside the word, right legs everywhere. -/
theorem band_x_lt {a a' : Fin m} (b : Bool) (hlt : a < a') (u : ℝ)
    (h : b = false → u ≤ (topWord m).length ∨ (topWord m).length + w.length ≤ u) :
    bandX w (a, b) u < bandX w (a', b) u := by
  obtain ⟨p1, p2, p3⟩ := band_parts hw (a, b) u
  obtain ⟨q1, q2, q3⟩ := band_parts hw (a', b) u
  have hg : gatheredPlace (a, b) < gatheredPlace (a', b) := by
    cases b <;> simp only [gatheredPlace, Bool.false_eq_true, if_false, if_true, Fin.lt_def] <;>
      have : (a : ℕ) < a' := hlt <;> omega
  rcases le_total u (topWord m).length with h1 | h1
  · rw [(p1 h1).1, (q1 h1).1]
    exact (sorts_topWord m).x_lt (by rw [colour_legPlace, colour_legPlace])
      (legPlace_strictMono b hlt) u
  rcases le_total u ((topWord m).length + w.length) with h2 | h2
  · cases b
    · rcases h rfl with h' | h'
      · obtain rfl : u = (topWord m).length := le_antisymm h' h1
        rw [(p1 le_rfl).1, (q1 le_rfl).1]
        exact (sorts_topWord m).x_lt (by rw [colour_legPlace, colour_legPlace])
          (legPlace_strictMono false hlt) _
      · rw [(p3 h').1, (q3 h').1]
        exact (sorts_topWord m).undo.x_lt (by simp [gatheredPlace]) hg _
    · rw [(p2 h1 h2).1, (q2 h1 h2).1, ((leftWord_strand w _ _).2 (Nat.le_add_right m a)).1,
        ((leftWord_strand w _ _).2 (Nat.le_add_right m a')).1]
      have : ((gatheredPlace (a, true) : ℕ) : ℝ) < (gatheredPlace (a', true) : ℕ) := by
        exact_mod_cast hg
      linarith
  · rw [(p3 h2).1, (q3 h2).1]
    exact (sorts_topWord m).undo.x_lt (by cases b <;> simp [gatheredPlace]) hg _

/-- In the word the left legs are the strands of the word. -/
theorem band_middle (a : Fin m) {u : ℝ} (h1 : (topWord m).length ≤ u)
    (h2 : u ≤ (topWord m).length + w.length) :
    bandX w (a, false) u = Layer.x (Layer.ofWord w) a (u - (topWord m).length) ∧
      bandY w (a, false) u = Layer.y (Layer.ofWord w) a (u - (topWord m).length) := by
  obtain ⟨e1, e2⟩ := (band_parts hw (a, false) u).2.1 h1 h2
  obtain ⟨k1, k2, -⟩ := (leftWord_strand w (gatheredPlace (a, false))
    (u - (topWord m).length)).1 a.isLt
  exact ⟨e1.trans k1, e2.trans k2⟩

/-- Below the band the legs are back in their places. -/
theorem bandX_of_ge (e : Fin m × Bool) {u : ℝ} (h : ((bandWord w).length : ℝ) ≤ u) :
    bandX w e u = (legPlace e : ℝ) + 1 ∧ bandY w e u = 0 := by
  have hl : ((Layer.ofWord (bandWord w)).length : ℝ) ≤ u := by simpa [Layer.ofWord] using h
  refine ⟨?_, Layer.y_below _ _ hl⟩
  rw [bandX, Layer.x_below _ _ hl]
  have ha : ∀ u v : BraidWord (2 * m), Layer.ofWord (u ++ v) = Layer.ofWord u ++ Layer.ofWord v :=
    fun u v => List.map_append
  simp only [bandWord, ha, Layer.bottom_append, Equiv.Perm.mul_apply]
  rw [bottom_topWord, bottom_leftWord_gatheredPlace hw]
  have hb : Layer.bottom (Layer.ofWord (lowWord m)) (gatheredPlace e) = legPlace e := by
    rw [← bottom_topWord, ← Equiv.Perm.mul_apply, lowWord, bottom_undo]
    rfl
  rw [hb]

end FiniteTypeFoundations.LineCap

end
