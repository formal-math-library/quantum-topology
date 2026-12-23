/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.LayoutBook
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Opened
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Push

/-!
# The book cut along the rectangles, opened in the drawn book

A point of the page at a time of one turn is carried along the braid to a point of the drawn book,
which is opened and pushed.  Straightened at the link, two such points are one exactly if they are
one point of the book cut along the open rectangles of the coupons.

## Main definitions

* `FieldTheoryResults.CutExterior.turnedPoint`: the point of the drawn book over a point of the page.
* `FieldTheoryResults.CutExterior.Layout.LinkRel`: the pairs that are one point at the straightened link.

## Main results

* `FieldTheoryResults.CutExterior.exists_turnedPoint_eq`: the turned points fill the drawn book of a turn.
* `FieldTheoryResults.CutExterior.Layout.linkRel_pushMove_iff`: the push keeps these pairs.
* `FieldTheoryResults.CutExterior.Layout.linkRel_opened_of_glueOff`, `eqvGen_of_linkRel_opened`: they are the
  classes of the cut book.
-/

open Set Complex
open DefectTQFT.SurgeryHQFT.OpenBook

noncomputable section

namespace FieldTheoryResults.CutExterior

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The point of the drawn book over a point of the page at a time of one turn. -/
def turnedPoint (w : List (Fin (n - 1) × Bool)) (x : page n × Icc (0 : ℝ) 1) : ℂ × ℝ :=
  (turn w (w.length * (2 * (x.2 : ℝ) - 1 / 2)) x.1, x.2)

/-- Turning keeps the time. -/
theorem turnedPoint_snd (w : List (Fin (n - 1) × Bool)) (x : page n × Icc (0 : ℝ) 1) :
    (turnedPoint w x).2 = x.2 :=
  rfl

/-- The turned points depend continuously on the point and the time. -/
theorem continuous_turnedPoint (w : List (Fin (n - 1) × Bool)) : Continuous (turnedPoint w) :=
  ((continuous_turn w).comp
      (f := fun x : page n × Icc (0 : ℝ) 1 => ((x.1 : ℂ), (w.length : ℝ) * (2 * (x.2 : ℝ) - 1 / 2)))
      (by fun_prop)).prodMk (continuous_subtype_val.comp continuous_snd)

/-- Near a slot a turned point keeps its offset from the strand. -/
theorem turnedPoint_of_near {x : page n × Icc (0 : ℝ) 1} {k : Fin n} {o : ℂ}
    (e : (x.1 : ℂ) = k.val + o) (ho : ‖o‖ ≤ 1 / 10) :
    turnedPoint w x = (strandAt w k x.2 + o, (x.2 : ℝ)) := by
  have hmem : (x.2 : ℝ) ∈ Icc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1) := by simp
  refine Prod.ext ?_ rfl
  show turn w _ _ = _
  rw [e, turn_near w k _ ho, strandAt_of_mem w k hmem]
  simp

/-- A turned point near a strand comes from the point with this offset from the slot. -/
theorem eq_slot_add_of_near {x : page n × Icc (0 : ℝ) 1} {k : Fin n}
    (h : ‖(turnedPoint w x).1 - strandAt w k x.2‖ ≤ 1 / 10) :
    (x.1 : ℂ) = k.val + ((turnedPoint w x).1 - strandAt w k x.2) := by
  refine turn_injective w (w.length * (2 * (x.2 : ℝ) - 1 / 2)) ?_
  have hmem : (x.2 : ℝ) ∈ Icc ((0 : ℤ) : ℝ) ((0 : ℤ) + 1) := by simp
  rw [turn_near w k _ h, strandAt_of_mem w k hmem]
  simp [turnedPoint]

/-- A turned point off the box is the point itself. -/
theorem turnedPoint_fst_of_notMem_box {x : page n × Icc (0 : ℝ) 1}
    (h : (turnedPoint w x).1 ∉ box n) : (turnedPoint w x).1 = x.1 :=
  turn_of_notMem_box w _ fun hb => h ((turn_mem_box_iff w _ _).2 hb)

/-- A turned point lies in the drawn book of one turn. -/
theorem turnedPoint_mem (x : page n × Icc (0 : ℝ) 1) :
    turnedPoint w x ∈ Layout.bookDomain w := by
  refine ⟨x.2.2, ?_, fun k => ?_⟩
  · by_cases h : (turnedPoint w x).1 ∈ box n
    · exact (norm_add_nine_lt_of_safe h.2.1.le h.1.le h.2.2.le).le
    · rw [turnedPoint_fst_of_notMem_box h]
      exact x.1.2.1
  · by_contra hlt
    have e := eq_slot_add_of_near (k := k) ((not_le.1 hlt).le.trans (by norm_num))
    have hk := x.1.2.2 k
    rw [e, add_sub_cancel_left] at hk
    exact hlt hk

/-- **The turned points fill the drawn book of one turn.** -/
theorem exists_turnedPoint_eq {y : ℂ × ℝ} (hy : y ∈ Layout.bookDomain w) :
    ∃ x, turnedPoint w x = y := by
  set s := (w.length : ℝ) * (2 * y.2 - 1 / 2) with hs
  set p := turnInv w s y.1
  have e : turn w s p = y.1 := turn_turnInv w s y.1
  have hp : p ∈ page n := by
    refine ⟨?_, fun k => ?_⟩
    · by_cases h : p ∈ box n
      · exact (norm_add_nine_lt_of_safe h.2.1.le h.1.le h.2.2.le).le
      · rw [← turn_of_notMem_box w s h, e]
        exact hy.2.1
    · by_contra hlt
      have h := hy.2.2 k
      rw [← e, ← add_sub_cancel (k.val : ℂ) p,
        turn_near w k s ((not_le.1 hlt).le.trans (by norm_num)),
        strandAt_of_mem w k (j := 0) (by simpa using hy.1)] at h
      simp [hs] at h
      linarith [not_le.1 hlt]
  exact ⟨(⟨p, hp⟩, ⟨y.2, hy.1⟩), Prod.ext e rfl⟩

/-- Turning is injective. -/
theorem turnedPoint_injective : Function.Injective (turnedPoint w) := fun x y e => by
  have h₂ : x.2 = y.2 := Subtype.ext (congrArg Prod.snd e)
  have h₁ := congrArg Prod.fst e
  simp only [turnedPoint, h₂] at h₁
  exact Prod.ext (Subtype.ext (turn_injective w _ h₁)) h₂

/-- At the start of a turn nothing is turned. -/
theorem turnedPoint_zero {x : page n × Icc (0 : ℝ) 1} (h : (x.2 : ℝ) = 0) :
    turnedPoint w x = ((x.1 : ℂ), 0) := by
  refine Prod.ext (turn_of_nonpos w ?_ _) h
  rw [h]
  nlinarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]

/-- At the end of a turn the point is moved by the monodromy. -/
theorem turnedPoint_one {x : page n × Icc (0 : ℝ) 1} (h : (x.2 : ℝ) = 1) :
    turnedPoint w x = ((pageMonodromy w x.1 : ℂ), 1) := by
  refine Prod.ext (turn_of_length_le w ?_ _) h
  rw [h]
  nlinarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]

/-- On the circle about a slot the monodromy moves the slot alone. -/
theorem coe_iterate_pageMonodromy {p : page n} {k : Fin n} {o : ℂ} (e : (p : ℂ) = k.val + o)
    (ho : ‖o‖ ≤ 1 / 10) (m : ℕ) :
    (((pageMonodromy w)^[m] p : page n) : ℂ) = ((Braid.strandPerm w ^ m) k).val + o := by
  induction m with
  | zero => simpa using e
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
    show monodromy w _ = _
    rw [ih, monodromy, turn_length_near w _ ho]

/-- The points of the circles about the slots are not inside. -/
theorem notMem_innerPage_of_circle {p : page n} {k : Fin n} (h : ‖(p : ℂ) - k.val‖ = 1 / 20) :
    p ∉ innerPage n := fun hp => (hp.2 k).ne' h

namespace Layout

variable (L : Layout w)

/-- An opened point either lies next to the strand of an arc or has kept its place among the
strands. -/
theorem opened_cases {X : ℂ × ℝ} (hX : X ∈ bookDomain w) :
    (∃ k ∈ L.arcSlots, ‖(L.opened X).1 - strandAt w k (L.opened X).2‖ ≤ 1 / 16) ∨
      (L.opened X).1 = X.1 ∧ ∀ k, strandAt w k (L.opened X).2 = strandAt w k X.2 := by
  by_cases hp : ∃ p : L.Leg, ‖L.holeAt p X‖ ≤ 1 / 16
  · obtain ⟨p, hp⟩ := hp
    refine Or.inl ⟨_, L.leg_mem_arcSlots p, ?_⟩
    obtain ⟨hy, hs, -⟩ := L.strip_facts hX hp
    obtain ⟨⟨-, hu⟩, -⟩ := close_open hy hs
    rw [L.opened_of_near hp, L.legPoint_near hX hp]
    rw [stripWidth] at hu
    linarith
  · push Not at hp
    rw [L.opened_of_far hp]
    refine Or.inr ⟨rfl, fun k => ?_⟩
    simpa using strandAt_shiftTime w k (L.totalRamp_mem X.1) (r := 1) Nat.one_pos (T := X.2)
      (by simpa using hX.1)

/-- A point opened to the circle about a strand of no arc has the offset of its image. -/
theorem opened_of_link {X : ℂ × ℝ} (hX : X ∈ bookDomain w) {k : Fin n} (hk : k ∉ L.arcSlots)
    (h : ‖(L.opened X).1 - strandAt w k (L.opened X).2‖ = 1 / 20) :
    X.1 - strandAt w k X.2 = (L.opened X).1 - strandAt w k (L.opened X).2 := by
  rcases L.opened_cases hX with ⟨l, hl, hn⟩ | ⟨e, hst⟩
  · exact absurd (eq_of_near_strandAt w (k := l) (k' := k) (hn.trans_lt (by norm_num))
      (by rw [h]; norm_num) ▸ hl) hk
  · rw [e, hst]

/-- A point opened to the outer circle has stayed. -/
theorem opened_of_outer {X : ℂ × ℝ} (hX : X ∈ bookDomain w)
    (h : ‖(L.opened X).1 + 9‖ = n + 9) : (L.opened X).1 = X.1 := by
  rcases L.opened_cases hX with ⟨l, -, hn⟩ | ⟨e, -⟩
  · exact absurd h (norm_add_nine_lt_of_near_strandAt w (hn.trans (by norm_num))).ne
  · exact e

/-- The pairs of points that are one point of the drawn book straightened at the link. -/
def LinkRel (a b : ℂ × ℝ) : Prop :=
  (a.1 = b.1 ∧ ((∃ j : ℤ, b.2 = a.2 + j) ∨ ‖a.1 + 9‖ = n + 9)) ∨
    ∃ k k', k ∉ L.arcSlots ∧ (Braid.strandPerm w).SameCycle k k' ∧
      ‖a.1 - strandAt w k a.2‖ = 1 / 20 ∧ a.1 - strandAt w k a.2 = b.1 - strandAt w k' b.2

/-- The cycle of a slot of no arc has only slots of no arc. -/
theorem notMem_arcSlots_of_sameCycle {k k' : Fin n} (hk : k ∉ L.arcSlots)
    (h : (Braid.strandPerm w).SameCycle k k') : k' ∉ L.arcSlots := by
  obtain ⟨j, rfl⟩ := h
  exact fun h' => hk ((L.zpow_mem_arcSlots_iff j k).1 h')

/-! ### The push -/

/-- The push commutes with whole turns. -/
theorem pushMove_add_int (x : ℂ × ℝ) (j : ℤ) :
    L.pushMove (x.1, x.2 + j) = L.pushMove x + (0, (j : ℝ)) := by
  induction j using Int.induction_on with
  | zero => simp [Prod.ext_iff]
  | succ i ih =>
    push_cast at ih ⊢
    rw [← add_assoc, L.pushMove_add_one, ih]
    simp [add_assoc]
  | pred i ih =>
    push_cast at ih ⊢
    have e := L.pushMove_add_one x.1 (x.2 + (-(i : ℝ) - 1))
    rw [show x.2 + (-(i : ℝ) - 1) + 1 = x.2 + -(i : ℝ) by ring, ih] at e
    rw [eq_sub_iff_add_eq.2 e.symm]
    simp [Prod.ext_iff]
    ring

/-- The push fixes what is outside the inside of the disc or next to the link. -/
theorem pushMove_eq_self {x : ℂ × ℝ}
    (h : (n : ℝ) + 9 ≤ ‖x.1 + 9‖ ∨
      ∃ k ∉ L.arcSlots, ‖x.1 - strandAt w k x.2‖ ≤ 1 / 20) : L.pushMove x = x := by
  rcases h with h | ⟨k, hk, h⟩
  · exact L.pushMove_outside
      (fun hb => (norm_add_nine_lt_of_safe hb.2.1.le hb.1.le hb.2.2.le).not_ge h) x.2
  · exact L.pushMove_link hk h

/-- **The push keeps the drawn book off the link.** -/
theorem pushMove_mem_linkPage_iff {x : ℂ × ℝ} : L.pushMove x ∈ L.linkPage ↔ x ∈ L.linkPage := by
  have key : ∀ y : ℂ × ℝ, y ∉ L.linkPage → L.pushMove y = y := fun y hy => by
    refine L.pushMove_eq_self ?_
    simp only [linkPage, mem_ofPred_eq, not_and_or, not_le, not_forall, exists_prop] at hy
    exact hy.imp le_of_lt fun ⟨k, hk, h⟩ => ⟨k, hk, h.le⟩
  constructor
  · intro h
    by_contra hx
    exact hx (key x hx ▸ h)
  · intro h
    by_contra hx
    exact hx (by rw [L.pushMove.injective (key _ hx)]; exact h)

/-- **The push keeps the points of the straightened book.** -/
theorem linkRel_pushMove_iff {a b : ℂ × ℝ} :
    L.LinkRel (L.pushMove a) (L.pushMove b) ↔ L.LinkRel a b := by
  have hfix : ∀ {y : ℂ × ℝ}, ((n : ℝ) + 9 ≤ ‖(L.pushMove y).1 + 9‖ ∨ ∃ k ∉ L.arcSlots,
      ‖(L.pushMove y).1 - strandAt w k (L.pushMove y).2‖ ≤ 1 / 20) → L.pushMove y = y :=
    fun h => L.pushMove.injective (L.pushMove_eq_self h)
  constructor
  · rintro (⟨e, ⟨j, hj⟩ | h⟩ | ⟨k, k', hk, hc, hn, e⟩)
    · have : L.pushMove b = L.pushMove (a.1, a.2 + j) := by
        rw [L.pushMove_add_int a j]
        exact Prod.ext (by simp [e]) (by simp [hj])
      rw [L.pushMove.injective this]
      exact Or.inl ⟨rfl, Or.inl ⟨j, rfl⟩⟩
    · have ea := hfix (y := a) (Or.inl h.ge)
      have eb := hfix (y := b) (Or.inl (by rw [← e]; exact h.ge))
      rw [ea, eb] at e
      rw [ea] at h
      exact Or.inl ⟨e, Or.inr h⟩
    · have ea := hfix (y := a) (Or.inr ⟨k, hk, hn.le⟩)
      have eb := hfix (y := b) (Or.inr ⟨k', L.notMem_arcSlots_of_sameCycle hk hc,
        ((congrArg norm e).symm.trans hn).le⟩)
      rw [ea, eb] at e
      rw [ea] at hn
      exact Or.inr ⟨k, k', hk, hc, hn, e⟩
  · rintro (⟨e, ⟨j, hj⟩ | h⟩ | ⟨k, k', hk, hc, hn, e⟩)
    · rw [show b = (a.1, a.2 + j) from Prod.ext e.symm hj, L.pushMove_add_int]
      exact Or.inl ⟨by simp, Or.inl ⟨j, by simp⟩⟩
    · rw [L.pushMove_eq_self (x := a) (Or.inl h.ge),
        L.pushMove_eq_self (x := b) (Or.inl (by rw [← e]; exact h.ge))]
      exact Or.inl ⟨e, Or.inr h⟩
    · rw [L.pushMove_eq_self (x := a) (Or.inr ⟨k, hk, hn.le⟩),
        L.pushMove_eq_self (x := b) (Or.inr ⟨k', L.notMem_arcSlots_of_sameCycle hk hc,
          ((congrArg norm e).symm.trans hn).le⟩)]
      exact Or.inr ⟨k, k', hk, hc, hn, e⟩

/-! ### The classes -/

/-- A point of the page about a slot through which no arc starts lies in no rectangle. -/
theorem notMem_rects {p : page n} {k : Fin n} {o : ℂ} (e : (p : ℂ) = k.val + o)
    (ho : ‖o‖ ≤ 1 / 16) (hk : ∀ a, L.slot a ≠ k) : p ∉ L.rects := fun ⟨c, hc⟩ =>
  L.notMem_rect_of_near (q := (p : ℂ)) (by rw [e, add_sub_cancel_left]; exact ho) hk c
    (L.openRect_subset_rect c hc)

/-- **Glued points of the cut book open to one point of the straightened book.** -/
theorem linkRel_opened_of_glueOff {x y : page n × Icc (0 : ℝ) 1}
    (h : GlueOff w L.rects x y) :
    L.LinkRel (L.opened (turnedPoint w x)) (L.opened (turnedPoint w y)) := by
  rcases h with ⟨h₁, h₀, e, hR⟩ | ⟨e, hp⟩
  · rw [turnedPoint_zero h₀, turnedPoint_one h₁, e]
    obtain ⟨e₁, j, hj⟩ := L.samePoint_opened_seam (q := (y.1 : ℂ)) fun c hc => hR ⟨c, hc⟩
    exact Or.inl ⟨e₁.symm, Or.inl ⟨-j, by push_cast; linarith⟩⟩
  obtain ⟨p, t⟩ := x
  obtain ⟨p', t'⟩ := y
  dsimp only at e hp
  subst e
  rcases (p.2.1 : ‖(p : ℂ) + 9‖ ≤ n + 9).lt_or_eq with hlt | hout
  · obtain ⟨k, hk⟩ : ∃ k : Fin n, ‖(p : ℂ) - k.val‖ = 1 / 20 := by
      by_contra hne
      push Not at hne
      exact hp ⟨hlt, fun k => (p.2.2 k).lt_of_ne' (hne k)⟩
    have hko : (p : ℂ) = k.val + ((p : ℂ) - k.val) := (add_sub_cancel _ _).symm
    have e := turnedPoint_of_near (w := w) (x := (p, t)) hko (by rw [hk]; norm_num)
    have e' := turnedPoint_of_near (w := w) (x := (p, t')) hko (by rw [hk]; norm_num)
    by_cases hka : k ∈ L.arcSlots
    · obtain ⟨a, i, hi, rfl⟩ := hka
      obtain ⟨e₁, hj⟩ := L.samePoint_opened_hole (a := a) (i := ⟨i, hi⟩) (i' := ⟨i, hi⟩)
        (x := turnedPoint w (p, t)) (y := turnedPoint w (p, t'))
        (by rw [L.holeAt_eq, e, add_sub_cancel_left]; exact hk)
        (by rw [L.holeAt_eq, L.holeAt_eq, e, e', add_sub_cancel_left, add_sub_cancel_left])
      exact Or.inl ⟨e₁, Or.inl hj⟩
    · have hn : ‖(turnedPoint w (p, t)).1 - strandAt w k t‖ = 1 / 20 := by
        rw [e, add_sub_cancel_left, hk]
      have hfar : ∀ s : Icc (0 : ℝ) 1, (L.opened (turnedPoint w (p, s))).1 =
          (turnedPoint w (p, s)).1 ∧ strandAt w k (L.opened (turnedPoint w (p, s))).2 =
            strandAt w k s := fun s => by
        rw [L.opened_of_far fun l => ?_]
        · have h2 := strandAt_shiftTime w k (L.totalRamp_mem (turnedPoint w (p, s)).1) (r := 1)
            Nat.one_pos (T := (s : ℝ)) (by simp)
          rw [Nat.cast_one] at h2
          exact ⟨rfl, h2⟩
        by_contra hl
        rw [L.holeAt_eq, turnedPoint_of_near (x := (p, s)) hko (by rw [hk]; norm_num)] at hl
        exact hka (eq_of_near_strandAt w
          (show ‖strandAt w k s + ((p : ℂ) - k.val) - strandAt w k (s : ℝ)‖ < 1 / 2 by
            rw [add_sub_cancel_left, hk]; norm_num)
          ((not_lt.1 hl).trans (by norm_num)) ▸ L.leg_mem_arcSlots l)
      refine Or.inr ⟨k, k, hka, .refl _ _, ?_, ?_⟩
      · rw [(hfar t).1, (hfar t).2, hn]
      · rw [(hfar t).1, (hfar t).2, (hfar t').1, (hfar t').2, e, e', add_sub_cancel_left,
          add_sub_cancel_left]
  · have hb : (p : ℂ) ∉ box n := fun hb =>
      (norm_add_nine_lt_of_safe hb.2.1.le hb.1.le hb.2.2.le).ne hout
    have hq : ∀ s, (L.opened (turnedPoint w (p, s))).1 = (p : ℂ) := fun s => by
      have e : (turnedPoint w (p, s)).1 = (p : ℂ) := turn_of_notMem_box w _ hb
      rw [L.opened_of_far fun l => ?_]
      · exact e
      by_contra hl
      rw [L.holeAt_eq, e] at hl
      exact (norm_add_nine_lt_of_near_strandAt w ((not_lt.1 hl).trans (by norm_num))).ne hout
    exact Or.inl ⟨(hq t).trans (hq t').symm, Or.inr (by rw [hq t]; exact hout)⟩

/-- **Points of the cut book that open to one point of the straightened book are one point.** -/
theorem eqvGen_of_linkRel_opened {x y : page n × Icc (0 : ℝ) 1}
    (h : L.LinkRel (L.opened (turnedPoint w x)) (L.opened (turnedPoint w y))) :
    Relation.EqvGen (GlueOff w L.rects) x y := by
  rw [eqvGen_glueOff_iff]
  have hx := turnedPoint_mem (w := w) x
  have hy := turnedPoint_mem (w := w) y
  rcases h with ⟨e, hj | hout⟩ | ⟨k, k', hk, hc, hn, e⟩
  · rcases (L.samePoint_opened_iff hx hy).1 ⟨e, hj⟩ with h | ⟨e₁, hR, ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩⟩ |
      ⟨a, i, i', hi, ei⟩
    · exact Or.inl (turnedPoint_injective h)
    · rw [turnedPoint_zero h₀, turnedPoint_one h₁] at e₁
      rw [turnedPoint_zero h₀] at hR
      exact Or.inr (Or.inr (Or.inl ⟨h₁, h₀, Subtype.ext e₁.symm, fun ⟨c, hc⟩ => hR c hc⟩))
    · rw [turnedPoint_one h₁, turnedPoint_zero h₀] at e₁
      rw [turnedPoint_one h₁] at hR
      exact Or.inr (Or.inl ⟨h₁, h₀, Subtype.ext e₁,
        fun ⟨c, hc⟩ => hR c (by rw [e₁]; exact hc)⟩)
    set o := L.holeAt ⟨a, i⟩ (turnedPoint w x) with ho
    have hho : ‖o‖ ≤ 1 / 10 := by rw [hi]; norm_num
    have hxe : (x.1 : ℂ) = ((Braid.strandPerm w ^ (i : ℕ)) (L.slot a)).val + o := by
      rw [ho, L.holeAt_eq] at hho ⊢
      exact eq_slot_add_of_near hho
    have hye : (y.1 : ℂ) = ((Braid.strandPerm w ^ (i' : ℕ)) (L.slot a)).val + o := by
      rw [ei, L.holeAt_eq] at hho ⊢
      exact eq_slot_add_of_near hho
    have key : ∀ {p q : page n} {j j' : Fin (L.turns a)}, (j : ℕ) ≤ j' →
        (p : ℂ) = ((Braid.strandPerm w ^ (j : ℕ)) (L.slot a)).val + o →
        (q : ℂ) = ((Braid.strandPerm w ^ (j' : ℕ)) (L.slot a)).val + o →
        Reach w L.rects p q := fun {p q j j'} hle hp hq => by
      refine ⟨(j' : ℕ) - (j : ℕ), Subtype.ext ?_, fun l hl => ?_⟩
      · rw [coe_iterate_pageMonodromy hp hho, ← Equiv.Perm.mul_apply, ← pow_add,
          Nat.sub_add_cancel hle, hq]
      · have := j'.isLt
        refine L.notMem_rects (coe_iterate_pageMonodromy hp hho (l + 1)) (by rw [hi]; norm_num)
          fun b => ?_
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        exact (L.slot_between a (by omega) (by omega) b).symm
    refine Or.inr
        (Or.inr (Or.inr ⟨notMem_innerPage_of_circle (by rw [hxe, add_sub_cancel_left, hi]),
      notMem_innerPage_of_circle (by rw [hye, add_sub_cancel_left, hi]), ?_⟩))
    rcases le_total (i : ℕ) (i' : ℕ) with h | h
    · exact Or.inl (key h hxe hye)
    · exact Or.inr (key h hye hxe)
  · have h₁ := L.opened_of_outer hx hout
    have h₂ := L.opened_of_outer hy (by rw [← e]; exact hout)
    have hb : ∀ {q : ℂ}, ‖q + 9‖ = n + 9 → q ∉ box n := fun h hb =>
      (norm_add_nine_lt_of_safe hb.2.1.le hb.1.le hb.2.2.le).ne h
    rw [h₁] at hout e
    rw [h₂] at e
    have hxb := hb hout
    rw [turnedPoint_fst_of_notMem_box hxb] at hout e
    rw [turnedPoint_fst_of_notMem_box (x := y) fun hy' => ?_] at e
    · have hin : x.1 ∉ innerPage n := fun hi => hi.1.ne hout
      exact Or.inr (Or.inr (Or.inr ⟨hin, fun hi => hin (Subtype.ext e ▸ hi),
        Or.inl ⟨0, Subtype.ext e, fun i hi => absurd hi (Nat.not_lt_zero i)⟩⟩))
    rw [← e] at hy'
    exact hb hout hy'
  · have hk' := L.notMem_arcSlots_of_sameCycle hk hc
    have hn' := (congrArg norm e).symm.trans hn
    set o := (L.opened (turnedPoint w x)).1 - strandAt w k (L.opened (turnedPoint w x)).2 with ho
    have e₁ := L.opened_of_link hx hk hn
    have e₂ := L.opened_of_link hy hk' hn'
    rw [← e] at e₂
    rw [turnedPoint_snd] at e₁ e₂
    have hho : ‖o‖ ≤ 1 / 10 := by rw [hn]; norm_num
    have hxe : (x.1 : ℂ) = k.val + o := by
      have := eq_slot_add_of_near (x := x) (k := k) (by rw [e₁]; exact hho)
      rwa [e₁] at this
    have hye : (y.1 : ℂ) = k'.val + o := by
      have := eq_slot_add_of_near (x := y) (k := k') (by rw [e₂]; exact hho)
      rwa [e₂] at this
    refine Or.inr
        (Or.inr (Or.inr ⟨notMem_innerPage_of_circle (by rw [hxe, add_sub_cancel_left, hn]),
      notMem_innerPage_of_circle (by rw [hye, add_sub_cancel_left, hn]), Or.inl ?_⟩))
    obtain ⟨m, rfl⟩ := hc.exists_nat_pow_eq
    refine ⟨m, Subtype.ext (by rw [coe_iterate_pageMonodromy hxe hho, hye]), fun l _ => ?_⟩
    refine L.notMem_rects (coe_iterate_pageMonodromy hxe hho (l + 1)) (by rw [hn]; norm_num)
      fun b hb => L.notMem_arcSlots_of_sameCycle hk
        ((Equiv.Perm.sameCycle_pow_right (n := l + 1)).2 (Equiv.Perm.SameCycle.refl _ k)) ?_
    rw [← hb]
    exact L.slot_mem_arcSlots b

end Layout

end FieldTheoryResults.CutExterior

end
