import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Crossingless pairings of four groups of points

`4 N` points on a circle form four groups of `N` consecutive points, numbered by `ZMod 4` and
`Fin N` counterclockwise.  If a crossingless pairing of the points joins two points of one group,
it joins two neighbours of that group.  If it joins no two points of one group, it joins every
point to the mirror place in a neighbouring group, and it is fixed by the half turns of the
circle: `(g, p) ↦ (g + 2, p)` and `(g, p) ↦ (c - g, rev p)` for odd `c`.

* `FourGroups.exists_neighbours`: a pairing with an arc inside a group joins two neighbours.
* `FourGroups.apply_halfTurn`, `FourGroups.apply_flipTurn`: a pairing without such arcs is fixed
  by the half turns.
-/

namespace FourGroups

variable {N : ℕ} {π : ZMod 4 × Fin N → ZMod 4 × Fin N}

/-- The place of a point on the circle. -/
def pos (x : ZMod 4 × Fin N) : ℕ := x.1.val * N + x.2

/-- The places of the points are below `4 N`. -/
theorem pos_lt (x : ZMod 4 × Fin N) : pos x < 4 * N := by
  obtain ⟨g, p⟩ := x
  have h := g.val_lt
  have h' : g.val * N + N ≤ 4 * N := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right N h
  have := p.isLt
  unfold pos
  dsimp only
  omega

/-- Different points have different places. -/
theorem pos_injective : Function.Injective (pos : ZMod 4 × Fin N → ℕ) := by
  rintro ⟨g, p⟩ ⟨g', p'⟩ h
  unfold pos at h
  dsimp only at h
  have hN : 0 < N := p.pos
  have e : g.val = g'.val := by
    have h₁ := congrArg (· / N) h
    simp only [Nat.mul_comm _ N, Nat.mul_add_div hN, Nat.div_eq_of_lt p.isLt,
      Nat.div_eq_of_lt p'.isLt, Nat.add_zero] at h₁
    exact h₁
  obtain rfl := ZMod.val_injective 4 e
  exact congrArg (Prod.mk g) (Fin.ext (Nat.add_left_cancel h))

/-- No two pairs of `π` interlace on the circle. -/
def Crossingless (π : ZMod 4 × Fin N → ZMod 4 × Fin N) : Prop :=
  ∀ x y, pos x < pos y → pos y < pos (π x) → ¬ pos (π x) < pos (π y)

variable (hπ : ∀ x, π (π x) = x) (hπ' : ∀ x, π x ≠ x) (hcl : Crossingless π)

include hπ hcl in
/-- The points between the two ends of a pair are paired among themselves. -/
theorem pos_between {x y : ZMod 4 × Fin N} (h₁ : pos x < pos y) (h₂ : pos y < pos (π x)) :
    pos x < pos (π y) ∧ pos (π y) < pos (π x) := by
  have hne : ∀ z, y ≠ π z → π y ≠ z := fun z h e => h (by rw [← e, hπ])
  have hy₁ : pos (π y) ≠ pos x := fun e => hne x (fun h => by rw [h] at h₂; omega) (pos_injective e)
  have hy₂ : pos (π y) ≠ pos (π x) := fun e =>
    hne (π x) (fun h => by rw [hπ] at h; rw [h] at h₁; omega) (pos_injective e)
  refine ⟨?_, ?_⟩
  · by_contra h
    exact hcl (π y) x (by omega) (by rw [hπ]; exact h₁) (by rw [hπ]; exact h₂)
  · have := hcl x y h₁ h₂
    omega

include hπ hπ' hcl in
/-- **An arc inside a group covers an arc between neighbours.** -/
theorem exists_neighbours {x : ZMod 4 × Fin N} (hx : (π x).1 = x.1) :
    ∃ (g : ZMod 4) (p q : Fin N), (q : ℕ) = p + 1 ∧ π (g, p) = (g, q) := by
  suffices key : ∀ (d : ℕ) (g : ZMod 4) (p q : Fin N), (q : ℕ) = p + d → π (g, p) = (g, q) →
      ∃ p' q' : Fin N, (q' : ℕ) = p' + 1 ∧ π (g, p') = (g, q') by
    obtain ⟨g, p⟩ := x
    obtain ⟨q, hq⟩ : ∃ q, π (g, p) = (g, q) := ⟨(π (g, p)).2, Prod.ext hx rfl⟩
    rcases le_total (p : ℕ) q with h | h
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      exact ⟨g, key d g p q hd hq⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h
      exact ⟨g, key d g q p hd (by rw [← hq, hπ])⟩
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro g p q hd hq
    rcases Nat.lt_trichotomy d 1 with h | h | h
    · obtain rfl : p = q := Fin.ext (by omega)
      exact absurd hq (hπ' (g, p))
    · exact ⟨p, q, by omega, hq⟩
    · have hr : (p : ℕ) + 1 < N := by have := q.isLt; omega
      have h₁ : pos (g, p) < pos (g, (⟨p + 1, hr⟩ : Fin N)) := by
        unfold pos; dsimp only; omega
      have h₂ : pos (g, (⟨p + 1, hr⟩ : Fin N)) < pos (π (g, p)) := by
        rw [hq]; unfold pos; dsimp only; omega
      obtain ⟨h₃, h₄⟩ := pos_between hπ hcl h₁ h₂
      rw [hq] at h₄
      generalize hz : π (g, (⟨p + 1, hr⟩ : Fin N)) = z at h₃ h₄
      obtain ⟨g', r⟩ := z
      unfold pos at h₃ h₄
      dsimp only at h₃ h₄
      obtain rfl : g' = g := by
        refine ZMod.val_injective 4 ?_
        have := r.isLt; have := q.isLt
        rcases Nat.lt_trichotomy g'.val g.val with e | e | e
        · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt e)
          rw [Nat.succ_mul] at this
          omega
        · exact e
        · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt e)
          rw [Nat.succ_mul] at this
          omega
      have hne : (r : ℕ) ≠ p + 1 := fun e => hπ' _ (hz.trans (congrArg _ (Fin.ext e)))
      have hr' : (p : ℕ) + 1 < r := by omega
      exact ih ((r : ℕ) - (p + 1)) (by omega) g' _ r (by simp only; omega) hz

section NoArcInGroup

variable (hgrp : ∀ x, (π x).1 ≠ x.1)

include hπ hgrp in
/-- A group is paired with other groups, so a set closed under `π` that contains a group has at
least `2 N` points. -/
theorem two_mul_le_card {c : ZMod 4} (S : Finset (ZMod 4 × Fin N)) (hS : ∀ x ∈ S, π x ∈ S)
    (hc : ∀ p, (c, p) ∈ S) : 2 * N ≤ S.card := by
  let C : Finset (ZMod 4 × Fin N) := Finset.univ.image (Prod.mk c)
  have hπi : Function.Injective π := fun a b e => by rw [← hπ a, e, hπ]
  have hC : C.card = N := by
    rw [Finset.card_image_of_injective _ (Prod.mk_right_injective c), Finset.card_univ,
      Fintype.card_fin]
  have hdisj : Disjoint C (C.image π) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hx
    exact hgrp (c, p) (by rw [← hq])
  have hsub : C ∪ C.image π ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
      exact hc p
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hy
      exact hS _ (hc p)
  have h := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hπi, hC] at h
  omega

include hπ hcl hgrp in
/-- Two opposite groups are not joined. -/
theorem fst_ne_add_two (x : ZMod 4 × Fin N) : (π x).1 ≠ x.1 + 2 := by
  intro hx
  wlog hlt : x.1.val < (π x).1.val generalizing x
  · refine this (π x) ?_ ?_
    · rw [hπ, hx, add_assoc]
      exact (add_zero x.1).symm.trans (congrArg _ (by decide))
    · rw [hπ]
      refine lt_of_le_of_ne (not_lt.1 hlt) fun e => hgrp x (ZMod.val_injective 4 e)
  have hv : (x.1.val = 0 ∧ (π x).1.val = 2) ∨ (x.1.val = 1 ∧ (π x).1.val = 3) := by
    have : ∀ a : ZMod 4, a.val < (a + 2).val →
        (a.val = 0 ∧ (a + 2).val = 2) ∨ (a.val = 1 ∧ (a + 2).val = 3) := by decide
    rw [hx] at hlt ⊢
    exact this x.1 hlt
  set a := pos x with ha
  set b := pos (π x) with hb
  have hax : x.1.val * N ≤ a ∧ a < x.1.val * N + N := ⟨by simp [ha, pos], by simp [ha, pos]⟩
  have hbx : (π x).1.val * N ≤ b ∧ b < (π x).1.val * N + N :=
    ⟨by simp [hb, pos], by simp [hb, pos]⟩
  have hab : a < b := by
    rcases hv with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at hax <;> rw [e₂] at hbx <;> omega
  let I : Finset (ZMod 4 × Fin N) := Finset.univ.filter fun y => a < pos y ∧ pos y < b
  let O : Finset (ZMod 4 × Fin N) := Finset.univ.filter fun y => pos y < a ∨ b < pos y
  have hI : ∀ y ∈ I, π y ∈ I := fun y hy => by
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact pos_between hπ hcl hy.1 hy.2
  have hO : ∀ y ∈ O, π y ∈ O := fun y hy => by
    simp only [O, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    by_contra hcon
    have h₁ : a ≠ pos (π y) := fun e => by
      have := congrArg π (pos_injective e)
      rw [hπ] at this
      rw [← this] at hy
      omega
    have h₂ : b ≠ pos (π y) := fun e => by
      have := congrArg π (pos_injective e)
      rw [hπ, hπ] at this
      rw [← this] at hy
      omega
    obtain ⟨h₃, h₄⟩ := pos_between hπ hcl (x := x) (y := π y) (by omega) (by omega)
    rw [hπ] at h₃ h₄
    omega
  have hcards : I.card + O.card + 2 ≤ 4 * N := by
    have hII : I.card ≤ (Finset.Ioo a b).card :=
      Finset.card_le_card_of_injOn pos (fun y hy => by
        simp only [I, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
        exact Finset.mem_coe.2 (Finset.mem_Ioo.2 hy)) pos_injective.injOn
    have hOO : O.card ≤ (Finset.range a ∪ Finset.Ioo b (4 * N)).card :=
      Finset.card_le_card_of_injOn pos (fun y hy => by
        simp only [O, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hy
        exact Finset.mem_coe.2 (Finset.mem_union.2
          (hy.imp Finset.mem_range.2 fun h => Finset.mem_Ioo.2 ⟨h, pos_lt y⟩))) pos_injective.injOn
    have := Finset.card_union_le (Finset.range a) (Finset.Ioo b (4 * N))
    have := pos_lt (π x)
    simp only [Nat.card_Ioo, Finset.card_range] at *
    omega
  obtain ⟨cI, cO, hcI, hcO⟩ : ∃ cI cO : ZMod 4,
      (∀ p : Fin N, (cI, p) ∈ I) ∧ ∀ p : Fin N, (cO, p) ∈ O := by
    have v0 : (0 : ZMod 4).val = 0 := rfl
    have v1 : (1 : ZMod 4).val = 1 := rfl
    have v2 : (2 : ZMod 4).val = 2 := rfl
    have v3 : (3 : ZMod 4).val = 3 := rfl
    rcases hv with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> rw [e₁] at hax <;> rw [e₂] at hbx
    · refine ⟨1, 3, fun p => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        fun p => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      · show a < (1 : ZMod 4).val * N + p ∧ (1 : ZMod 4).val * N + p < b
        rw [v1]; have := p.isLt; omega
      · show (3 : ZMod 4).val * N + p < a ∨ b < (3 : ZMod 4).val * N + p
        rw [v3]; have := p.isLt; omega
    · refine ⟨2, 0, fun p => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
        fun p => Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩⟩
      · show a < (2 : ZMod 4).val * N + p ∧ (2 : ZMod 4).val * N + p < b
        rw [v2]; have := p.isLt; omega
      · show (0 : ZMod 4).val * N + p < a ∨ b < (0 : ZMod 4).val * N + p
        rw [v0]; have := p.isLt; omega
  have := two_mul_le_card hπ hgrp I hI hcI
  have := two_mul_le_card hπ hgrp O hO hcO
  omega

include hπ hcl hgrp in
/-- A point is joined to the mirror place of a neighbouring group. -/
theorem snd_eq_rev (x : ZMod 4 × Fin N) : (π x).2 = x.2.rev := by
  wlog hlt : x.1.val < (π x).1.val generalizing x
  · have h := this (π x) (by
      rw [hπ]
      exact lt_of_le_of_ne (not_lt.1 hlt) fun e => hgrp x (ZMod.val_injective 4 e))
    rw [hπ] at h
    rw [h, Fin.rev_rev]
  obtain ⟨g, p⟩ := x
  obtain ⟨g', q, hq⟩ : ∃ g' q, π (g, p) = (g', q) := ⟨_, _, rfl⟩
  have hne : g' ≠ g + 2 := fun e => fst_ne_add_two hπ hcl hgrp (g, p) (by rw [hq]; exact e)
  rw [hq] at hlt ⊢
  have hv : g'.val = g.val + 1 ∨ (g.val = 0 ∧ g'.val = 3) := by
    have : ∀ a b : ZMod 4, b ≠ a + 2 → a.val < b.val →
        b.val = a.val + 1 ∨ (a.val = 0 ∧ b.val = 3) := by decide
    exact this g g' hne hlt
  let A : Finset (Fin N) := Finset.univ.filter fun r =>
    if g'.val = g.val + 1 then p < r else r < p
  let B : Finset (Fin N) := Finset.univ.filter fun r =>
    if g'.val = g.val + 1 then r < q else q < r
  have hA : ∀ r ∈ A, (π (g, r)).1 = g' ∧ (π (g, r)).2 ∈ B := by
    intro r hr
    obtain ⟨h, s, hs⟩ : ∃ h s, π (g, r) = (h, s) := ⟨_, _, rfl⟩
    have hgr : h ≠ g := fun e => hgrp (g, r) (by rw [hs]; exact e)
    rw [hs]
    have := s.isLt; have := r.isLt; have := q.isLt; have := p.isLt
    by_cases hv' : g'.val = g.val + 1
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hv', if_true,
        Fin.lt_def] at hr ⊢
      obtain ⟨h₁, h₂⟩ := pos_between hπ hcl (x := (g, p)) (y := (g, r))
        (by simp only [pos]; omega) (by rw [hq]; simp only [pos, hv', Nat.succ_mul]; omega)
      rw [hs, hq] at h₂
      rw [hs] at h₁
      simp only [pos, hv', Nat.succ_mul] at h₁ h₂
      have e : h.val = g.val + 1 := by
        rcases Nat.lt_trichotomy h.val (g.val + 1) with e | e | e
        · rcases Nat.lt_or_ge h.val g.val with e' | e'
          · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt e')
            rw [Nat.succ_mul] at this
            omega
          · exact absurd (ZMod.val_injective 4 (Nat.le_antisymm (Nat.le_of_lt_succ e) e')) hgr
        · exact e
        · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt e)
          rw [Nat.succ_mul, Nat.succ_mul] at this
          omega
      refine ⟨ZMod.val_injective 4 (e.trans hv'.symm), ?_⟩
      rw [e, Nat.succ_mul] at h₂
      omega
    · obtain ⟨e₁, e₂⟩ := hv.resolve_left hv'
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hv', if_false,
        Fin.lt_def] at hr ⊢
      have hy : ¬ (pos (g, p) < pos (π (g, r)) ∧ pos (π (g, r)) < pos (π (g, p))) := by
        rintro ⟨h₁, h₂⟩
        have h₃ := (pos_between hπ hcl h₁ h₂).1
        rw [hπ] at h₃
        simp only [pos] at h₃
        omega
      have hs' : (h, s) ≠ ((g', q) : ZMod 4 × Fin N) := fun e => by
        have := congrArg π (hs.trans (e.trans hq.symm))
        rw [hπ, hπ] at this
        have := congrArg (fun x : ZMod 4 × Fin N => (x.2 : ℕ)) this
        simp at this
        omega
      rw [hs, hq] at hy
      simp only [pos, e₁, e₂] at hy
      have hh : h.val ≠ 0 := fun e => hgr (ZMod.val_injective 4 (e.trans e₁.symm))
      have hh' : h.val = 3 := by
        by_contra e
        have h4 := h.val_lt
        have : 1 * N ≤ h.val * N := Nat.mul_le_mul_right N (by omega)
        have : h.val * N ≤ 2 * N := Nat.mul_le_mul_right N (by omega)
        omega
      obtain rfl : h = g' := ZMod.val_injective 4 (hh'.trans e₂.symm)
      refine ⟨rfl, ?_⟩
      rw [hh'] at hy
      have : (s : ℕ) ≠ q := fun e => hs' (by rw [Fin.ext e])
      omega
  have hB : ∀ r ∈ B, (π (g', r)).1 = g ∧ (π (g', r)).2 ∈ A := by
    intro r hr
    obtain ⟨h, s, hs⟩ : ∃ h s, π (g', r) = (h, s) := ⟨_, _, rfl⟩
    have hgr : h ≠ g' := fun e => hgrp (g', r) (by rw [hs]; exact e)
    rw [hs]
    have := s.isLt; have := r.isLt; have := q.isLt; have := p.isLt
    by_cases hv' : g'.val = g.val + 1
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hv', if_true,
        Fin.lt_def] at hr ⊢
      obtain ⟨h₁, h₂⟩ := pos_between hπ hcl (x := (g, p)) (y := (g', r))
        (by simp only [pos, hv', Nat.succ_mul]; omega) (by rw [hq]; simp only [pos]; omega)
      rw [hs, hq] at h₂
      rw [hs] at h₁
      simp only [pos, hv', Nat.succ_mul] at h₁ h₂
      have e : h.val = g.val := by
        rcases Nat.lt_trichotomy h.val g.val with e | e | e
        · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt e)
          rw [Nat.succ_mul] at this
          omega
        · exact e
        · rcases Nat.lt_or_ge (g.val + 1) h.val with e' | e'
          · have := Nat.mul_le_mul_right N (Nat.succ_le_of_lt e')
            rw [Nat.succ_mul, Nat.succ_mul] at this
            omega
          · exact absurd (ZMod.val_injective 4 ((Nat.le_antisymm e' e).trans hv'.symm)) hgr
      refine ⟨ZMod.val_injective 4 e, ?_⟩
      rw [e] at h₁
      omega
    · obtain ⟨e₁, e₂⟩ := hv.resolve_left hv'
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and, hv', if_false,
        Fin.lt_def] at hr ⊢
      have hy : ¬ (pos (g, p) < pos (π (g', r)) ∧ pos (π (g', r)) < pos (π (g, p))) := by
        rintro ⟨h₁, h₂⟩
        have h₃ := (pos_between hπ hcl h₁ h₂).2
        rw [hπ, hq] at h₃
        simp only [pos] at h₃
        omega
      have hs' : (h, s) ≠ ((g, p) : ZMod 4 × Fin N) := fun e => by
        have := congrArg π (hs.trans e)
        rw [hπ, hq] at this
        have := congrArg (fun x : ZMod 4 × Fin N => (x.2 : ℕ)) this
        simp at this
        omega
      rw [hs, hq] at hy
      simp only [pos, e₁, e₂] at hy
      have hh : h.val ≠ 3 := fun e => hgr (ZMod.val_injective 4 (e.trans e₂.symm))
      have hh' : h.val = 0 := by
        by_contra e
        have h4 := h.val_lt
        have : 1 * N ≤ h.val * N := Nat.mul_le_mul_right N (by omega)
        have : h.val * N ≤ 2 * N := Nat.mul_le_mul_right N (by omega)
        omega
      obtain rfl : h = g := ZMod.val_injective 4 (hh'.trans e₁.symm)
      refine ⟨rfl, ?_⟩
      rw [hh'] at hy
      have : (s : ℕ) ≠ p := fun e => hs' (by rw [Fin.ext e])
      omega
  have hinj : ∀ c, Function.Injective fun r => π (c, r) := fun c a b e => by
    have := congrArg π e
    simp only [hπ] at this
    exact congrArg Prod.snd this
  have h₁ : A.card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun r => (π (g, r)).2)
      (fun r hr => Finset.mem_coe.2 (hA r (Finset.mem_coe.1 hr)).2) fun a ha b hb e => ?_
    exact hinj g (Prod.ext ((hA a ha).1.trans (hA b hb).1.symm) e)
  have h₂ : B.card ≤ A.card := by
    refine Finset.card_le_card_of_injOn (fun r => (π (g', r)).2)
      (fun r hr => Finset.mem_coe.2 (hB r (Finset.mem_coe.1 hr)).2) fun a ha b hb e => ?_
    exact hinj g' (Prod.ext ((hB a ha).1.trans (hB b hb).1.symm) e)
  refine Fin.ext ?_
  rw [Fin.val_rev]
  have := p.isLt; have := q.isLt
  rcases hv with e | ⟨e₁, e₂⟩
  · rw [show A = Finset.Ioi p by ext r; simp [A, e], show B = Finset.Iio q by ext r; simp [B, e],
      Fin.card_Ioi, Fin.card_Iio] at h₁ h₂
    simp only
    omega
  · have e : ¬ g'.val = g.val + 1 := by omega
    rw [show A = Finset.Iio p by ext r; simp [A, e], show B = Finset.Ioi q by ext r; simp [B, e],
      Fin.card_Ioi, Fin.card_Iio] at h₁ h₂
    simp only
    omega

include hπ hcl hgrp in
/-- The pairing is given by the points paired with the next group. -/
theorem eq_of_up (x : ZMod 4 × Fin N) :
    ((π x).1 = x.1 + 1 → π x = (x.1 + 1, x.2.rev)) ∧
      ((π x).1 ≠ x.1 + 1 → π x = (x.1 - 1, x.2.rev)) := by
  refine ⟨fun h => Prod.ext h (snd_eq_rev hπ hcl hgrp x),
    fun h => Prod.ext ?_ (snd_eq_rev hπ hcl hgrp x)⟩
  have : ∀ a b : ZMod 4, b ≠ a → b ≠ a + 2 → b ≠ a + 1 → b = a - 1 := by decide
  exact this _ _ (hgrp x) (fst_ne_add_two hπ hcl hgrp x) h

include hπ hcl hgrp in
/-- A point is paired with the next group exactly when the mirror place there is not. -/
theorem up_iff_not_up (g : ZMod 4) (p : Fin N) :
    (π (g, p)).1 = g + 1 ↔ (π (g + 1, p.rev)).1 ≠ g + 1 + 1 := by
  constructor
  · intro h h'
    have e := congrArg π ((eq_of_up hπ hcl hgrp (g, p)).1 h)
    rw [hπ] at e
    rw [← e] at h'
    have : ∀ a : ZMod 4, a ≠ a + 1 + 1 := by decide
    exact this g h'
  · intro h
    have e := congrArg π ((eq_of_up hπ hcl hgrp (g + 1, p.rev)).2 h)
    rw [hπ, add_sub_cancel_right, Fin.rev_rev] at e
    rw [← e]

include hπ hcl hgrp in
/-- Opposite groups are paired alike. -/
theorem up_add_two (g : ZMod 4) (p : Fin N) :
    (π (g + 2, p)).1 = g + 2 + 1 ↔ (π (g, p)).1 = g + 1 := by
  rw [up_iff_not_up hπ hcl hgrp g p, ne_eq, up_iff_not_up hπ hcl hgrp (g + 1) p.rev,
    Fin.rev_rev, ne_eq, not_not, show g + 1 + 1 = g + 2 by ring]

include hπ hcl hgrp in
/-- **The pairing is fixed by the half turn about the centre.** -/
theorem apply_halfTurn (x : ZMod 4 × Fin N) : π (x.1 + 2, x.2) = ((π x).1 + 2, (π x).2) := by
  have hiff := up_add_two hπ hcl hgrp x.1 x.2
  by_cases h : (π x).1 = x.1 + 1
  · rw [(eq_of_up hπ hcl hgrp x).1 h, (eq_of_up hπ hcl hgrp (x.1 + 2, x.2)).1 (hiff.2 h)]
    exact Prod.ext (add_right_comm _ _ _) rfl
  · rw [(eq_of_up hπ hcl hgrp x).2 h,
      (eq_of_up hπ hcl hgrp (x.1 + 2, x.2)).2 fun h' => h (hiff.1 h')]
    exact Prod.ext (sub_add_eq_add_sub _ _ _).symm rfl

include hπ hcl hgrp in
/-- **The pairing is fixed by the half turns that turn the circle over.** -/
theorem apply_flipTurn {c : ZMod 4} (hc : c = 1 ∨ c = 3) (x : ZMod 4 × Fin N) :
    π (c - x.1, x.2.rev) = (c - (π x).1, (π x).2.rev) := by
  have hiff : (π (c - x.1, x.2.rev)).1 = c - x.1 + 1 ↔ ¬ (π x).1 = x.1 + 1 := by
    have h₁ : ∀ a b : ZMod 4, (a = 1 ∨ a = 3) → a - b - 1 = b ∨ a - b - 1 = b + 2 := by decide
    have h₂ := up_iff_not_up hπ hcl hgrp (c - x.1 - 1) x.2
    rw [sub_add_cancel, ne_eq] at h₂
    have h₃ : (π (c - x.1 - 1, x.2)).1 = c - x.1 ↔ (π x).1 = x.1 + 1 := by
      rcases h₁ c x.1 hc with h | h
      · rw [sub_eq_iff_eq_add.1 h, add_sub_cancel_right]
      · rw [sub_eq_iff_eq_add.1 h, add_sub_cancel_right,
          up_add_two hπ hcl hgrp]
    rw [← h₃, h₂, not_not]
  by_cases h : (π x).1 = x.1 + 1
  · rw [(eq_of_up hπ hcl hgrp x).1 h,
      (eq_of_up hπ hcl hgrp (c - x.1, x.2.rev)).2 fun h' => hiff.1 h' h]
    exact Prod.ext (sub_sub _ _ _) rfl
  · rw [(eq_of_up hπ hcl hgrp x).2 h,
      (eq_of_up hπ hcl hgrp (c - x.1, x.2.rev)).1 (hiff.2 h)]
    exact Prod.ext (sub_add _ _ _) rfl

end NoArcInGroup

end FourGroups
