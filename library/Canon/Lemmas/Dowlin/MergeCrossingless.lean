/-
Crossingless grids of degrees under the deletion of the point of a turned block.
-/
import Canon.Lemmas.Dowlin.Crossingless

/-!
# Crossingless grids under the deletion of a lattice point

A block of a grid of degrees turns (`Grid.IsTurn`) if each of its two rows and two columns has
total degree one in it and the other marks of its two rows lie on its left.  Deleting the lattice
point in the middle of a turned block, the two rows and the two columns merged and the centre
left without degree, keeps a crossingless grid crossingless, and keeps the other blocks turned.

## Main definitions

* `Grid.mergeDegree`: the degrees after the deletion, on the fibres of `Grid.mergeWeight`.
* `Grid.IsTurn`: a turned block.

## Main results

* `Grid.IsCrossingless.mergeDegree`: the deletion keeps a grid crossingless.
* `Grid.IsTurn.mergeDegree`: the deletion keeps the other blocks turned.
-/

open Finset

namespace Grid

variable {n : ℕ}

/-- The degrees with the four cells at the point `(c.succ, j.succ)` left out and the two lines
through it deleted. -/
def mergeDegree (c j : Fin n) (d : Fin (n + 1) × Fin (n + 1) → ℕ) (q : Fin n × Fin n) : ℕ :=
  ∑ p ∈ univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
      (c.predAbove p.1, j.predAbove p.2) = q),
    if (p.1 = c.castSucc ∨ p.1 = c.succ) ∧ (p.2 = j.castSucc ∨ p.2 = j.succ) then 0 else d p

/-- The block in the columns `W`, `E` and the rows `S`, `N` turns: each of its four lines has
degree one in it, and the other marks of its rows are on its left. -/
structure IsTurn {m : ℕ} (d : Fin m × Fin m → ℕ) (W E S N : Fin m) : Prop where
  /-- The columns are neighbours. -/
  west : W.val + 1 = E.val
  /-- The rows are neighbours. -/
  south : S.val + 1 = N.val
  /-- The lower row. -/
  lower : d (W, S) + d (E, S) = 1
  /-- The upper row. -/
  upper : d (W, N) + d (E, N) = 1
  /-- The left column. -/
  left : d (W, S) + d (W, N) = 1
  /-- The right column. -/
  right : d (E, S) + d (E, N) = 1
  /-- The other marks of the rows are on the left. -/
  stubs : ∀ x y, 0 < d (x, y) → y = S ∨ y = N → x ≠ W → x ≠ E → x < W

/-- A mark after the deletion comes from a mark outside the block. -/
theorem exists_of_mergeDegree_pos {c j : Fin n} {d : Fin (n + 1) × Fin (n + 1) → ℕ}
    {q : Fin n × Fin n} (h : 0 < mergeDegree c j d q) :
    ∃ x y, c.predAbove x = q.1 ∧ j.predAbove y = q.2 ∧ 0 < d (x, y) ∧
      ¬((x = c.castSucc ∨ x = c.succ) ∧ (y = j.castSucc ∨ y = j.succ)) := by
  by_contra hc
  refine h.ne' (sum_eq_zero fun p hp => ?_)
  rw [mem_filter, Prod.ext_iff] at hp
  split_ifs with hb
  · rfl
  · by_contra hd
    exact hc ⟨p.1, p.2, hp.2.1, hp.2.2, Nat.pos_of_ne_zero hd, hb⟩

/-- An order of merged lines comes from an order of lines. -/
theorem lt_of_predAbove_lt {c : Fin n} {x x' : Fin (n + 1)}
    (h : c.predAbove x < c.predAbove x') : x < x' :=
  lt_of_not_ge fun hle => absurd h (not_lt.2 (Fin.predAbove_right_monotone c hle))

/-- Lines away from the two merged ones keep their order. -/
theorem predAbove_lt_predAbove {c : Fin n} {x x' : Fin (n + 1)} (h : x < x')
    (h' : ¬(x = c.castSucc ∧ x' = c.succ)) : c.predAbove x < c.predAbove x' := by
  refine lt_of_le_of_ne (Fin.predAbove_right_monotone c h.le) fun e => ?_
  by_cases hk : c.predAbove x = c
  · rcases (predAbove_eq_self_iff c x).1 hk with rfl | rfl <;>
      rcases (predAbove_eq_self_iff c x').1 (e ▸ hk) with rfl | rfl
    · exact lt_irrefl _ h
    · exact h' ⟨rfl, rfl⟩
    · exact absurd h (not_lt.2 Fin.castSucc_lt_succ.le)
    · exact lt_irrefl _ h
  · exact absurd (eq_of_predAbove_eq_of_ne e hk) h.ne

/-- A line with degree two has degree one outside two of its cells that carry degree one. -/
theorem sum_ite_eq_one {m : ℕ} {f : Fin m → ℕ} {a b : Fin m} (hab : a ≠ b)
    (hf : ∑ x, f x = 2) (h : f a + f b = 1) :
    ∑ x, (if x = a ∨ x = b then 0 else f x) = 1 := by
  have hp : ∀ x, f x = (if x = a ∨ x = b then 0 else f x) + (if x = a then f a else 0) +
      (if x = b then f b else 0) := by
    intro x
    rcases eq_or_ne x a with rfl | ha
    · simp [hab]
    · rcases eq_or_ne x b with rfl | hb
      · simp [ha]
      · simp [ha, hb]
  rw [sum_congr rfl fun x _ => hp x, sum_add_distrib, sum_add_distrib, sum_ite_eq',
    sum_ite_eq'] at hf
  simp only [mem_univ, if_true] at hf
  omega

/-- The total degree of a merged line. -/
theorem sum_merged_line {c j : Fin n} (g : Fin (n + 1) × Fin (n + 1) → ℕ)
    (hline : ∀ y, ∑ x, g (x, y) = 2)
    (hblock : ∀ y, y = j.castSucc ∨ y = j.succ → g (c.castSucc, y) + g (c.succ, y) = 1)
    (b : Fin n) :
    ∑ y ∈ univ.filter (fun y => j.predAbove y = b), ∑ x,
      (if (x = c.castSucc ∨ x = c.succ) ∧ (y = j.castSucc ∨ y = j.succ) then 0 else g (x, y)) =
        2 := by
  by_cases hb : b = j
  · subst hb
    rw [show (univ.filter fun y => b.predAbove y = b) = {b.castSucc, b.succ} by
      ext y; simp [predAbove_eq_self_iff b y], sum_pair (Fin.castSucc_lt_succ (i := b)).ne]
    simp only [true_or, or_true, and_true]
    rw [sum_ite_eq_one (Fin.castSucc_lt_succ (i := c)).ne (hline _) (hblock _ (Or.inl rfl)),
      sum_ite_eq_one (Fin.castSucc_lt_succ (i := c)).ne (hline _) (hblock _ (Or.inr rfl))]
  · obtain ⟨m, rfl⟩ : ∃ m, j.predAbove m = b :=
      ⟨j.castSucc.succAbove b, j.predAbove_succAbove b⟩
    have hm : ¬(m = j.castSucc ∨ m = j.succ) := fun e => hb ((predAbove_eq_self_iff j m).2 e)
    rw [show (univ.filter fun y => j.predAbove y = j.predAbove m) = {m} by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun e => eq_of_predAbove_eq_of_ne e (e ▸ hb), fun e => by rw [e]⟩, sum_singleton]
    simp [hm, hline m]

/-- The deleted point of a turned block leaves a crossingless grid. -/
theorem IsCrossingless.mergeDegree {d : Fin (n + 1) × Fin (n + 1) → ℕ} (h : IsCrossingless d)
    {c j : Fin n} (t : IsTurn d c.castSucc c.succ j.castSucc j.succ) :
    IsCrossingless (Grid.mergeDegree c j d) := by
  have hfib : ∀ a b : Fin n, univ.filter (fun p : Fin (n + 1) × Fin (n + 1) =>
      (c.predAbove p.1, j.predAbove p.2) = (a, b)) =
        univ.filter (fun x => c.predAbove x = a) ×ˢ univ.filter (fun y => j.predAbove y = b) := by
    intro a b
    ext p
    simp [Prod.ext_iff]
  refine ⟨fun b => ?_, fun a => ?_, ?_⟩
  · simp only [Grid.mergeDegree, hfib, sum_product_right]
    rw [sum_comm]
    simp only [sum_fiberwise]
    exact sum_merged_line d h.row_sum
      (fun y hy => by rcases hy with rfl | rfl <;> [exact t.lower; exact t.upper]) b
  · simp only [Grid.mergeDegree, hfib, sum_product]
    rw [sum_comm]
    simp only [sum_fiberwise]
    have := sum_merged_line (c := j) (j := c) (fun p => d (p.2, p.1)) h.col_sum
      (fun y hy => by rcases hy with rfl | rfl <;> [exact t.left; exact t.right]) a
    simpa [and_comm] using this
  intro a b c' s y u ha hb hs hu hac hcb hsy hyu
  obtain ⟨A, yA, eA, eyA, hA, hA'⟩ := exists_of_mergeDegree_pos ha
  obtain ⟨B, yB, eB, eyB, hB, hB'⟩ := exists_of_mergeDegree_pos hb
  obtain ⟨CS, S, eCS, eS, hS, hS'⟩ := exists_of_mergeDegree_pos hs
  obtain ⟨CT, T, eCT, eT, hT, hT'⟩ := exists_of_mergeDegree_pos hu
  simp only at eA eyA eB eyB eCS eS eCT eT
  have lS : ∀ {r}, j.predAbove r = y → S < r := fun hr =>
    lt_of_predAbove_lt (by rw [eS, hr]; exact hsy)
  have lT : ∀ {r}, j.predAbove r = y → r < T := fun hr =>
    lt_of_predAbove_lt (by rw [eT, hr]; exact hyu)
  have lA : ∀ {x}, c.predAbove x = c' → A < x := fun hx =>
    lt_of_predAbove_lt (by rw [eA, hx]; exact hac)
  have lB : ∀ {x}, c.predAbove x = c' → x < B := fun hx =>
    lt_of_predAbove_lt (by rw [eB, hx]; exact hcb)
  by_cases hy : y = j
  · subst hy
    have hyA := (predAbove_eq_self_iff y yA).1 eyA
    have hyB := (predAbove_eq_self_iff y yB).1 eyB
    by_cases hc : c' = c
    · subst hc
      have := t.stubs B yB hB hyB (fun e => hB' ⟨Or.inl e, hyB⟩) (fun e => hB' ⟨Or.inr e, hyB⟩)
      exact absurd this (not_lt.2 (lB ((predAbove_eq_self_iff c' _).2 (Or.inl rfl))).le)
    · have hx : CS = CT := eq_of_predAbove_eq_of_ne (eCS.trans eCT.symm) (eCS ▸ hc)
      subst hx
      by_cases hout : CS < c.castSucc
      · -- the horizontal segment of `A` reaches the block
        obtain ⟨Q, hQ, hdQ⟩ : ∃ Q, CS < Q ∧ 0 < d (Q, yA) := by
          have hsum : d (c.castSucc, yA) + d (c.succ, yA) = 1 := by
            rcases hyA with rfl | rfl <;> [exact t.lower; exact t.upper]
          rcases Nat.eq_zero_or_pos (d (c.castSucc, yA)) with h0 | h0
          · exact ⟨_, hout.trans Fin.castSucc_lt_succ, by grind⟩
          · exact ⟨_, hout, h0⟩
        exact h.noCrossing A Q CS S yA T hA hdQ hS hT (lA eCS) hQ (lS eyA) (lT eyA)
      · have hgt : c.succ < CS := by
          rcases lt_trichotomy CS c.succ with hl | hl | hl
          · have hle : CS = c.castSucc := le_antisymm
              (Fin.le_def.2 (by simp [Fin.lt_def] at hl ⊢; omega)) (not_lt.1 hout)
            exact absurd (eCS ▸ (predAbove_eq_self_iff c CS).2 (Or.inl hle)) hc
          · exact absurd (eCS ▸ (predAbove_eq_self_iff c CS).2 (Or.inr hl)) hc
          · exact hl
        obtain ⟨Q, hQ, hdQ⟩ : ∃ Q, Q < CS ∧ 0 < d (Q, yB) := by
          have hsum : d (c.castSucc, yB) + d (c.succ, yB) = 1 := by
            rcases hyB with rfl | rfl <;> [exact t.lower; exact t.upper]
          rcases Nat.eq_zero_or_pos (d (c.succ, yB)) with h0 | h0
          · exact ⟨_, Fin.castSucc_lt_succ.trans hgt, by grind⟩
          · exact ⟨_, hgt, h0⟩
        exact h.noCrossing Q B CS S yB T hdQ hB hS hT hQ (lB eCS) (lS eyB) (lT eyB)
  · have hm : yA = yB := eq_of_predAbove_eq_of_ne (eyA.trans eyB.symm) (eyA ▸ hy)
    subst hm
    by_cases hc : c' = c
    · subst hc
      have hCS := (predAbove_eq_self_iff c' CS).1 eCS
      have hCT := (predAbove_eq_self_iff c' CT).1 eCT
      have hne : yA ≠ j.castSucc ∧ yA ≠ j.succ := by
        constructor <;> rintro rfl <;> exact hy (eyA ▸ by simp)
      by_cases hlow : yA < j.castSucc
      · obtain ⟨R, hR, hdR⟩ : ∃ R, yA < R ∧ 0 < d (CS, R) := by
          have hsum : d (CS, j.castSucc) + d (CS, j.succ) = 1 := by
            rcases hCS with rfl | rfl <;> [exact t.left; exact t.right]
          rcases Nat.eq_zero_or_pos (d (CS, j.castSucc)) with h0 | h0
          · exact ⟨_, hlow.trans Fin.castSucc_lt_succ, by grind⟩
          · exact ⟨_, hlow, h0⟩
        exact h.noCrossing A B CS S yA R hA hB hS hdR (lA eCS) (lB eCS) (lS eyA) hR
      · have hgt : j.succ < yA := by
          refine lt_of_le_of_ne ?_ hne.2.symm
          have := lt_of_le_of_ne (not_lt.1 hlow) hne.1.symm
          simp [Fin.lt_def, Fin.le_def] at this ⊢
          omega
        obtain ⟨R, hR, hdR⟩ : ∃ R, R < yA ∧ 0 < d (CT, R) := by
          have hsum : d (CT, j.castSucc) + d (CT, j.succ) = 1 := by
            rcases hCT with rfl | rfl <;> [exact t.left; exact t.right]
          rcases Nat.eq_zero_or_pos (d (CT, j.succ)) with h0 | h0
          · exact ⟨_, Fin.castSucc_lt_succ.trans hgt, by grind⟩
          · exact ⟨_, hgt, h0⟩
        exact h.noCrossing A B CT R yA T hA hB hdR hT (lA eCT) (lB eCT) hR (lT eyA)
    · have hx : CS = CT := eq_of_predAbove_eq_of_ne (eCS.trans eCT.symm) (eCS ▸ hc)
      subst hx
      exact h.noCrossing A B CS S yA T hA hB hS hT (lA eCS) (lB eCS) (lS eyA) (lT eyA)

/-- The deletion keeps another block turned. -/
theorem IsTurn.mergeDegree {d : Fin (n + 1) × Fin (n + 1) → ℕ} {W E S N : Fin (n + 1)}
    (u : IsTurn d W E S N) {c j : Fin n}
    (hW : W ≠ c.castSucc ∧ W ≠ c.succ) (hE : E ≠ c.castSucc ∧ E ≠ c.succ)
    (hS : S ≠ j.castSucc ∧ S ≠ j.succ) (hN : N ≠ j.castSucc ∧ N ≠ j.succ) :
    IsTurn (Grid.mergeDegree c j d) (c.predAbove W) (c.predAbove E) (j.predAbove S)
      (j.predAbove N) := by
  have single : ∀ {c : Fin n} {x : Fin (n + 1)}, x ≠ c.castSucc ∧ x ≠ c.succ → ∀ x',
      c.predAbove x' = c.predAbove x → x' = x := fun {c x} hx x' e =>
    (eq_of_predAbove_eq_of_ne e.symm fun e' =>
      ((predAbove_eq_self_iff c x).1 e').elim hx.1 hx.2).symm
  have hval : ∀ {x y}, x ≠ c.castSucc ∧ x ≠ c.succ → y ≠ j.castSucc ∧ y ≠ j.succ →
      Grid.mergeDegree c j d (c.predAbove x, j.predAbove y) = d (x, y) := by
    intro x y hx hy
    rw [Grid.mergeDegree, sum_eq_single_of_mem (x, y) (by simp) fun p hp hne => ?_]
    · exact if_neg fun e => e.1.elim hx.1 hx.2
    · rw [mem_filter, Prod.mk.injEq] at hp
      exact absurd (Prod.ext (single hx _ hp.2.1) (single hy _ hp.2.2)) hne
  have next : ∀ {c : Fin n} {x x' : Fin (n + 1)}, x.val + 1 = x'.val →
      x ≠ c.castSucc ∧ x ≠ c.succ → x' ≠ c.castSucc ∧ x' ≠ c.succ →
      (c.predAbove x).val + 1 = (c.predAbove x').val := by
    intro c x x' e hx hx'
    by_cases h1 : c.castSucc < x <;> by_cases h2 : c.castSucc < x' <;>
      simp only [Fin.predAbove, h1, h2, dif_pos, dif_neg, not_false_eq_true, Fin.val_pred,
        Fin.coe_castPred] <;>
      simp only [Fin.lt_def, ne_eq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  refine ⟨next u.west hW hE, next u.south hS hN, ?_, ?_, ?_, ?_, fun a b hab hb haW haE => ?_⟩
  · rw [hval hW hS, hval hE hS]; exact u.lower
  · rw [hval hW hN, hval hE hN]; exact u.upper
  · rw [hval hW hS, hval hW hN]; exact u.left
  · rw [hval hE hS, hval hE hN]; exact u.right
  obtain ⟨x, y, ex, ey, hd, -⟩ := exists_of_mergeDegree_pos hab
  simp only at ex ey
  subst ex
  have hy : y = S ∨ y = N := by
    rcases hb with e | e
    · exact Or.inl (single hS _ (ey.trans e))
    · exact Or.inr (single hN _ (ey.trans e))
  have hlt := u.stubs x y hd hy (fun e => haW (e ▸ rfl)) (fun e => haE (e ▸ rfl))
  exact predAbove_lt_predAbove hlt fun e => hW.2 e.2

end Grid
