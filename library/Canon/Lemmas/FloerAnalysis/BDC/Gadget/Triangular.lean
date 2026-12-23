/-
The change of basis that makes the differential of a code with a strip triangular.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Gadget.Counts
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Matrix.Basic

/-!
# The triangular form at a strip

Let `τ` send a generator with its point at a crossing of the first arc in the strip to the one
with the point across the strip.  In the basis changed by `1 + τ` the differential of the code
sends no generator of the first arc to one of the second, so the complex is the cone of a map from
the complex of one resolution of the circle to that of the other.

## Main results

* `FloerAnalysis.Gadget.changeBasis_mul_self`: the change of basis is an involution.
* `FloerAnalysis.Gadget.conj_apply_eq_zero`: in the changed basis the differential is triangular.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}

/-- The generators of a code. -/
abbrev Gen (circ : Fin m × Bool → Fin g) : Type :=
  {x : Finset (Fin m) // IsGenerator circ x}

/-- The counts of domains of index one, modulo two, as a matrix from the rows to the columns. -/
noncomputable def countMatrix (hc : IsDartCode edge circ) (P : Finset (Fin m × ZMod 4)) :
    Matrix (Gen circ) (Gen circ) (ZMod 2) :=
  fun x y => ((indexOne hc P x.1 y.1).ncard : ZMod 2)

/-- A crossing of the first arc in the strip. -/
def IsSource (k N a : ℕ) : Prop :=
  a = k ∨ 1 ≤ a ∧ a ≤ N

/-- A crossing of the second arc in the strip. -/
def IsTarget (k N b : ℕ) : Prop :=
  b = 0 ∨ k < b ∧ b ≤ k + N

/-- The crossing across the strip from one of the first arc. -/
def across (k a : ℕ) : ℕ :=
  if a = k then 0 else k + a

/-- The crossing across the strip from one of the second arc. -/
def back (k b : ℕ) : ℕ :=
  if b = 0 then k else b - k

theorem across_back {b : ℕ} (hb : IsTarget k N b) (hN : N < k) : across k (back k b) = b := by
  simp only [across, back, IsTarget] at *
  split_ifs <;> omega

theorem back_across (k a : ℕ) : back k (across k a) = a := by
  simp only [across, back]
  split_ifs <;> omega

theorem isTarget_across {a : ℕ} (ha : IsSource k N a) : IsTarget k N (across k a) := by
  simp only [across, IsSource, IsTarget] at *
  split_ifs <;> omega

theorem isSource_back {b : ℕ} (hb : IsTarget k N b) : IsSource k N (back k b) := by
  simp only [back, IsSource, IsTarget] at *
  split_ifs <;> omega

variable (h : IsStrip hc o P L k N)

/-- The point of a generator on the circle. -/
noncomputable def point (x : Gen circ) : ℕ :=
  (h.exists_isAt x.2).choose

theorem isAt_point (x : Gen circ) : IsAt hc o L x.1 (point h x) :=
  (h.exists_isAt x.2).choose_spec

/-- A generator has its point on the first arc. -/
def InFirstArc (x : Gen circ) : Prop :=
  1 ≤ point h x ∧ point h x ≤ k

open scoped Classical in
/-- The matrix of `τ`. -/
noncomputable def crossMatrix : Matrix (Gen circ) (Gen circ) (ZMod 2) :=
  fun x y =>
    if IsSource k N (point h x) ∧ y.1 = move hc o x.1 (point h x) (across k (point h x)) then 1
    else 0

/-- The change of basis. -/
noncomputable def changeBasis : Matrix (Gen circ) (Gen circ) (ZMod 2) :=
  1 + crossMatrix h

include h

theorem across_lt {a : ℕ} (ha : IsSource k N a) : across k a < L := by
  have := h.lt_right
  simp only [across, IsSource] at *
  split_ifs <;> omega

theorem back_lt {b : ℕ} (hb : IsTarget k N b) : back k b < L := by
  have := h.lt_left
  have := h.lt_right
  simp only [back, IsTarget] at *
  split_ifs <;> omega

theorem circ_across {a : ℕ} (ha : IsSource k N a) :
    circ (pt hc o (across k a), true) = circ (pt hc o a, true) := by
  rcases eq_or_ne a k with rfl | hne
  · simpa [across] using (h.circ_rung (Nat.zero_le N)).symm
  · rw [across, if_neg hne]
    exact h.circ_rung (ha.resolve_left hne).2

/-- The generator across the strip. -/
noncomputable def crossed (x : Gen circ) (hx : IsSource k N (point h x)) : Gen circ :=
  ⟨move hc o x.1 (point h x) (across k (point h x)),
    h.isGenerator_move x.2 (isAt_point h x) (across_lt h hx) (circ_across h hx)⟩

/-- The generator back across the strip. -/
noncomputable def uncrossed (y : Gen circ) (hy : IsTarget k N (point h y)) : Gen circ :=
  ⟨move hc o y.1 (point h y) (back k (point h y)),
    h.isGenerator_move y.2 (isAt_point h y) (back_lt h hy) (by
      have e := circ_across h (isSource_back hy)
      rw [across_back hy h.lt_left] at e
      exact e.symm)⟩

theorem point_crossed (x : Gen circ) (hx : IsSource k N (point h x)) :
    point h (crossed h x hx) = across k (point h x) :=
  (isAt_point h _).unique (h.isAt_move (isAt_point h x) (across_lt h hx))

theorem point_uncrossed (y : Gen circ) (hy : IsTarget k N (point h y)) :
    point h (uncrossed h y hy) = back k (point h y) :=
  (isAt_point h _).unique (h.isAt_move (isAt_point h y) (back_lt h hy))

theorem crossMatrix_eq_one_iff (x z : Gen circ) (hz : IsTarget k N (point h z)) :
    (IsSource k N (point h x) ∧
      z.1 = move hc o x.1 (point h x) (across k (point h x))) ↔ x = uncrossed h z hz := by
  constructor
  · rintro ⟨hx, e⟩
    have hp : point h z = across k (point h x) := by
      rw [show z = crossed h x hx from Subtype.ext e, point_crossed h x hx]
    refine Subtype.ext ?_
    show x.1 = move hc o z.1 (point h z) (back k (point h z))
    rw [hp, back_across k _, e, move_move (isAt_point h x) (across_lt h hx)]
  · rintro rfl
    have hp := point_uncrossed h z hz
    refine ⟨hp ▸ isSource_back hz, ?_⟩
    rw [hp, across_back hz h.lt_left]
    exact (move_move (isAt_point h z) (back_lt h hz)).symm

open scoped Classical in
theorem crossMatrix_mul_apply (A : Matrix (Gen circ) (Gen circ) (ZMod 2)) (x y : Gen circ) :
    (crossMatrix h * A) x y =
      if hx : IsSource k N (point h x) then A (crossed h x hx) y else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hx
  · rw [Finset.sum_eq_single (crossed h x hx)]
    · simp [crossMatrix, crossed, hx]
    · intro z _ hz
      simp only [crossMatrix]
      rw [if_neg fun e => hz (Subtype.ext e.2), zero_mul]
    · simp
  · refine Finset.sum_eq_zero fun z _ => ?_
    simp only [crossMatrix]
    rw [if_neg fun e => hx e.1, zero_mul]

open scoped Classical in
theorem mul_crossMatrix_apply (A : Matrix (Gen circ) (Gen circ) (ZMod 2)) (x y : Gen circ) :
    (A * crossMatrix h) x y =
      if hy : IsTarget k N (point h y) then A x (uncrossed h y hy) else 0 := by
  rw [Matrix.mul_apply]
  split_ifs with hy
  · rw [Finset.sum_eq_single (uncrossed h y hy)]
    · simp only [crossMatrix]
      rw [if_pos ((crossMatrix_eq_one_iff h _ y hy).2 rfl), mul_one]
    · intro z _ hz
      simp only [crossMatrix]
      rw [if_neg fun e => hz ((crossMatrix_eq_one_iff h z y hy).1 e), mul_zero]
    · simp
  · refine Finset.sum_eq_zero fun z _ => ?_
    simp only [crossMatrix]
    rw [if_neg, mul_zero]
    rintro ⟨hz, e⟩
    rw [show y = crossed h z hz from Subtype.ext e, point_crossed h z hz] at hy
    exact hy (isTarget_across hz)

/-- `τ` after `τ` vanishes. -/
theorem crossMatrix_mul_self : crossMatrix h * crossMatrix h = 0 := by
  classical
  ext x y
  rw [crossMatrix_mul_apply, Matrix.zero_apply]
  split_ifs with hx
  · simp only [crossMatrix]
    refine if_neg fun e => ?_
    have h1 := e.1
    have := h.lt_left
    have := h.one_le
    rw [point_crossed h x hx] at h1
    simp only [across, IsSource] at h1 hx
    split_ifs at h1 <;> omega
  · rfl

/-- **The change of basis is an involution.** -/
theorem changeBasis_mul_self : changeBasis h * changeBasis h = 1 := by
  have e : crossMatrix h + crossMatrix h = 0 := by
    ext i j
    exact CharTwo.add_self_eq_zero _
  simp only [changeBasis, add_mul, mul_add, one_mul, mul_one, crossMatrix_mul_self, add_zero]
  rw [add_assoc, e, add_zero]

variable (hB : IsBinary hc P)
include hB

/-- Counts vanish unless the points are placed as a profile allows. -/
theorem countMatrix_eq_zero {x y : Gen circ}
    (hno : ∀ J R, ¬ IsProfile L k N (point h x) (point h y) J R) : countMatrix hc P x y = 0 := by
  have : indexOne hc P x.1 y.1 = ∅ := Set.eq_empty_iff_forall_notMem.2 fun D hD =>
    hno _ _ (h.isProfile hB x.2 y.2 hD (isAt_point h x) (isAt_point h y))
  simp [countMatrix, this]

/-- The four ways from the first arc to the second cancel. -/
theorem entries_add_eq_zero {x y : Gen circ} (hx : InFirstArc h x) (hy : ¬ InFirstArc h y) :
    countMatrix hc P x y + (crossMatrix h * countMatrix hc P) x y +
      (countMatrix hc P * crossMatrix h) x y +
      (crossMatrix h * (countMatrix hc P * crossMatrix h)) x y = 0 := by
  classical
  have h1 := h.lt_left
  have h2 := h.lt_right
  have h3 := h.one_le
  simp only [InFirstArc, not_and_or, not_le, Nat.lt_one_iff] at hx hy
  have hax := isAt_point h x
  have hby := isAt_point h y
  have hM : (point h x ≤ N ∧ point h y = 0) ∨
      (point h x = k ∧ k < point h y ∧ point h y ≤ k + N) ∨
      countMatrix hc P x y = 0 := by
    by_cases hne : ∀ J R, ¬ IsProfile L k N (point h x) (point h y) J R
    · exact Or.inr (Or.inr (countMatrix_eq_zero h hB hne))
    · push Not at hne
      obtain ⟨J, R, hp⟩ := hne
      exact (hp.cases_fst hx hy).imp_right Or.inl
  rw [crossMatrix_mul_apply, mul_crossMatrix_apply, crossMatrix_mul_apply]
  simp only [mul_crossMatrix_apply]
  by_cases hxs : IsSource k N (point h x)
  · rw [dif_pos hxs, dif_pos hxs]
    have hpx := point_crossed h x hxs
    have hTM : countMatrix hc P (crossed h x hxs) y ≠ 0 →
        (point h x = k ∧ point h y = 0) ∨ (point h x ≠ k ∧ k < point h y ∧
          point h y ≤ k + N) := fun hne => by
      by_contra hcon
      refine hne (countMatrix_eq_zero h hB fun J R hp => hcon ?_)
      rw [hpx] at hp
      have := isTarget_across hxs
      simp only [IsTarget, IsSource, across] at this hxs hp ⊢
      split_ifs at this hp with hk
      · have := hp.cases_outer (Or.inl rfl) hy
        omega
      · have := hp.cases_outer (Or.inr (by omega)) hy
        omega
    by_cases hyt : IsTarget k N (point h y)
    · rw [dif_pos hyt, dif_pos hyt]
      have hpy := point_uncrossed h y hyt
      have hMT : countMatrix hc P x (uncrossed h y hyt) ≠ 0 →
          (point h x = k ∧ point h y = 0) ∨ (point h x ≠ k ∧ point h y ≠ 0) := fun hne => by
        by_contra hcon
        refine hne (countMatrix_eq_zero h hB fun J R hp => hcon ?_)
        rw [hpy] at hp
        have := isSource_back hyt
        have := hp.cases_inner hx this
        have hyt' := hyt
        have hxs' := hxs
        simp only [IsTarget, IsSource, back] at this hyt' hxs' hcon
        split_ifs at this <;> omega
      have hTMT : countMatrix hc P (crossed h x hxs) (uncrossed h y hyt) ≠ 0 →
          (point h x = k ∧ point h y ≠ 0) ∨ (point h x ≠ k ∧ point h y = 0) := fun hne => by
        by_contra hcon
        refine hne (countMatrix_eq_zero h hB fun J R hp => hcon ?_)
        rw [hpx, hpy] at hp
        have := hp.cases_cross (isTarget_across hxs) (isSource_back hyt)
        have hyt' := hyt
        have hxs' := hxs
        simp only [IsTarget, IsSource, back, across] at this hyt' hxs' hcon
        split_ifs at this <;> omega
      by_cases hxk : point h x = k <;> by_cases hy0 : point h y = 0
      · have e1 : countMatrix hc P x y = 0 := by
          rcases hM with ⟨hle, -⟩ | ⟨-, hlt, -⟩ | e <;> omega
        have e2 : countMatrix hc P (crossed h x hxs) (uncrossed h y hyt) = 0 := by
          by_contra hne
          rcases hTMT hne with ⟨-, h'⟩ | ⟨h', -⟩ <;> contradiction
        have e3 : countMatrix hc P (crossed h x hxs) y =
            countMatrix hc P x (uncrossed h y hyt) := by
          have hc0 : IsAt hc o L (crossed h x hxs).1 0 := by
            have := isAt_point h (crossed h x hxs)
            rwa [hpx, hxk, across, if_pos rfl] at this
          have e := h.ncard_fixed hB (crossed h x hxs).2 y.2 hc0 (hy0 ▸ hby)
          simp only [countMatrix]
          rw [e]
          have i1 : move hc o (crossed h x hxs).1 0 k = x.1 := by
            have := move_move hax (across_lt h hxs)
            simp only [hxk, across, if_pos] at this
            simpa [crossed, hxk, across] using this
          have i2 : move hc o y.1 0 k = (uncrossed h y hyt).1 := by
            simp [uncrossed, hy0, back]
          rw [i1, i2]
        rw [e1, e2, e3]
        simp [CharTwo.add_self_eq_zero]
      · have hyr : k < point h y ∧ point h y ≤ k + N := hyt.resolve_left hy0
        have e1 : countMatrix hc P (crossed h x hxs) y = 0 := by
          by_contra hne
          rcases hTM hne with ⟨-, h'⟩ | ⟨h', -, -⟩ <;> contradiction
        have e2 : countMatrix hc P x (uncrossed h y hyt) = 0 := by
          by_contra hne
          rcases hMT hne with ⟨-, h'⟩ | ⟨h', -⟩ <;> contradiction
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hyr.1.le
        have e3 : countMatrix hc P x y =
            countMatrix hc P (crossed h x hxs) (uncrossed h y hyt) := by
          have e := h.ncard_fst_left hB x.2 y.2 (n := n) (by omega) (by omega) (hxk ▸ hax)
            (hn ▸ hby)
          simp only [countMatrix]
          rw [e]
          simp [crossed, uncrossed, hxk, hn, across, back, show ¬(k = 0 ∧ n = 0) by omega]
        rw [e1, e2, e3]
        simp [CharTwo.add_self_eq_zero]
      · have hxr : 1 ≤ point h x ∧ point h x ≤ N := hxs.resolve_left hxk
        have e1 : countMatrix hc P (crossed h x hxs) y = 0 := by
          by_contra hne
          rcases hTM hne with ⟨h', -⟩ | ⟨-, h', -⟩ <;> omega
        have e2 : countMatrix hc P x (uncrossed h y hyt) = 0 := by
          by_contra hne
          rcases hMT hne with ⟨h', -⟩ | ⟨-, h'⟩ <;> contradiction
        have e3 : countMatrix hc P x y =
            countMatrix hc P (crossed h x hxs) (uncrossed h y hyt) := by
          have e := h.ncard_fst_right hB x.2 y.2 hxr.1 hxr.2 hax (hy0 ▸ hby)
          simp only [countMatrix]
          rw [e]
          simp [crossed, uncrossed, hxk, hy0, across, back]
        rw [e1, e2, e3]
        simp [CharTwo.add_self_eq_zero]
      · have hxr : 1 ≤ point h x ∧ point h x ≤ N := hxs.resolve_left hxk
        have hyr : k < point h y ∧ point h y ≤ k + N := hyt.resolve_left hy0
        have e1 : countMatrix hc P x y = 0 := by
          rcases hM with ⟨-, h'⟩ | ⟨h', -, -⟩ | e <;> omega
        have e2 : countMatrix hc P (crossed h x hxs) (uncrossed h y hyt) = 0 := by
          by_contra hne
          rcases hTMT hne with ⟨h', -⟩ | ⟨-, h'⟩ <;> contradiction
        obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hyr.1.le
        have hc0 : IsAt hc o L (crossed h x hxs).1 (k + point h x) := by
          have := isAt_point h (crossed h x hxs)
          rwa [hpx, across, if_neg hxk] at this
        have e3 : countMatrix hc P (crossed h x hxs) y =
            countMatrix hc P x (uncrossed h y hyt) := by
          have e := h.ncard_strand hB (crossed h x hxs).2 y.2 hxr (j := n) ⟨by omega, by omega⟩
            hc0 (hn ▸ hby)
          simp only [countMatrix]
          rw [e]
          have i1 : move hc o (crossed h x hxs).1 (k + point h x) (point h x) = x.1 := by
            have := move_move hax (across_lt h hxs)
            simpa [crossed, across, hxk] using this
          have i2 : move hc o y.1 (k + n) n = (uncrossed h y hyt).1 := by
            simp [uncrossed, hn, back, show ¬(k = 0 ∧ n = 0) by omega]
          rw [i1, i2]
        rw [e1, e2, e3]
        simp [CharTwo.add_self_eq_zero]
    · rw [dif_neg hyt, dif_neg hyt]
      have e1 : countMatrix hc P (crossed h x hxs) y = 0 := by
        by_contra hne
        simp only [IsTarget, not_or] at hyt
        rcases hTM hne with ⟨-, h'⟩ | ⟨-, h'⟩ <;> omega
      have e2 : countMatrix hc P x y = 0 := by
        simp only [IsTarget, not_or] at hyt
        rcases hM with ⟨-, h'⟩ | ⟨-, h'⟩ | e <;> omega
      simp [e1, e2]
  · rw [dif_neg hxs, dif_neg hxs]
    simp only [IsSource, not_or, not_and, not_le] at hxs
    have e1 : countMatrix hc P x y = 0 := by
      rcases hM with ⟨h', -⟩ | ⟨h', -⟩ | e <;> omega
    simp only [e1, zero_add, add_zero]
    split_ifs with hyt
    · refine countMatrix_eq_zero h hB fun J R hp => ?_
      rw [point_uncrossed h y hyt] at hp
      have := hp.cases_inner hx (isSource_back hyt)
      omega
    · rfl

/-- **The differential is triangular in the changed basis**: no generator of the first arc goes
to one of the second. -/
theorem conj_apply_eq_zero {x y : Gen circ} (hx : InFirstArc h x) (hy : ¬ InFirstArc h y) :
    (changeBasis h * countMatrix hc P * changeBasis h) x y = 0 := by
  simp only [changeBasis, add_mul, one_mul, mul_add, mul_one, Matrix.add_apply, Matrix.mul_assoc]
  rw [← entries_add_eq_zero h hB hx hy]
  ring

end FloerAnalysis.Gadget
