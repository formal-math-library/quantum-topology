/-
Periodic walks of meanders along the axis and their cuts.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.MatchingExists
import Canon.Lemmas.BorderedFloer.CurveFloer.PeriodicMeander
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Periodic walks

The places `w t`, `t` in `ℤ`, at which a periodic meander passes the axis satisfy
`w (t + 2 p) = w t + 1`; the steps from even times are above the axis, the others below, and steps
on one side do not cross.  A point of the axis that no step above spans is an upper cut.  Upper
cuts exist, no upper cut is a lower one, the points between two consecutive upper cuts are a
period, the steps above match them, and exactly one more of them of even time than of odd time
lies left of a lower cut.

## Main definitions

* `BorderedFloer.CurveFloer.IsPeriodicWalk`: periodic walks.
* `BorderedFloer.CurveFloer.mirror`: the walk reflected, read backwards.
* `BorderedFloer.CurveFloer.IsUpperCut`: upper cuts; a lower cut is one of the mirrored walk.
* `BorderedFloer.CurveFloer.Block`: the places in one period.
* `BorderedFloer.CurveFloer.upperArcs`: the matrix of the steps above in a block.

## Main results

* `BorderedFloer.CurveFloer.IsPeriodicWalk.exists_cuts`
* `BorderedFloer.CurveFloer.IsPeriodicWalk.isMatching_upperArcs`
* `BorderedFloer.CurveFloer.IsPeriodicWalk.card_odd_add_one_eq`
-/

open Matrix Set

noncomputable section

namespace BorderedFloer.CurveFloer

/-- The places of a periodic meander: steps of one parity do not cross. -/
structure IsPeriodicWalk (w : ℤ → ℝ) (p : ℕ) : Prop where
  /-- A period is not empty. -/
  pos : 0 < p
  /-- In `2 p` steps the walk moves one period along the axis. -/
  add_period : ∀ t, w (t + 2 * p) = w t + 1
  /-- The places are different. -/
  injective : Function.Injective w
  /-- Two steps of one parity do not cross. -/
  noncrossing : ∀ a b, a ≠ b → Even (a + b) →
    (w b ∈ uIoo (w a) (w (a + 1)) ↔ w (b + 1) ∈ uIoo (w a) (w (a + 1)))

/-- The walk reflected and read backwards: it exchanges the two sides. -/
def mirror (w : ℤ → ℝ) (t : ℤ) : ℝ :=
  -w (-t)

/-- An upper cut: no place, and under no step from an even time. -/
def IsUpperCut (w : ℤ → ℝ) (c : ℝ) : Prop :=
  (∀ t, w t ≠ c) ∧ ∀ t, Even t → c ∉ uIoo (w t) (w (t + 1))

variable {w : ℤ → ℝ} {p : ℕ}

/-- A negative lies between two negatives if the number lies between the numbers. -/
theorem neg_mem_uIoo_neg {a b v : ℝ} : -v ∈ uIoo (-a) (-b) ↔ v ∈ uIoo b a := by
  rcases le_total a b with h | h
  · rw [uIoo_of_ge (neg_le_neg h), uIoo_of_ge h, mem_Ioo, mem_Ioo, neg_lt_neg_iff, neg_lt_neg_iff,
      and_comm]
  · rw [uIoo_of_le (neg_le_neg h), uIoo_of_le h, mem_Ioo, mem_Ioo, neg_lt_neg_iff, neg_lt_neg_iff,
      and_comm]

namespace IsPeriodicWalk

/-- Whole periods. -/
theorem add_mul (hw : IsPeriodicWalk w p) (t q : ℤ) : w (t + 2 * p * q) = w t + q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [mul_add, mul_one, ← add_assoc, hw.add_period, ih]
    push_cast
    ring
  | pred q ih =>
    have h := hw.add_period (t + 2 * p * (-(q : ℤ) - 1))
    rw [show t + 2 * (p : ℤ) * (-(q : ℤ) - 1) + 2 * p = t + 2 * p * (-(q : ℤ)) by ring, ih] at h
    push_cast at h ⊢
    linarith

/-- The mirrored walk is periodic. -/
theorem mirror (hw : IsPeriodicWalk w p) : IsPeriodicWalk (mirror w) p where
  pos := hw.pos
  add_period t := by
    have h := hw.add_period (-(t + 2 * p))
    rw [show -(t + 2 * (p : ℤ)) + 2 * p = -t by ring] at h
    simp only [CurveFloer.mirror, h]
    ring
  injective a b h := neg_injective (hw.injective (neg_injective h))
  noncrossing a b hab he := by
    have h := hw.noncrossing (-(a + 1)) (-(b + 1)) (by omega) (by
      rw [Int.even_iff] at he ⊢
      omega)
    simp only [CurveFloer.mirror, neg_mem_uIoo_neg]
    rw [show -(a + 1) + 1 = -a by ring, show -(b + 1) + 1 = -b by ring] at h
    exact h.symm

/-- Steps are shorter than a period. -/
theorem abs_sub_lt_one (hw : IsPeriodicWalk w p) (t : ℤ) : |w (t + 1) - w t| < 1 := by
  have hp := hw.pos
  have hne : |w (t + 1) - w t| ≠ 1 := fun h => by
    rcases abs_cases (w (t + 1) - w t) with ⟨he, -⟩ | ⟨he, -⟩ <;> rw [he] at h
    · have : w (t + 1) = w (t + 2 * p) := by rw [hw.add_period]; linarith
      have := hw.injective this
      omega
    · have : w t = w (t + 1 + 2 * p) := by rw [hw.add_period]; linarith
      have := hw.injective this
      omega
  refine (lt_or_gt_of_ne hne).resolve_right fun h => ?_
  rcases le_total (w t) (w (t + 1)) with hle | hle
  · have hn := hw.noncrossing t (t + 2 * p) (by omega) ⟨t + p, by ring⟩
    rw [show t + 2 * (p : ℤ) + 1 = t + 1 + 2 * p by ring, hw.add_period, hw.add_period,
      uIoo_of_le hle, mem_Ioo, mem_Ioo] at hn
    rw [abs_of_nonneg (by linarith)] at h
    linarith [(hn.1 ⟨by linarith, by linarith⟩).2]
  · have hn := hw.noncrossing t (t + 2 * p) (by omega) ⟨t + p, by ring⟩
    rw [show t + 2 * (p : ℤ) + 1 = t + 1 + 2 * p by ring, hw.add_period, hw.add_period,
      uIoo_of_ge hle, mem_Ioo, mem_Ioo] at hn
    rw [abs_of_nonpos (by linarith)] at h
    linarith [(hn.2 ⟨by linarith, by linarith⟩).2]

/-- Finitely many times have their place in a bounded interval. -/
theorem finite_preimage_Icc (hw : IsPeriodicWalk w p) (a b : ℝ) : (w ⁻¹' Icc a b).Finite := by
  have hp : (0 : ℤ) < 2 * p := by have := hw.pos; omega
  refine ((finite_Ico (0 : ℤ) (2 * p)).biUnion fun r _ =>
    ((finite_Icc ⌊a - w r⌋ ⌈b - w r⌉).image fun q => r + 2 * p * q)).subset fun t ht => ?_
  refine mem_biUnion (x := t % (2 * p)) ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    ⟨t / (2 * p), ⟨?_, ?_⟩, Int.emod_add_mul_ediv t _⟩
  · have h := hw.add_mul (t % (2 * p)) (t / (2 * p))
    rw [Int.emod_add_mul_ediv] at h
    exact Int.cast_le.1 ((Int.floor_le (a - w (t % (2 * p)))).trans
      (by linarith [ht.1] : a - w (t % (2 * p)) ≤ ((t / (2 * p) : ℤ) : ℝ)))
  · have h := hw.add_mul (t % (2 * p)) (t / (2 * p))
    rw [Int.emod_add_mul_ediv] at h
    exact Int.cast_le.1 ((by linarith [ht.2] :
      ((t / (2 * p) : ℤ) : ℝ) ≤ b - w (t % (2 * p))).trans (Int.le_ceil _))

/-- There is an upper cut. -/
theorem exists_isUpperCut (hw : IsPeriodicWalk w p) : ∃ c, IsUpperCut w c := by
  classical
  obtain ⟨k, -, hk⟩ := (Finset.range p).exists_max_image
    (fun k : ℕ => |w (2 * k + 1) - w (2 * k)|) ⟨0, Finset.mem_range.2 hw.pos⟩
  have hmax : ∀ t, Even t → |w (t + 1) - w t| ≤ |w (2 * k + 1) - w (2 * k)| := by
    rintro t ⟨m, rfl⟩
    have hp : (0 : ℤ) < p := by exact_mod_cast hw.pos
    have h := hk (m % p).toNat (Finset.mem_range.2 (by
      have := Int.emod_lt_of_pos m hp
      have := Int.emod_nonneg m hp.ne'
      omega))
    rw [Int.toNat_of_nonneg (Int.emod_nonneg m hp.ne')] at h
    rw [show m + m = 2 * (m % p) + 2 * p * (m / p) by
        have := Int.emod_add_mul_ediv m p
        rw [mul_assoc]
        omega,
      show 2 * (m % p) + 2 * p * (m / p) + 1 = 2 * (m % p) + 1 + 2 * p * (m / p) by ring,
      hw.add_mul, hw.add_mul]
    simpa using h
  obtain ⟨l, hl⟩ : ∃ l, l = min (w (2 * k)) (w (2 * k + 1)) := ⟨_, rfl⟩
  obtain ⟨tl, htl, htl'⟩ : ∃ tl, w tl = l ∧ (tl = 2 * (k : ℤ) ∨ tl = 2 * k + 1) := by
    rcases min_choice (w (2 * (k : ℤ))) (w (2 * k + 1)) with h | h <;> rw [hl, h]
    · exact ⟨_, rfl, Or.inl rfl⟩
    · exact ⟨_, rfl, Or.inr rfl⟩
  obtain ⟨s, hs, hsmax⟩ := ((hw.finite_preimage_Icc (l - 1) l).inter_of_left
    {t | w t < l}).toFinset.exists_max_image w ⟨tl - 2 * p, by
      have h := hw.add_period (tl - 2 * p)
      rw [sub_add_cancel] at h
      exact (Finite.mem_toFinset _).2 ⟨⟨by linarith, by linarith⟩,
        show w (tl - 2 * p) < l by linarith⟩⟩
  simp only [Finite.mem_toFinset, mem_inter_iff, mem_preimage, mem_Icc, Set.mem_ofPred_eq]
    at hs hsmax
  have hgap : ∀ t, ¬ (w s < w t ∧ w t < l) := fun t ⟨h₁, h₂⟩ =>
    (hsmax t ⟨⟨by linarith [hs.1.1], h₂.le⟩, h₂⟩).not_gt h₁
  refine ⟨(w s + l) / 2, fun t ht => hgap t ⟨by linarith [hs.2], by linarith [hs.2]⟩,
    fun t ht hc => ?_⟩
  obtain ⟨a, b, hab, hlo, hhi, hmin, hmax'⟩ : ∃ a b, (a = t ∧ b = t + 1 ∨ a = t + 1 ∧ b = t) ∧
      w a < (w s + l) / 2 ∧ (w s + l) / 2 < w b ∧ min (w t) (w (t + 1)) = w a ∧
      max (w t) (w (t + 1)) = w b := by
    rcases le_total (w t) (w (t + 1)) with h | h
    · rw [uIoo_of_le h, mem_Ioo] at hc
      exact ⟨t, t + 1, Or.inl ⟨rfl, rfl⟩, hc.1, hc.2, min_eq_left h, max_eq_right h⟩
    · rw [uIoo_of_ge h, mem_Ioo] at hc
      exact ⟨t + 1, t, Or.inr ⟨rfl, rfl⟩, hc.1, hc.2, min_eq_right h, max_eq_left h⟩
  have hb : l ≤ w b := not_lt.1 fun h => hgap b ⟨by linarith [hs.2], h⟩
  have ha : w a ≤ w s := not_lt.1 fun h => hgap a ⟨h, by linarith⟩
  have hne : t ≠ 2 * k := by
    rintro rfl
    rw [hmin] at hl
    linarith [hs.2]
  have hbl : b ≠ tl := by
    rintro rfl
    rw [Int.even_iff] at ht
    omega
  have hb' : l < w b := hb.lt_of_ne fun h => hbl (hw.injective (h.symm.trans htl.symm))
  have hin : w (2 * k) ∈ uIoo (w t) (w (t + 1)) ∧ w (2 * k + 1) ∈ uIoo (w t) (w (t + 1)) := by
    have h := hw.noncrossing t (2 * k) hne (ht.add (even_two_mul _))
    have hlm : l ∈ uIoo (w t) (w (t + 1)) := by
      rw [uIoo, mem_Ioo]
      exact ⟨by show min (w t) (w (t + 1)) < l; linarith [hs.2],
        by show l < max (w t) (w (t + 1)); linarith⟩
    rcases htl' with rfl | rfl <;> rw [← htl] at hlm
    · exact ⟨hlm, h.1 hlm⟩
    · exact ⟨h.2 hlm, hlm⟩
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hin
  change min (w t) (w (t + 1)) < _ at h₁ h₃
  change _ < max (w t) (w (t + 1)) at h₂ h₄
  have := hmax t ht
  rw [← max_sub_min_eq_abs, ← max_sub_min_eq_abs] at this
  rcases le_total (w (2 * k)) (w (2 * k + 1)) with h | h
  · rw [max_eq_right h, min_eq_left h] at this
    linarith
  · rw [max_eq_left h, min_eq_right h] at this
    linarith

end IsPeriodicWalk

/-- A cut moved by a whole period is a cut. -/
theorem IsUpperCut.add_intCast (hw : IsPeriodicWalk w p) {c : ℝ} (hc : IsUpperCut w c) (q : ℤ) :
    IsUpperCut w (c + q) := by
  have h : ∀ t, w t = w (t - 2 * p * q) + q := fun t => by
    rw [← hw.add_mul, sub_add_cancel]
  refine ⟨fun t ht => hc.1 (t - 2 * p * q) (by linarith [h t]), fun t ht hmem => ?_⟩
  refine hc.2 (t - 2 * p * q) (ht.sub (((even_two_mul _).mul_right _))) ?_
  rw [h t, h (t + 1), show t + 1 - 2 * p * q = t - 2 * p * q + 1 by ring] at hmem
  rcases le_total (w (t - 2 * p * q)) (w (t - 2 * p * q + 1)) with hle | hle
  · rw [uIoo_of_le (by linarith), mem_Ioo] at hmem
    rw [uIoo_of_le hle, mem_Ioo]
    constructor <;> linarith
  · rw [uIoo_of_ge (by linarith), mem_Ioo] at hmem
    rw [uIoo_of_ge hle, mem_Ioo]
    constructor <;> linarith

/-- A lower cut is under no step from an odd time. -/
theorem IsUpperCut.notMem_of_odd {e : ℝ} (he : IsUpperCut (mirror w) (-e)) {t : ℤ}
    (ht : ¬ Even t) : e ∉ uIoo (w t) (w (t + 1)) := fun h => by
  refine he.2 (-(t + 1)) (by rw [Int.even_iff] at ht ⊢; omega) ?_
  rw [show -(t + 1) + 1 = -t by ring]
  simpa only [mirror, neg_neg, neg_mem_uIoo_neg, uIoo_comm] using h

/-- The period of the upper cuts does not change along a step above. -/
theorem IsUpperCut.floor_eq (hw : IsPeriodicWalk w p) {c : ℝ} (hc : IsUpperCut w c) {t : ℤ}
    (ht : Even t) : ⌊w t - c⌋ = ⌊w (t + 1) - c⌋ := by
  have key : ∀ x y, w x < w y → (x = t ∧ y = t + 1 ∨ x = t + 1 ∧ y = t) →
      ⌊w x - c⌋ = ⌊w y - c⌋ := by
    intro x y hxy hor
    refine (Int.floor_mono (by linarith)).antisymm (not_lt.1 fun hlt => ?_)
    have h₁ := Int.floor_le (w y - c)
    have h₂ := Int.lt_floor_add_one (w x - c)
    have h₃ : ((⌊w x - c⌋ : ℤ) : ℝ) + 1 ≤ (⌊w y - c⌋ : ℤ) := by exact_mod_cast hlt
    have hy : c + (⌊w y - c⌋ : ℤ) < w y :=
      lt_of_le_of_ne (by linarith) fun h => (hc.add_intCast hw _).1 y h.symm
    refine (hc.add_intCast hw ⌊w y - c⌋).2 t ht ?_
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [uIoo_of_le hxy.le]
      exact ⟨by linarith, hy⟩
    · rw [uIoo_of_ge hxy.le]
      exact ⟨by linarith, hy⟩
  rcases lt_trichotomy (w t) (w (t + 1)) with h | h | h
  · exact key _ _ h (Or.inl ⟨rfl, rfl⟩)
  · rw [h]
  · exact (key _ _ h (Or.inr ⟨rfl, rfl⟩)).symm

namespace IsPeriodicWalk

/-- The period of the lower cuts does not change along a step below. -/
theorem floor_eq_of_odd (hw : IsPeriodicWalk w p) {e : ℝ}
    (he : IsUpperCut (CurveFloer.mirror w) (-e)) {t : ℤ} (ht : ¬ Even t) :
    ⌊w t - e⌋ = ⌊w (t + 1) - e⌋ := by
  have h := he.floor_eq hw.mirror (t := -(t + 1)) (by rw [Int.even_iff] at ht ⊢; omega)
  simp only [CurveFloer.mirror, show -(t + 1) + 1 = -t by ring, neg_neg, sub_neg_eq_add,
    neg_add_eq_sub] at h
  have hne : ∀ s, Int.fract (w s - e) ≠ 0 := fun s h0 => by
    refine (he.add_intCast hw.mirror (-⌊w s - e⌋)).1 (-s) ?_
    rw [Int.fract, sub_eq_zero] at h0
    simp only [CurveFloer.mirror, neg_neg]
    push_cast
    linarith
  have hflip : ∀ s, ⌊e - w s⌋ = -⌊w s - e⌋ - 1 := fun s => by
    have h0 : (⌊w s - e⌋ : ℝ) < w s - e := (Int.floor_le _).lt_of_ne fun h0 =>
      hne s (by rw [Int.fract, h0, sub_self])
    rw [← neg_sub, Int.floor_neg, (Int.ceil_eq_iff (z := ⌊w s - e⌋ + 1)).2 ⟨by push_cast; linarith,
      by push_cast; linarith [Int.lt_floor_add_one (w s - e)]⟩]
    ring
  rw [hflip, hflip] at h
  omega

/-- **Cuts exist**: an upper cut and a lower one strictly inside its period. -/
theorem exists_cuts (hw : IsPeriodicWalk w p) :
    ∃ c e, IsUpperCut w c ∧ IsUpperCut (CurveFloer.mirror w) (-e) ∧ c < e ∧ e < c + 1 := by
  obtain ⟨c, hc⟩ := hw.exists_isUpperCut
  obtain ⟨d, hd⟩ := hw.mirror.exists_isUpperCut
  obtain ⟨e, he⟩ : ∃ e, e = -(d + (⌊-d - c⌋ : ℤ)) := ⟨_, rfl⟩
  have hed : IsUpperCut (CurveFloer.mirror w) (-e) := by
    rw [he, neg_neg]
    exact hd.add_intCast hw.mirror _
  refine ⟨c, e, hc, hed, lt_of_le_of_ne (by rw [he]; linarith [Int.floor_le (-d - c)]) ?_,
    by rw [he]; linarith [Int.lt_floor_add_one (-d - c)]⟩
  -- a point under no step at all would be passed by none
  intro hce
  have hne : ∀ t, c ∉ uIoo (w t) (w (t + 1)) := fun t h => by
    by_cases ht : Even t
    · exact hc.2 t ht h
    · exact hed.notMem_of_odd ht (hce ▸ h)
  have hall : ∀ q : ℕ, ∀ t, w t < c → w (t + q) < c := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro t ht
      refine (lt_or_gt_of_ne (hc.1 _)).resolve_right fun h => hne (t + q) ?_
      rw [Nat.cast_succ, ← add_assoc] at h
      rw [uIoo_of_le ((ih t ht).trans h).le]
      exact ⟨ih t ht, h⟩
  have h1 := hw.add_mul 0 (⌊c - w 0⌋ - 1)
  have h2 := hall (2 * p * (⌈c - w 0⌉ + 1 - (⌊c - w 0⌋ - 1))).toNat _
    (show w (0 + 2 * p * (⌊c - w 0⌋ - 1)) < c by
    rw [h1]
    push_cast
    linarith [Int.floor_le (c - w 0)])
  rw [Int.toNat_of_nonneg (mul_nonneg (by positivity) (by
      linarith [Int.floor_le_ceil (c - w 0)])), add_assoc, ← mul_add, add_sub_cancel,
    hw.add_mul] at h2
  push_cast at h2
  linarith [Int.le_ceil (c - w 0)]

end IsPeriodicWalk

/-- The places of one period from `c`. -/
abbrev Block (w : ℤ → ℝ) (c : ℝ) : Type :=
  {v : ℝ // c < v ∧ v < c + 1 ∧ ∃ t, w t = v}

variable {c : ℝ}

/-- The time of a place. -/
def Block.time (x : Block w c) : ℤ :=
  x.2.2.2.choose

/-- A place is the place at its time. -/
theorem Block.apply_time (x : Block w c) : w x.time = x :=
  x.2.2.2.choose_spec

/-- The other end of the step above at a time. -/
def upperMate (t : ℤ) : ℤ :=
  if Even t then t + 1 else t - 1

/-- The matrix of the steps above in a block, from left to right. -/
def upperArcs (w : ℤ → ℝ) (c : ℝ) : Matrix (Block w c) (Block w c) (ZMod 2) :=
  Matrix.of fun x y => if x < y ∧ upperMate x.time = y.time then 1 else 0

namespace IsPeriodicWalk

/-- The times of a block are the residues of a period. -/
theorem bijective_time (hw : IsPeriodicWalk w p) (hc : IsUpperCut w c) :
    Function.Bijective fun x : Block w c => (x.time : ZMod (2 * p)) := by
  refine ⟨fun x y h => ?_, fun r => ?_⟩
  · obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h
    push_cast at hq
    have hy := hw.add_mul x.time q
    rw [← hq, add_sub_cancel, x.apply_time, y.apply_time] at hy
    have : (q : ℝ) < 1 ∧ (-1 : ℝ) < q :=
      ⟨by linarith [x.2.1, y.2.2.1], by linarith [x.2.2.1, y.2.1]⟩
    have hq0 : q = 0 := by
      have h₁ : q < 1 := by exact_mod_cast this.1
      have h₂ : -1 < q := by exact_mod_cast this.2
      omega
    subst hq0
    exact Subtype.ext (by simpa using hy.symm)
  · obtain ⟨t, rfl⟩ := ZMod.intCast_surjective r
    obtain ⟨s, hs⟩ : ∃ s, s = t + 2 * p * (-⌊w t - c⌋) := ⟨_, rfl⟩
    have hws : w s = w t - (⌊w t - c⌋ : ℤ) := by
      rw [hs, hw.add_mul]
      push_cast
      ring
    obtain ⟨x, hx'⟩ : ∃ x : Block w c, (x : ℝ) = w s :=
      ⟨⟨w s, (Ne.symm (hc.1 s)).lt_of_le (by linarith [Int.floor_le (w t - c)]),
        by linarith [Int.lt_floor_add_one (w t - c)], s, rfl⟩, rfl⟩
    have hx : x.time = s := hw.injective (x.apply_time.trans hx')
    refine ⟨x, ?_⟩
    show ((x.time : ℤ) : ZMod (2 * p)) = t
    rw [hx, hs, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨⌊w t - c⌋, by push_cast; ring⟩

/-- An arc of `upperArcs` runs forwards from an even time and backwards from an odd one. -/
theorem upperArcs_ne_zero {x y : Block w c} (h : upperArcs w c x y ≠ 0) :
    (Even x.time → y.time = x.time + 1) ∧ (¬ Even x.time → y.time = x.time - 1) := by
  by_cases hxy : x < y ∧ upperMate x.time = y.time
  · exact ⟨fun he => by simp [← hxy.2, upperMate, he], fun he => by simp [← hxy.2, upperMate, he]⟩
  · simp [upperArcs, hxy] at h

/-- **The steps above match the places of a block.** -/
theorem isMatching_upperArcs (hw : IsPeriodicWalk w p) (hc : IsUpperCut w c)
    [Fintype (Block w c)] : ∃ a b, IsMatching a b ∅ (upperArcs w c) ∧ a ∪ b = Finset.univ := by
  classical
  have hmate : ∀ x : Block w c, ∃ y : Block w c, y.time = upperMate x.time := fun x => by
    have hmem : c < w (upperMate x.time) ∧ w (upperMate x.time) < c + 1 := by
      have h0 : ⌊w x.time - c⌋ = 0 := by
        rw [x.apply_time, Int.floor_eq_zero_iff, mem_Ico]
        exact ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩
      have h1 : ⌊w (upperMate x.time) - c⌋ = 0 := by
        unfold upperMate
        split_ifs with he
        · rw [← hc.floor_eq hw he, h0]
        · have h := hc.floor_eq hw (t := x.time - 1) (by rw [Int.even_iff] at he ⊢; omega)
          rw [sub_add_cancel] at h
          rw [h, h0]
      rw [Int.floor_eq_zero_iff, mem_Ico] at h1
      exact ⟨(Ne.symm (hc.1 _)).lt_of_le (by linarith), by linarith⟩
    obtain ⟨y, hy⟩ : ∃ y : Block w c, (y : ℝ) = w (upperMate x.time) :=
      ⟨⟨_, hmem.1, hmem.2, _, rfl⟩, rfl⟩
    exact ⟨y, hw.injective (y.apply_time.trans hy)⟩
  choose σ hσ using hmate
  have hinv : ∀ t, upperMate (upperMate t) = t := fun t => by
    by_cases he : Even t <;> simp [upperMate, he]
  have hσ' : ∀ x, σ (σ x) = x ∧ σ x ≠ x := fun x =>
    ⟨Subtype.ext (by rw [← Block.apply_time, ← Block.apply_time, hσ, hσ, hinv]), fun h => by
      have := hσ x
      rw [h] at this
      unfold upperMate at this
      split_ifs at this <;> omega⟩
  have hnc : ∀ x y, ¬ (x < y ∧ y < σ x ∧ σ x < σ y) := by
    intro x y ⟨h₁, h₂, h₃⟩
    have lt : ∀ {a b : Block w c}, a < b → w a.time < w b.time := fun {a b} h => by
      rw [a.apply_time, b.apply_time]; exact h
    obtain ⟨s, hs, hsx⟩ : ∃ s, Even s ∧ (x.time = s ∧ (σ x).time = s + 1 ∨
        x.time = s + 1 ∧ (σ x).time = s) := by
      rw [hσ]
      unfold upperMate
      split_ifs with he
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨x.time - 1, by rw [Int.even_iff] at he ⊢; omega, Or.inr ⟨by ring, rfl⟩⟩
    obtain ⟨r, hr, hry⟩ : ∃ r, Even r ∧ (y.time = r ∧ (σ y).time = r + 1 ∨
        y.time = r + 1 ∧ (σ y).time = r) := by
      rw [hσ y]
      unfold upperMate
      split_ifs with he
      · exact ⟨_, he, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨y.time - 1, by rw [Int.even_iff] at he ⊢; omega, Or.inr ⟨by ring, rfl⟩⟩
    have hsr : s ≠ r := fun e => by
      have e₁ : y.time ≠ x.time := fun h => (lt h₁).ne (by rw [h])
      have e₂ : y.time ≠ (σ x).time := fun h => (lt h₂).ne (by rw [h])
      omega
    have h := hw.noncrossing s r hsr (hs.add hr)
    have hins : ∀ v, v ∈ uIoo (w s) (w (s + 1)) ↔ w x.time < v ∧ v < w (σ x).time := fun v => by
      rcases hsx with ⟨a, b⟩ | ⟨b, a⟩ <;> rw [a, b]
      · rw [uIoo_of_le (by rw [← b, ← a]; exact ((lt h₁).trans (lt h₂)).le), mem_Ioo]
      · rw [uIoo_of_ge (by rw [← b, ← a]; exact ((lt h₁).trans (lt h₂)).le), mem_Ioo]
    rw [hins, hins] at h
    rcases hry with ⟨a, b⟩ | ⟨b, a⟩ <;> rw [← b, ← a] at h
    · exact (lt h₃).not_gt (h.1 ⟨lt h₁, lt h₂⟩).2
    · exact (lt h₃).not_gt (h.2 ⟨lt h₁, lt h₂⟩).2
  have harc : upperArcs w c = arcMatrix (ZMod 2) σ Finset.univ := by
    ext x y
    simp only [upperArcs, arcMatrix, Matrix.of_apply, Finset.mem_univ, true_and]
    refine if_congr ⟨fun ⟨h, h'⟩ => ?_, fun ⟨h, h'⟩ => ⟨h' ▸ h, by rw [h', hσ]⟩⟩ rfl rfl
    have : y = σ x := Subtype.ext (by rw [← y.apply_time, ← (σ x).apply_time, hσ, h'])
    exact ⟨this ▸ h, this⟩
  obtain ⟨a, b, hM, hab⟩ := exists_isMatching (k := ZMod 2) (fun x => (hσ' x).1) Finset.univ
    (fun x _ => Finset.mem_univ _) fun x _ y _ hxy hyx => by
      have hne : σ y ≠ σ x := fun h => hxy.ne (by rw [← (hσ' x).1, ← h, (hσ' y).1])
      have hxσ : σ y ≠ x := fun h => hyx.ne (by rw [← (hσ' y).1, h])
      refine ⟨(hσ' y).2, (lt_or_gt_of_ne hxσ).resolve_left fun h => hnc (σ y) x ?_,
        (lt_or_gt_of_ne hne).resolve_right fun h => hnc x y ⟨hxy, hyx, h⟩⟩
      rw [(hσ' y).1]
      exact ⟨h, hxy, hyx⟩
  simp only [← harc, (fun x => (hσ' x).2 : ∀ x, σ x ≠ x), Finset.filter_false] at hM
  simp only [(fun x => (hσ' x).2 : ∀ x, σ x ≠ x), Finset.filter_false, Finset.union_empty] at hab
  exact ⟨a, b, hM, hab⟩

/-- **One more place of even time than of odd time lies between the two cuts.** -/
theorem card_odd_add_one_eq (hw : IsPeriodicWalk w p) (hc : IsUpperCut w c) {e : ℝ}
    (he : IsUpperCut (CurveFloer.mirror w) (-e)) (hce : c < e) (hec : e < c + 1)
    [Fintype (Block w c)] :
    ((Finset.univ.filter fun x : Block w c => (x : ℝ) < e).filter fun x => ¬ Even x.time).card + 1 =
      ((Finset.univ.filter fun x : Block w c => (x : ℝ) < e).filter fun x => Even x.time).card := by
  classical
  refine CurveFloer.card_odd_add_one_eq (F := fun k => ⌊w k - c⌋) (G := fun k => ⌊w k - e⌋)
    (t := Block.time) (p := p) (fun k => hc.floor_eq hw (even_two_mul k)) (fun k => ?_)
    (fun k => ?_)
    (fun k => ?_) (hw.bijective_time hc) fun x => ?_
  · show ⌊w (2 * k + 1) - e⌋ = ⌊w (2 * k + 2) - e⌋
    rw [hw.floor_eq_of_odd he (t := 2 * k + 1) (by simp [parity_simps]),
      show 2 * k + 1 + 1 = 2 * k + 2 by ring]
  · show ⌊w (k + 2 * p) - e⌋ = ⌊w k - e⌋ + 1
    rw [hw.add_period, add_sub_right_comm, Int.floor_add_one]
  · show ⌊w (k + 2 * p) - c⌋ = ⌊w k - c⌋ + 1
    rw [hw.add_period, add_sub_right_comm, Int.floor_add_one]
  · show ⌊w x.time - c⌋ - ⌊w x.time - e⌋ = _
    have hne : (x : ℝ) ≠ e := fun h => he.1 (-x.time) (by simp [CurveFloer.mirror, x.apply_time, h])
    rw [x.apply_time, Int.floor_eq_zero_iff.2 ⟨by linarith [x.2.1], by linarith [x.2.2.1]⟩]
    by_cases hx : (x : ℝ) < e
    · rw [Int.floor_eq_iff.2 (⟨by push_cast; linarith [x.2.1], by push_cast; linarith⟩ :
        ((-1 : ℤ) : ℝ) ≤ (x : ℝ) - e ∧ (x : ℝ) - e < ((-1 : ℤ) : ℝ) + 1)]
      simp [hx]
    · rw [Int.floor_eq_zero_iff.2 ⟨by linarith [not_lt.1 hx], by linarith [x.2.2.1]⟩]
      simp [hx]

end IsPeriodicWalk

end BorderedFloer.CurveFloer
