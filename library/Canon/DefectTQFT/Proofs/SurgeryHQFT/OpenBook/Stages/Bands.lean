/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Letter
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Stages.Positive
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.BendTransfer

/-!
# The window of a crossing in bands

The barycentres of triangles lie in three bands, by the bottom or the top among their corners, and
so do the slots.  At the flips of a crossing the slits stand diagonally, and the four triangles of
a flip are clearly left or clearly right of every other thing in their bands: this is a count of
corners, of which `p` and everything outside are left of the slits and `q` right of them.  All
four triangles but at most one share a band, and that one is in the next; the bend goes to their
mean with almost no weight on it.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.levelOf`: the band of six corners.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.flipEnd`, `oddEnd`, `homeLevel`: the triangles of a
  flip, the one that changes its band and the band of the others.
* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.classWeight`, `bendWeight`: the weights of the bend.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Corners.inBand_mean`,
  `DefectTQFT.SurgeryHQFT.OpenBook.Stages.Corners.gap_re`: bands and gaps from counts.
* `flipEnd_levels`: the bands of the four triangles of every flip.
-/

open Finset
open DefectTQFT.SurgeryHQFT.BendTransfer (InBand)

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Stages

open Model (slitDir)

/-! ### Six corners -/

/-- The corners of a triangle, twice. -/
def twice (t : Fin 3 → Local) : Fin 6 → Local :=
  ![t 0, t 1, t 2, t 0, t 1, t 2]

/-- The ends of the left and the right slot, thrice. -/
def slotEnds : Bool → Fin 6 → Local
  | false => ![.a, .b, .a, .b, .a, .b]
  | true => ![.c, .e, .c, .e, .c, .e]

/-- The corners that stand for what is beyond the window in a band, to the left or to the
right. -/
def beyond (right : Bool) (ℓ : ℤ) : Fin 6 → Local :=
  let u : Local := if right then .q else .p
  let v : Local := if ℓ < 0 then .bot else if 0 < ℓ then .top else u
  ![v, u, u, v, u, u]

/-- How often a corner is among six. -/
def countOf (w : Fin 6 → Local) (u : Local) : ℤ :=
  ∑ j, if w j = u then 1 else 0

/-- **The band of six corners.** -/
def levelOf (w : Fin 6 → Local) : ℤ :=
  (countOf w .top - countOf w .bot) / 2

/-- The six corners lie in a band: two or none of them at the bottom or at the top. -/
def IsBanded (w : Fin 6 → Local) : Prop :=
  (countOf w .top = 0 ∧ countOf w .bot = 0) ∨ (countOf w .top = 2 ∧ countOf w .bot = 0) ∨
    (countOf w .top = 0 ∧ countOf w .bot = 2)

instance (w : Fin 6 → Local) : Decidable (IsBanded w) := by unfold IsBanded; infer_instance

theorem abs_levelOf {w : Fin 6 → Local} (h : IsBanded w) : |levelOf w| ≤ 1 := by
  rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;> simp [levelOf, e, e']

/-- The least and the greatest abscissa of an end of a slit, in thousandths from the middle, when
the slit from the left is left or, for `back`, right of it. -/
def endRange : Bool → Local → ℤ × ℤ
  | false, .a => (-405, -399)
  | false, .b => (-306, -300)
  | false, .c => (300, 306)
  | false, .e => (399, 405)
  | true, .a => (300, 306)
  | true, .b => (399, 405)
  | true, .c => (-405, -399)
  | true, .e => (-306, -300)
  | _, _ => (0, 0)

/-- A lower bound for the share of a corner in the difference of two sums of abscissae. -/
def gapPart (back : Bool) (u : Local) (c : ℤ) : ℤ :=
  match u with
  | .p => c * -1350
  | .q => c * 1350
  | .bot => 0
  | .top => 0
  | u => if 0 ≤ c then c * (endRange back u).1 else c * (endRange back u).2

/-- Six corners are clearly left of six others. -/
def HasGap (back : Bool) (w w' : Fin 6 → Local) : Prop :=
  countOf w .bot + countOf w .top = countOf w' .bot + countOf w' .top ∧
    countOf w' .p ≤ countOf w .p ∧ countOf w .q ≤ countOf w' .q ∧
      750 ≤ ∑ u, gapPart back u (countOf w' u - countOf w u)

instance (back : Bool) (w w' : Fin 6 → Local) : Decidable (HasGap back w w') := by
  unfold HasGap; infer_instance

namespace Corners

variable (F : Corners) {ζ : ℂ}

/-- The mean of six corners. -/
def mean (ζ : ℂ) (w : Fin 6 → Local) : ℂ :=
  (1 / 6 : ℝ) • ∑ j, F.place ζ (w j)

theorem mean_twice (ζ : ℂ) (t : Fin 3 → Local) :
    F.mean ζ (twice t) = (1 / 3 : ℝ) • ∑ l, F.place ζ (t l) := by
  simp [mean, twice, Fin.sum_univ_succ, Complex.real_smul]
  ring

theorem mean_slotEnds (ζ : ℂ) (r : Bool) :
    F.mean ζ (slotEnds r) = (bif r then (1 / 2 : ℝ) else -(1 / 2)) • ζ := by
  cases r <;> simp [mean, slotEnds, place, Fin.sum_univ_succ, Complex.real_smul] <;> ring

/-- A sum over six corners as a sum over the corners with their counts. -/
theorem sum_eq_countOf (f : Local → ℝ) (w : Fin 6 → Local) :
    ∑ j, f (w j) = ∑ u, (countOf w u : ℝ) * f u := by
  simp only [countOf, Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero, sum_mul, ite_mul,
    one_mul, zero_mul]
  rw [sum_comm]
  simp

/-- The corners between the bottom and the top are near the line of the slots. -/
theorem place_band {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1) {u : Local} (hb : u ≠ .bot) (ht : u ≠ .top) :
    |(F.place ζ u).im| ≤ 1 ∧ |(F.place ζ u).re - F.axisAt| ≤ F.high / 200 := by
  refine ⟨?_, (F.place_mem hζ hb ht).2⟩
  have hy := abs_le.1 ((Complex.abs_im_le_norm ζ).trans hζ)
  have hli := abs_le.1 F.left_im
  have hri := abs_le.1 F.right_im
  cases u <;> first | contradiction | (simp [place, slitDir, abs_le]; constructor <;> linarith)

/-- **Six banded corners have their mean in their band.** -/
theorem inBand_mean (hζ : ‖ζ‖ ≤ 1) {w : Fin 6 → Local} (hw : IsBanded w) :
    InBand F.axisAt F.high (levelOf w) (F.mean ζ w) := by
  classical
  have hH := F.high_ge
  -- heights and abscissae from the apices
  have key : ∀ u, |(F.place ζ u).im - F.high *
      ((if u = .top then 1 else 0) - if u = .bot then 1 else 0)| ≤
        1 - ((if u = .top then 1 else 0) + if u = .bot then 1 else 0) ∧
      |(F.place ζ u).re - F.axisAt| ≤ F.high / 200 := by
    intro u
    by_cases hb : u = .bot
    · subst hb; simp [place]; linarith
    by_cases ht : u = .top
    · subst ht; simp [place]; linarith
    simpa [hb, ht] using F.place_band hζ hb ht
  have hre : (F.mean ζ w).re = 1 / 6 * ∑ j, (F.place ζ (w j)).re := by
    simp [mean, Complex.re_sum]
  have him : (F.mean ζ w).im = 1 / 6 * ∑ j, (F.place ζ (w j)).im := by
    simp [mean, Complex.im_sum]
  set τ : Local → ℝ := fun u => if u = .top then 1 else 0 with hτ
  set β : Local → ℝ := fun u => if u = .bot then 1 else 0 with hβ
  have htop : ∑ j, τ (w j) = (countOf w .top : ℝ) := (sum_eq_countOf τ w).trans (by simp [hτ])
  have hbot : ∑ j, β (w j) = (countOf w .bot : ℝ) := (sum_eq_countOf β w).trans (by simp [hβ])
  refine ⟨?_, ?_⟩
  · rw [hre, abs_le]
    have h₁ := sum_le_sum fun j (_ : j ∈ univ) => (abs_le.1 (key (w j)).2).2
    have h₂ := sum_le_sum fun j (_ : j ∈ univ) => (abs_le.1 (key (w j)).2).1
    simp [sum_sub_distrib] at h₁ h₂
    constructor <;> linarith
  · rw [him, abs_le]
    have h₁ : ∑ j, ((F.place ζ (w j)).im - F.high * (τ (w j) - β (w j))) ≤
        ∑ j, (1 - (τ (w j) + β (w j))) :=
      sum_le_sum fun j _ => (abs_le.1 (key (w j)).1).2
    have h₂ : ∑ j, -(1 - (τ (w j) + β (w j))) ≤
        ∑ j, ((F.place ζ (w j)).im - F.high * (τ (w j) - β (w j))) :=
      sum_le_sum fun j _ => (abs_le.1 (key (w j)).1).1
    simp only [sum_sub_distrib, sum_add_distrib, sum_neg_distrib, ← mul_sum, htop, hbot,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h₁ h₂
    rcases hw with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ <;>
      simp [levelOf, e, e'] at h₁ h₂ ⊢ <;> constructor <;> linarith

/-- The slit from the left stands diagonally, left of the middle or, for `back`, right of it. -/
def Diagonal (back : Bool) (ζ : ℂ) : Prop :=
  ‖ζ‖ ≤ 1 ∧ (bif back then -ζ.re else ζ.re) ∈ Set.Icc (7 / 10 : ℝ) (71 / 100)

/-- **A gap of counts is a gap of abscissae.** -/
theorem gap_re {back : Bool} (hζ : Diagonal back ζ) {w w' : Fin 6 → Local}
    (h : HasGap back w w') : (F.mean ζ w).re + 1 / 8 ≤ (F.mean ζ w').re := by
  obtain ⟨hn, hp, hq, hsum⟩ := h
  obtain ⟨-, hlo, hhi⟩ := hζ
  set c : Local → ℤ := fun u => countOf w' u - countOf w u with hc
  have hdiff : 6 * ((F.mean ζ w').re - (F.mean ζ w).re) =
      ∑ u, (c u : ℝ) * (F.place ζ u).re := by
    simp only [mean, Complex.smul_re, Complex.re_sum, smul_eq_mul, hc, Int.cast_sub, sub_mul,
      sum_sub_distrib, ← sum_eq_countOf]
    ring
  have haxis : (c .bot : ℝ) * F.axisAt + (c .top : ℝ) * F.axisAt = 0 := by
    rw [← add_mul, ← Int.cast_add, show c .bot + c .top = 0 by simp only [hc]; omega]
    simp
  have hslit : ∀ u, u = Local.a ∨ u = .b ∨ u = .c ∨ u = .e →
      ((endRange back u).1 : ℝ) ≤ 1000 * (F.place ζ u).re ∧
        1000 * (F.place ζ u).re ≤ ((endRange back u).2 : ℝ) := by
    intro u hu
    cases back <;> simp only [cond_false, cond_true] at hlo hhi <;>
      rcases hu with rfl | rfl | rfl | rfl <;>
        simp [endRange, place, slitDir] <;> constructor <;> linarith
  have hend : ∀ u, u = Local.a ∨ u = .b ∨ u = .c ∨ u = .e →
      ((if 0 ≤ c u then c u * (endRange back u).1 else c u * (endRange back u).2 : ℤ) : ℝ) ≤
        1000 * ((c u : ℝ) * (F.place ζ u).re) := by
    intro u hu
    obtain ⟨h₁, h₂⟩ := hslit u hu
    split_ifs with hs <;> push_cast
    · nlinarith [show (0 : ℝ) ≤ c u by exact_mod_cast hs]
    · nlinarith [show (c u : ℝ) ≤ 0 by exact_mod_cast (le_of_not_ge hs)]
  have hp' : (c .p : ℝ) * (-(27 / 20)) ≤ c .p * (F.place ζ .p).re :=
    mul_le_mul_of_nonpos_left F.left_re (by exact_mod_cast (by simp only [hc]; omega : c .p ≤ 0))
  have hq' : (c .q : ℝ) * (27 / 20) ≤ c .q * (F.place ζ .q).re :=
    mul_le_mul_of_nonneg_left F.right_re (by exact_mod_cast (by simp only [hc]; omega : 0 ≤ c .q))
  have hall : ∀ f : Local → ℝ, ∑ u, f u =
      f .bot + (f .top + (f .a + (f .b + (f .c + (f .e + (f .p + f .q)))))) := fun f => by
    rw [show (univ : Finset Local) = {.bot, .top, .a, .b, .c, .e, .p, .q} from rfl]
    simp
  have hs : (750 : ℝ) ≤ ((∑ u, gapPart back u (c u) : ℤ) : ℝ) := by exact_mod_cast hsum
  rw [Int.cast_sum, hall] at hs
  simp only [gapPart, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_zero] at hs
  rw [hall] at hdiff
  have := hend .a (Or.inl rfl)
  have := hend .b (Or.inr (Or.inl rfl))
  have := hend .c (Or.inr (Or.inr (Or.inl rfl)))
  have := hend .e (Or.inr (Or.inr (Or.inr rfl)))
  have ebot : (F.place ζ .bot).re = F.axisAt := rfl
  have etop : (F.place ζ .top).re = F.axisAt := rfl
  rw [ebot, etop] at hdiff
  linarith

end Corners

/-! ### The flips of a crossing -/

/-- The flip `k` of a crossing. -/
def windowFlip (b : Bool) (k : Fin 9) : Flip Local 10 :=
  (windowFlips b)[k.val]'(by rw [length_windowFlips]; exact k.isLt)

/-- Whether the slit from the left is right of the middle at the flip `k`. -/
def isBack (b : Bool) (k : Fin 9) : Bool :=
  decide ((bif b then 5 else 4) ≤ k.val)

/-- **The four triangles of a flip**, before it or, for `true`, after it. -/
def flipEnd (b : Bool) (k : Fin 9) (e : Bool × Bool) : Fin 6 → Local :=
  twice (bif e.1 then (windowFlip b k).upper e.2 else (windowFlip b k).lower e.2).1

/-- The band of a triangle of a flip. -/
def endLevel (b : Bool) (k : Fin 9) (e : Bool × Bool) : ℤ :=
  levelOf (flipEnd b k e)

/-- **The one of four triangles in another band than all the others.** -/
def oddOf (lev : Bool × Bool → ℤ) : Option (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)].find? fun e =>
    decide (∀ e', e' ≠ e → lev e' ≠ lev e)

/-- **The weights of a bend to four triangles in given bands**: next to none on the one alone in
its band, its mate having the rest of one half and each of the other two a quarter. -/
def classWeight (lev : Bool × Bool → ℤ) (ε : ℝ) (e : Bool × Bool) : ℝ :=
  match oddOf lev with
  | some o => if e = o then ε else if e = (o.1, !o.2) then 1 / 2 - ε else 1 / 4
  | none => 1 / 4

theorem classWeight_nonneg (lev : Bool × Bool → ℤ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (e : Bool × Bool) : 0 ≤ classWeight lev ε e := by
  unfold classWeight
  split
  · split_ifs <;> linarith
  · norm_num

theorem classWeight_le (lev : Bool × Bool → ℤ) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (e : Bool × Bool) : classWeight lev ε e ≤ 1 / 2 := by
  unfold classWeight
  split
  · split_ifs <;> linarith
  · norm_num

theorem sum_classWeight (lev : Bool × Bool → ℤ) (ε : ℝ) : ∑ e, classWeight lev ε e = 1 := by
  unfold classWeight
  rcases oddOf lev with _ | ⟨o₁, o₂⟩
  · simp
  · cases o₁ <;> cases o₂ <;> simp [Fintype.sum_prod_type] <;> ring

/-- **The triangle that changes its band.** -/
def oddEnd (b : Bool) (k : Fin 9) : Option (Bool × Bool) :=
  oddOf (endLevel b k)

/-- The band of the others. -/
def homeLevel (b : Bool) (k : Fin 9) : ℤ :=
  match oddEnd b k with
  | some o => endLevel b k (o.1, !o.2)
  | none => endLevel b k (false, false)

/-- **The weights of the bend** at a flip of a crossing. -/
def bendWeight (b : Bool) (k : Fin 9) (ε : ℝ) (e : Bool × Bool) : ℝ :=
  classWeight (endLevel b k) ε e

theorem bendWeight_nonneg (b : Bool) (k : Fin 9) {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    (e : Bool × Bool) : 0 ≤ bendWeight b k ε e :=
  classWeight_nonneg _ hε hε' e

theorem sum_bendWeight (b : Bool) (k : Fin 9) (ε : ℝ) : ∑ e, bendWeight b k ε e = 1 :=
  sum_classWeight _ ε

/-- **All triangles of a flip but the odd one share a band**, and that is in the next one. -/
theorem flipEnd_levels : ∀ (b : Bool) (k : Fin 9) (e : Bool × Bool), IsBanded (flipEnd b k e) ∧
    (oddEnd b k ≠ some e → endLevel b k e = homeLevel b k) ∧
      (oddEnd b k = some e → |endLevel b k e - homeLevel b k| = 1) := by
  decide +kernel

/-- The weight outside the band of the bend. -/
theorem sum_bendWeight_away (b : Bool) (k : Fin 9) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ e ∈ univ.filter (fun e => endLevel b k e ≠ homeLevel b k), bendWeight b k ε e ≤ ε := by
  rcases ho : oddEnd b k with _ | o
  · rw [filter_false_of_mem fun e _ => not_not.2 ((flipEnd_levels b k e).2.1 (by simp [ho]))]
    simpa using hε
  · calc _ ≤ ∑ e ∈ ({o} : Finset (Bool × Bool)), bendWeight b k ε e := by
          refine sum_le_sum_of_subset_of_nonneg (fun e he => mem_singleton.2 ?_) fun e he _ => ?_
          · by_contra hne
            exact (mem_filter.1 he).2 ((flipEnd_levels b k e).2.1 (by simp [ho, Ne.symm hne]))
          · simp [bendWeight, classWeight, show oddOf (endLevel b k) = some o from ho,
              mem_singleton.1 he, hε]
      _ = ε := by simp [bendWeight, classWeight, show oddOf (endLevel b k) = some o from ho]

end DefectTQFT.SurgeryHQFT.OpenBook.Stages

end
