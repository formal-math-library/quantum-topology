/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Radial
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Turned

/-!
# The star of a coupon segment in the straight model

In the straight model at rest the segment of a coupon is bounded on each side by a line from the
bottom to the top, broken at the middle of the side across the gap.  Seen from the middle of the
slots it is the unit of a size, made of one form for each broken line and the six sides of the
hexagon.  The rectangle of the coupon lies strictly inside, and the discs about its slots within a
core of that rectangle.

## Main definitions

* `FieldTheoryResults.PinchCollar.gapPoint`: where the side of a gap is broken.
* `FieldTheoryResults.PinchCollar.Segment`: neighbouring slots.
* `FieldTheoryResults.PinchCollar.Segment.gauge`, `rect`: the sizes of the segment and of its rectangle.

## Main results

* `FieldTheoryResults.PinchCollar.Segment.gauge_lt_rect`: the rectangle is strictly inside.
* `FieldTheoryResults.PinchCollar.Segment.rect_le_core`: the discs of its slots are in the core.
* `FieldTheoryResults.PinchCollar.Segment.one_lt_gauge_of_slot`: the other discs are outside.
-/

open Set
open DefectTQFT.SurgeryHQFT.OpenBook.Model (IsSize Vertex position rimForm rectSize hexSize mid
  halfWide peak slitDir rimForm_smul rimForm_le_hexSize exists_rimForm_eq isSize_hexSize
  size_lt_rectSize)
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (gapLeft gapRight gapLeft_cases gapRight_cases)

noncomputable section

namespace FieldTheoryResults.PinchCollar

variable {n : ℕ}

/-- The middle of the side across a gap at rest. -/
def gapPoint (g : Fin (n + 1)) : ℂ :=
  (1 / 2 : ℝ) • (position (fun k : Fin n => (k.val : ℂ)) (gapLeft g) +
    position (fun k : Fin n => (k.val : ℂ)) (gapRight g))

/-- Between two slots the side is broken half way on the line of the slots. -/
theorem gapPoint_of_inner {g : Fin (n + 1)} (h₀ : 0 < g.val) (h₁ : g.val < n) :
    gapPoint g = ((g.val : ℝ) - 1 / 2 : ℝ) := by
  rcases gapLeft_cases g with ⟨e, -⟩ | ⟨i, hi, e⟩
  · simp [e] at h₀
  rcases gapRight_cases g with ⟨e', -⟩ | ⟨j, hj, e'⟩
  · simp [e'] at h₁
  have hi' : (g.val : ℝ) = i.val + 1 := by rw [hi]; simp
  have hj' : (g.val : ℝ) = j.val := by rw [hj]; simp
  apply Complex.ext <;> simp [gapPoint, e, e', position] <;> linarith

/-- **The break stays near the gap**: half a slot from it or beyond at the two ends. -/
theorem gapPoint_spec (g : Fin (n + 1)) :
    |(gapPoint g).im| ≤ 1 / 2 ∧
      (g.val < n → (gapPoint g).re ≤ (g.val : ℝ) - 1 / 2 ∧ (g.val : ℝ) - 3 / 2 ≤ (gapPoint g).re) ∧
      (0 < g.val → (g.val : ℝ) - 1 / 2 ≤ (gapPoint g).re ∧ (gapPoint g).re ≤ (g.val : ℝ) + 1 / 2) :=
    by
  rcases Nat.eq_zero_or_pos g.val with h₀ | h₀
  · rcases gapLeft_cases g with ⟨-, e⟩ | ⟨i, hi, -⟩
    swap
    · rw [hi] at h₀
      simp at h₀
    refine ⟨?_, fun hn => ?_, fun h => absurd h₀ h.ne'⟩
    · rcases gapRight_cases g with ⟨-, e'⟩ | ⟨j, -, e'⟩ <;>
        simp [gapPoint, e, e', position, slitDir] <;> rw [abs_le] <;> constructor <;> linarith
    · rcases gapRight_cases g with ⟨e', -⟩ | ⟨j, hj, e'⟩
      · simp [e'] at hn
      have hj' : (j.val : ℝ) = 0 := by
        rw [hj] at h₀
        simpa using h₀
      simp [gapPoint, e, e', position, slitDir, mid, halfWide, h₀, hj']
      constructor <;> linarith
  rcases lt_or_ge g.val n with h₁ | h₁
  · rw [gapPoint_of_inner h₀ h₁]
    simp only [Complex.ofReal_re, Complex.ofReal_im, abs_zero]
    exact ⟨by norm_num, fun _ => ⟨le_rfl, by linarith⟩, fun _ => ⟨le_rfl, by linarith⟩⟩
  have hn : g.val = n := by omega
  rcases gapRight_cases g with ⟨-, e'⟩ | ⟨j, hj, -⟩
  swap
  · rw [hj] at hn
    simp at hn
    omega
  rcases gapLeft_cases g with ⟨e, -⟩ | ⟨i, hi, e⟩
  · simp [e] at h₀
  have hi' : (g.val : ℝ) = i.val + 1 := by rw [hi]; simp
  have hn' : (g.val : ℝ) = n := by rw [hn]
  refine ⟨?_, fun h => absurd hn h.ne, fun _ => ?_⟩
  · simp [gapPoint, e, e', position, slitDir]
    rw [abs_le]
    constructor <;> linarith
  · simp [gapPoint, e, e', position, slitDir, mid, halfWide]
    constructor <;> linarith

/-- The form of the broken line through `X` from the points below and above at the abscissa `M`
and the heights `∓ P`, all seen from a centre: one on the line. -/
def sideForm (X : ℂ) (M P : ℝ) (v : ℂ) : ℝ :=
  v.re / X.re + (1 - M / X.re) *
    (max (v.im - X.im / X.re * v.re) 0 / (P - X.im / X.re * M) +
      max (-(v.im - X.im / X.re * v.re)) 0 / (P + X.im / X.re * M))

/-- It is positively homogeneous. -/
theorem sideForm_smul (X : ℂ) (M P : ℝ) {t : ℝ} (ht : 0 ≤ t) (v : ℂ) :
    sideForm X M P (t • v) = t * sideForm X M P v := by
  simp only [sideForm, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [show t * v.im - X.im / X.re * (t * v.re) = t * (v.im - X.im / X.re * v.re) by ring,
    show -(t * (v.im - X.im / X.re * v.re)) = t * -(v.im - X.im / X.re * v.re) by ring,
    show max (t * (v.im - X.im / X.re * v.re)) 0 = t * max (v.im - X.im / X.re * v.re) 0 by
      rw [mul_max_of_nonneg _ _ ht, mul_zero],
    show max (t * -(v.im - X.im / X.re * v.re)) 0 = t * max (-(v.im - X.im / X.re * v.re)) 0 by
      rw [mul_max_of_nonneg _ _ ht, mul_zero]]
  ring

/-- It is continuous. -/
theorem continuous_sideForm (X : ℂ) (M P : ℝ) : Continuous (sideForm X M P) := by
  unfold sideForm
  fun_prop

/-- Forms of the sides of the hexagon add. -/
theorem rimForm_add (n : ℕ) (i : Fin 6) (u v : ℂ) :
    rimForm n i (u + v) = rimForm n i u + rimForm n i v := by
  fin_cases i <;> simp [rimForm] <;> ring

/-- Neighbouring slots, at least one. -/
structure Segment (n : ℕ) where
  /-- The first slot. -/
  first : ℕ
  /-- The number of slots. -/
  size : ℕ
  /-- There is a slot. -/
  size_pos : 0 < size
  /-- The slots are on the page. -/
  first_add_le : first + size ≤ n

namespace Segment

variable (s : Segment n)

/-- The gap before the segment. -/
def leftGap : Fin (n + 1) :=
  ⟨s.first, by have := s.first_add_le; omega⟩

/-- The gap after the segment. -/
def rightGap : Fin (n + 1) :=
  ⟨s.first + s.size, by have := s.first_add_le; omega⟩

/-- The middle of the slots. -/
def centre : ℝ :=
  s.first + ((s.size : ℝ) - 1) / 2

/-- The form of the broken line through a point, seen from the middle of the slots. -/
def lineForm (g : Fin (n + 1)) (v : ℂ) : ℝ :=
  sideForm (gapPoint g - s.centre) (mid n - s.centre) (peak n) v

/-- The form of a side of the hexagon, one on it, seen from the middle of the slots. -/
def boxForm (i : Fin 6) (v : ℂ) : ℝ :=
  rimForm n i v / (1 - rimForm n i ((s.centre : ℂ) - mid n))

/-- The size of the segment. -/
def gauge (v : ℂ) : ℝ :=
  max (max (s.lineForm s.leftGap v) (s.lineForm s.rightGap v))
    (Finset.univ.sup' Finset.univ_nonempty fun i => s.boxForm i v)

/-- The size of the rectangle of the coupon on the segment. -/
def rect (v : ℂ) : ℝ :=
  max (|v.re| / ((s.size : ℝ) / 2 - 1 / 8)) (|v.im| / (1 / 8))

/-- The part of the rectangle that stands still. -/
def core : ℝ :=
  max (4 / 5) (((s.size : ℝ) / 2 - 2 / 5) / ((s.size : ℝ) / 2 - 1 / 8))

/-- The segment has at least one slot. -/
theorem one_le_size : (1 : ℝ) ≤ s.size := by
  exact_mod_cast s.size_pos

/-- The segment fits on the page. -/
theorem add_le : (s.first : ℝ) + s.size ≤ n := by
  exact_mod_cast s.first_add_le

/-- The core is proper. -/
theorem core_mem : 0 < s.core ∧ s.core < 1 := by
  have := s.one_le_size
  refine ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- The rectangle has a size. -/
theorem isSize_rect : IsSize s.rect where
  continuous := by unfold rect; fun_prop
  smul t ht v := by
    simp only [rect, Complex.smul_re, Complex.smul_im, smul_eq_mul, abs_mul, abs_of_nonneg ht,
      mul_max_of_nonneg _ _ ht, mul_div_assoc]
  pos v hv := by
    have := s.one_le_size
    rcases ne_or_eq v.re 0 with h | h
    · exact lt_max_of_lt_left (div_pos (abs_pos.2 h) (by linarith))
    · exact lt_max_of_lt_right
        (div_pos (abs_pos.2 fun h' => hv (Complex.ext h h')) (by norm_num))

/-- Points near the rectangle are in the rectangle where the straightening stands still. -/
theorem rectSize_le {v : ℂ} (h₁ : |v.re| ≤ (s.size : ℝ) / 2) (h₂ : |v.im| ≤ 3 / 4) :
    rectSize n ((s.centre : ℂ) + v - mid n) ≤ 1 := by
  have := s.add_le
  have : (0 : ℝ) ≤ s.first := Nat.cast_nonneg _
  obtain ⟨a, b⟩ := abs_le.1 h₁
  refine max_le ?_ ?_ <;> rw [div_le_one (by positivity)] <;>
    simp [centre, mid]
  · rw [abs_le]
    constructor <;> linarith
  · exact h₂

/-- Near the rectangle is inside the hexagon. -/
theorem rimForm_lt_one {v : ℂ} (h₁ : |v.re| ≤ (s.size : ℝ) / 2) (h₂ : |v.im| ≤ 3 / 4) (i : Fin 6) :
    rimForm n i ((s.centre : ℂ) + v - mid n) < 1 := by
  rcases eq_or_ne ((s.centre : ℂ) + v - mid n) 0 with e | e
  · rw [e, show (0 : ℂ) = (0 : ℝ) • (0 : ℂ) from (zero_smul _ _).symm, rimForm_smul, zero_mul]
    exact one_pos
  · exact ((rimForm_le_hexSize n i _).trans_lt (size_lt_rectSize n e).1).trans_le
      (s.rectSize_le h₁ h₂)

/-- The middle of the slots is inside the hexagon. -/
theorem boxDenom_pos (i : Fin 6) : 0 < 1 - rimForm n i ((s.centre : ℂ) - mid n) := by
  have := s.rimForm_lt_one (v := 0) (by simp; positivity) (by norm_num) i
  rw [add_zero] at this
  linarith

/-- Inside the hexagon by the form of each side. -/
theorem boxForm_lt_one_iff (i : Fin 6) (v : ℂ) :
    (s.boxForm i v ≤ 1 ↔ rimForm n i ((s.centre : ℂ) + v - mid n) ≤ 1) ∧
      (s.boxForm i v < 1 ↔ rimForm n i ((s.centre : ℂ) + v - mid n) < 1) := by
  rw [boxForm, div_le_one (s.boxDenom_pos i), div_lt_one (s.boxDenom_pos i),
    show (s.centre : ℂ) + v - mid n = ((s.centre : ℂ) - mid n) + v by ring, rimForm_add]
  constructor <;> constructor <;> intro <;> linarith

/-- **The unit of the segment is inside the hexagon**, its interior inside that. -/
theorem hexSize_le_one {v : ℂ} : (s.gauge v ≤ 1 → hexSize n ((s.centre : ℂ) + v - mid n) ≤ 1) ∧
    (s.gauge v < 1 → hexSize n ((s.centre : ℂ) + v - mid n) < 1) := by
  obtain ⟨i, hi⟩ := exists_rimForm_eq n ((s.centre : ℂ) + v - mid n)
  have hle : s.boxForm i v ≤ s.gauge v :=
    le_max_of_le_right (Finset.le_sup' (fun i => s.boxForm i v) (Finset.mem_univ i))
  rw [← hi]
  exact ⟨fun h => (s.boxForm_lt_one_iff i v).1.1 (hle.trans h),
    fun h => (s.boxForm_lt_one_iff i v).2.1 (hle.trans_lt h)⟩

/-- A positive shrinking towards the middle of the slots goes inside the hexagon. -/
theorem hexSize_smul_lt_one {v : ℂ} (hv : s.gauge v ≤ 1) {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t < 1) :
    hexSize n ((s.centre : ℂ) + t • v - mid n) < 1 := by
  obtain ⟨i, hi⟩ := exists_rimForm_eq n ((s.centre : ℂ) + t • v - mid n)
  rw [← hi, ← (s.boxForm_lt_one_iff i (t • v)).2, boxForm, rimForm_smul, mul_div_assoc]
  have hle : s.boxForm i v ≤ 1 :=
    (le_max_of_le_right (Finset.le_sup' (fun i => s.boxForm i v) (Finset.mem_univ i))).trans hv
  rw [boxForm] at hle
  nlinarith [mul_le_mul_of_nonneg_left hle h₀]

/-- The segment has a size. -/
theorem isSize_gauge : IsSize s.gauge where
  continuous := by
    refine ((continuous_sideForm _ _ _).max (continuous_sideForm _ _ _)).max
      (Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_)
    have : Continuous fun u => rimForm n i u := by fin_cases i <;> simp [rimForm] <;> fun_prop
    exact this.div_const _
  smul t ht v := by
    have e : ∀ i, s.boxForm i (t • v) = t * s.boxForm i v := fun i => by
      rw [boxForm, boxForm, rimForm_smul, mul_div_assoc]
    simp only [gauge, lineForm, sideForm_smul _ _ _ ht, e, mul_max_of_nonneg _ _ ht,
      Finset.mul₀_sup' ht]
  pos v hv := by
    obtain ⟨i, hi⟩ := exists_rimForm_eq n v
    refine lt_of_lt_of_le ?_ (le_max_of_le_right
      (Finset.le_sup' (fun i => s.boxForm i v) (Finset.mem_univ i)))
    rw [boxForm, hi]
    exact div_pos ((isSize_hexSize n).pos v hv) (s.boxDenom_pos i)

/-- The bounds on the breaks of the sides of the segment, seen from the middle of its slots. -/
theorem lineBounds (g : Fin (n + 1)) (hg : g = s.leftGap ∨ g = s.rightGap) :
    (s.size : ℝ) / 2 ≤ |(gapPoint g - s.centre).re| ∧
      |(gapPoint g - s.centre).im / (gapPoint g - s.centre).re| ≤ 1 / s.size ∧
      |(1 - (mid n - s.centre) / (gapPoint g - s.centre).re)| * s.size ≤ 2 * (n + 1) ∧
      999 * ((n : ℝ) + 1) ≤ peak n -
        |(gapPoint g - s.centre).im / (gapPoint g - s.centre).re * (mid n - s.centre)| := by
  have hr := s.one_le_size
  have hn := s.add_le
  have hp : (0 : ℝ) ≤ s.first := Nat.cast_nonneg _
  obtain ⟨hh, hlo, hhi⟩ := gapPoint_spec g
  have ha : (s.size : ℝ) / 2 ≤ |(gapPoint g - s.centre).re| := by
    rcases hg with rfl | rfl
    · have := (hlo (by have := s.first_add_le; have := s.size_pos; simp [leftGap]; omega)).1
      refine le_trans ?_ (neg_le_abs _)
      simp [leftGap, centre] at this ⊢
      linarith
    · have := (hhi (by have := s.size_pos; simp [rightGap]; omega)).1
      refine le_trans ?_ (le_abs_self _)
      simp [rightGap, centre] at this ⊢
      linarith
  have ha0 : 0 < |(gapPoint g - s.centre).re| := lt_of_lt_of_le (by linarith) ha
  have hs : |(gapPoint g - s.centre).im / (gapPoint g - s.centre).re| ≤ 1 / s.size := by
    rw [abs_div, div_le_div_iff₀ ha0 (by linarith), Complex.sub_im, Complex.ofReal_im, sub_zero]
    nlinarith
  have hM : |mid n - s.centre| ≤ (n : ℝ) / 2 := by
    simp only [mid, centre]
    rw [abs_le]
    constructor <;> linarith
  refine ⟨ha, hs, ?_, ?_⟩
  · have h1 := abs_sub (1 : ℝ) ((mid n - s.centre) / (gapPoint g - s.centre).re)
    rw [abs_one, abs_div] at h1
    have h2 : |mid n - s.centre| / |(gapPoint g - s.centre).re| * s.size ≤ n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ ha0]
      nlinarith
    nlinarith
  · rw [abs_mul]
    have h1 : |(gapPoint g - s.centre).im / (gapPoint g - s.centre).re| ≤ 1 :=
      hs.trans ((div_le_one (by linarith)).2 hr)
    have := mul_le_mul h1 hM (abs_nonneg _) zero_le_one
    simp only [peak]
    nlinarith

/-- The part of a line form beside the one along the slots is small. -/
theorem abs_lineForm_sub (g : Fin (n + 1)) (hg : g = s.leftGap ∨ g = s.rightGap) (v : ℂ) :
    |s.lineForm g v - v.re / (gapPoint g - s.centre).re| ≤
      |v.im - (gapPoint g - s.centre).im / (gapPoint g - s.centre).re * v.re| *
        (2 / (999 * s.size)) := by
  obtain ⟨-, -, hk, hd⟩ := s.lineBounds g hg
  have hr := s.one_le_size
  rw [lineForm, sideForm, add_sub_cancel_left, abs_mul]
  set e := v.im - (gapPoint g - s.centre).im / (gapPoint g - s.centre).re * v.re
  set x := (gapPoint g - s.centre).im / (gapPoint g - s.centre).re * (mid n - s.centre)
  have hn : (0 : ℝ) < 999 * ((n : ℝ) + 1) := by positivity
  have hle : |max e 0 / (peak n - x) + max (-e) 0 / (peak n + x)| ≤
      |e| / (999 * ((n : ℝ) + 1)) := by
    have := le_abs_self x
    have := neg_abs_le x
    rcases le_total 0 e with he | he
    · rw [max_eq_left he, max_eq_right (neg_nonpos.2 he), zero_div, add_zero, abs_div,
        abs_of_nonneg he, abs_of_pos (show 0 < peak n - x by linarith)]
      exact div_le_div_of_nonneg_left he hn (by linarith)
    · rw [max_eq_right he, max_eq_left (neg_nonneg.2 he), zero_div, zero_add, abs_div,
        abs_neg, abs_of_pos (show 0 < peak n + x by linarith)]
      exact div_le_div_of_nonneg_left (abs_nonneg e) hn (by linarith)
  calc _ ≤ (2 * ((n : ℝ) + 1) / s.size) * (|e| / (999 * ((n : ℝ) + 1))) :=
        mul_le_mul ((le_div_iff₀ (by linarith)).2 hk) hle (abs_nonneg _) (by positivity)
    _ = |e| * (2 / (999 * s.size)) := by field_simp

/-- **The rectangle is strictly inside the segment.** -/
theorem gauge_lt_rect {v : ℂ} (hv : v ≠ 0) : s.gauge v < s.rect v := by
  have hr := s.one_le_size
  have ht := s.isSize_rect.pos v hv
  set w := (s.rect v)⁻¹ • v with hw
  have hone : s.rect w = 1 := by
    rw [hw, s.isSize_rect.smul _ (inv_nonneg.2 ht.le), inv_mul_cancel₀ ht.ne']
  suffices h : s.gauge w < 1 by
    rw [hw, s.isSize_gauge.smul _ (inv_nonneg.2 ht.le), inv_mul_lt_iff₀ ht, mul_one] at h
    exact h
  obtain ⟨hx, hy⟩ := max_le_iff.1 hone.le
  rw [div_le_one (by linarith)] at hx
  rw [div_le_one (by norm_num)] at hy
  suffices key : ∀ g, g = s.leftGap ∨ g = s.rightGap → s.lineForm g w < 1 from
    max_lt (max_lt (key _ (Or.inl rfl)) (key _ (Or.inr rfl))) ((Finset.sup'_lt_iff _).2 fun i _ =>
      (s.boxForm_lt_one_iff i w).2.2 (s.rimForm_lt_one (by linarith) (by linarith) i))
  intro g hg
  obtain ⟨ha, hsl, -, -⟩ := s.lineBounds g hg
  have h1 := (abs_le.1 (s.abs_lineForm_sub g hg w)).2
  set a := (gapPoint g - s.centre).re
  set σ := (gapPoint g - s.centre).im / a
  have h2 : w.re / a ≤ 1 - 1 / (4 * s.size) := by
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    refine (div_le_div₀ (by linarith) hx (by linarith) ha).trans (le_of_eq ?_)
    field_simp
    ring
  have h3 : |w.im - σ * w.re| ≤ 5 / 8 := by
    have h3' : |σ| * |w.re| ≤ 1 / s.size * ((s.size : ℝ) / 2) :=
      mul_le_mul hsl (by linarith) (abs_nonneg _) (by positivity)
    rw [show (1 : ℝ) / s.size * ((s.size : ℝ) / 2) = 1 / 2 by field_simp] at h3'
    have := abs_sub w.im (σ * w.re)
    rw [abs_mul] at this
    linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 / (999 * s.size) by positivity)
  have h5 : 5 / 8 * (2 / (999 * (s.size : ℝ))) < 1 / (4 * s.size) := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- **The discs of radius `1 / 10` about the slots of the segment are in the core.** -/
theorem rect_le_core {k : ℕ} (h₀ : s.first ≤ k) (h₁ : k < s.first + s.size) {z : ℂ}
    (hz : ‖z - k‖ ≤ 1 / 10) : s.rect (z - s.centre) ≤ s.core := by
  have hr := s.one_le_size
  have a₀ : (s.first : ℝ) ≤ k := by exact_mod_cast h₀
  have a₁ : (k : ℝ) + 1 ≤ s.first + s.size := by exact_mod_cast h₁
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
  have him := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    sub_zero] at hre him
  refine max_le_max ?_ ?_ |>.trans (max_comm _ _).le
  · refine div_le_div_of_nonneg_right ?_ (by linarith)
    simp only [Complex.sub_re, Complex.ofReal_re, centre]
    rw [abs_le]
    constructor <;> linarith
  · rw [Complex.sub_im, Complex.ofReal_im, sub_zero, div_le_iff₀ (by norm_num)]
    linarith

/-- **The discs about the other slots are outside.** -/
theorem one_lt_gauge_of_slot {k : ℕ} (hk : k < n) (h : k < s.first ∨ s.first + s.size ≤ k) {z : ℂ}
    (hz : ‖z - k‖ ≤ 1 / 10) : 1 < s.gauge (z - s.centre) := by
  have hr := s.one_le_size
  have hre := abs_le.1 ((Complex.abs_re_le_norm _).trans hz)
  have him := (Complex.abs_im_le_norm _).trans hz
  simp only [Complex.sub_re, Complex.sub_im, Complex.natCast_re, Complex.natCast_im,
    sub_zero] at hre him
  obtain ⟨g, hg, hinner, hfar⟩ : ∃ g, (g = s.leftGap ∨ g = s.rightGap) ∧
      (0 < g.val ∧ g.val < n) ∧
        ((s.size : ℝ) / 2 + 2 / 5) / ((s.size : ℝ) / 2) ≤
          (z.re - s.centre) / (gapPoint g - s.centre).re := by
    rcases h with h | h
    · have hin : 0 < s.leftGap.val ∧ s.leftGap.val < n := by
        have := s.first_add_le; have := s.size_pos; simp [leftGap]; omega
      refine ⟨_, Or.inl rfl, hin, ?_⟩
      have hk' : (k : ℝ) + 1 ≤ s.first := by exact_mod_cast h
      rw [gapPoint_of_inner hin.1 hin.2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
        show (s.leftGap.val : ℝ) - 1 / 2 - s.centre = -((s.size : ℝ) / 2) by
          simp [leftGap, centre]; ring, div_neg, ← neg_div]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      simp only [centre]
      linarith
    · have hin : 0 < s.rightGap.val ∧ s.rightGap.val < n := by
        have := s.size_pos; simp [rightGap]; omega
      refine ⟨_, Or.inr rfl, hin, ?_⟩
      have hk' : (s.first : ℝ) + s.size ≤ k := by exact_mod_cast h
      rw [gapPoint_of_inner hin.1 hin.2, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
        show (s.rightGap.val : ℝ) - 1 / 2 - s.centre = (s.size : ℝ) / 2 by
          simp [rightGap, centre]; ring]
      refine div_le_div_of_nonneg_right ?_ (by linarith)
      simp only [centre]
      linarith
  have h1 := (abs_le.1 (s.abs_lineForm_sub g hg (z - s.centre))).1
  simp only [gapPoint_of_inner hinner.1 hinner.2, Complex.sub_im, Complex.ofReal_im, sub_zero,
    zero_div, zero_mul, Complex.sub_re, Complex.ofReal_re] at h1 hfar
  have h2 : |z.im| * (2 / (999 * (s.size : ℝ))) ≤ 1 / 10 * (2 / (999 * (s.size : ℝ))) :=
    mul_le_mul_of_nonneg_right him (by positivity)
  have h3 : 1 + 1 / 10 * (2 / (999 * (s.size : ℝ))) <
      ((s.size : ℝ) / 2 + 2 / 5) / ((s.size : ℝ) / 2) := by
    rw [lt_div_iff₀ (by linarith)]
    field_simp
    nlinarith
  have hle : s.lineForm g (z - s.centre) ≤ s.gauge (z - s.centre) := by
    rcases hg with rfl | rfl
    exacts [le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _)]
  linarith

end Segment

end FieldTheoryResults.PinchCollar

end
