/-
Loops of points of the plane along the polygons of braid words.
-/
import Canon.Lemmas.Braid.ClosedBraid.Reads
import Canon.Lemmas.Braid.ConfLoop.CarrierHolonomy
import Canon.Lemmas.Braid.ConfLoop.Conjugacy
import Canon.Lemmas.Braid.ConfLoop.HolonomyPerm

/-!
# Loops along polygons of braid words

The points `0, …, n - 1` of the plane make the letters of a word one after the other, each along
two straight segments: for a positive letter the left one of its two points goes below the axis,
for a negative letter above.  Run through smoothly with a stop at each corner inside the window from
`0` to `δ`, and repeated with the permutation of the word, this is a smooth loop of configurations.
Seen with the second coordinate reversed its holonomy is conjugate to the braid of the word.

## Main definitions

* `Braid.Polygon.turnPath`: the path of a point.
* `Braid.Polygon.feetLoop`: the loop.

## Main results

* `Braid.Polygon.contDiff_feetLoop`, `Braid.Polygon.feetLoop_injective`
* `Braid.Polygon.exists_holonomy_feetLoop`

This file contains lemmas and auxiliary definitions only.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Braid.Polygon

open BraidGroup

variable {n : ℕ}

/-- The corner of the path of a point in a letter. -/
def turnVertex (l : Fin (n - 1) × Bool) (c : Fin n) : ℂ :=
  if c.val = l.1.val then ⟨l.1.val + 2⁻¹, cond l.2 (-2⁻¹) 2⁻¹⟩
  else if c.val = l.1.val + 1 then ⟨l.1.val + 2⁻¹, cond l.2 2⁻¹ (-2⁻¹)⟩
  else c.val

/-- The share of the first segment of a letter covered at `s`. -/
def firstShare (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s)

/-- The share of the second segment of a letter covered at `s`. -/
def secondShare (s : ℝ) : ℝ :=
  Real.smoothTransition (2 * s - 1)

/-- The path of a point in a letter. -/
def turnStep (l : Fin (n - 1) × Bool) (c : Fin n) (s : ℝ) : ℂ :=
  (c.val : ℂ) + firstShare s • (turnVertex l c - c.val) +
    secondShare s • (((adjSwap n l.1 c).val : ℂ) - turnVertex l c)

/-- The path of a point along a word, a unit of time for each letter. -/
def turnPath : List (Fin (n - 1) × Bool) → Fin n → ℝ → ℂ
  | [], c, _ => (c.val : ℂ)
  | l :: w, c, t =>
    turnStep l c t + (turnPath w (adjSwap n l.1 c) (t - 1) - ((adjSwap n l.1 c).val : ℂ))

theorem turnStep_of_nonpos (l : Fin (n - 1) × Bool) (c : Fin n) {s : ℝ} (hs : s ≤ 0) :
    turnStep l c s = (c.val : ℂ) := by
  simp [turnStep, firstShare, secondShare, Real.smoothTransition.zero_of_nonpos,
    show 2 * s ≤ 0 by linarith, show 2 * s - 1 ≤ 0 by linarith]

theorem turnStep_of_one_le (l : Fin (n - 1) × Bool) (c : Fin n) {s : ℝ} (hs : 1 ≤ s) :
    turnStep l c s = ((adjSwap n l.1 c).val : ℂ) := by
  simp [turnStep, firstShare, secondShare, Real.smoothTransition.one_of_one_le,
    show 1 ≤ 2 * s by linarith, show 1 ≤ 2 * s - 1 by linarith]

/-- In the first half of a letter a point is on the first segment. -/
theorem turnStep_of_le_half (l : Fin (n - 1) × Bool) (c : Fin n) {s : ℝ} (hs : 2 * s ≤ 1) :
    turnStep l c s = (c.val : ℂ) + firstShare s • (turnVertex l c - c.val) := by
  simp [turnStep, secondShare, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 hs)]

/-- In the second half of a letter a point is on the second segment. -/
theorem turnStep_of_half_le (l : Fin (n - 1) × Bool) (c : Fin n) {s : ℝ} (hs : 1 ≤ 2 * s) :
    turnStep l c s = turnVertex l c +
      secondShare s • (((adjSwap n l.1 c).val : ℂ) - turnVertex l c) := by
  simp [turnStep, firstShare, Real.smoothTransition.one_of_one_le hs]

theorem turnPath_of_nonpos : ∀ (w : List (Fin (n - 1) × Bool)) (c : Fin n) {t : ℝ}, t ≤ 0 →
    turnPath w c t = (c.val : ℂ)
  | [], _, _, _ => rfl
  | l :: w, c, t, ht => by
    rw [turnPath, turnStep_of_nonpos l c ht, turnPath_of_nonpos w _ (by linarith), sub_self,
      add_zero]

theorem turnPath_cons_of_le (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool)) (c : Fin n)
    {t : ℝ} (ht : t ≤ 1) : turnPath (l :: w) c t = turnStep l c t := by
  rw [turnPath, turnPath_of_nonpos w _ (by linarith), sub_self, add_zero]

theorem turnPath_cons_of_one_le (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (c : Fin n) {t : ℝ} (ht : 1 ≤ t) :
    turnPath (l :: w) c t = turnPath w (adjSwap n l.1 c) (t - 1) := by
  rw [turnPath, turnStep_of_one_le l c ht, add_sub_cancel]

theorem strandPerm_cons_apply (l : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (c : Fin n) : strandPerm (l :: w) c = strandPerm w (adjSwap n l.1 c) := by
  rw [strandPerm_cons]
  rfl

theorem turnPath_of_length_le : ∀ (w : List (Fin (n - 1) × Bool)) (c : Fin n) {t : ℝ},
    (w.length : ℝ) ≤ t → turnPath w c t = ((strandPerm w c).val : ℂ)
  | [], _, _, _ => rfl
  | l :: w, c, t, ht => by
    rw [List.length_cons, Nat.cast_succ] at ht
    rw [turnPath_cons_of_one_le l w c (by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]),
      turnPath_of_length_le w _ (by linarith), strandPerm_cons_apply]

theorem contDiff_turnPath : ∀ (w : List (Fin (n - 1) × Bool)) (c : Fin n),
    ContDiff ℝ ∞ (turnPath w c)
  | [], _ => contDiff_const
  | l :: w, c => by
    refine ContDiff.add ?_ (((contDiff_turnPath w _).comp (contDiff_id.sub contDiff_const)).sub
      contDiff_const)
    unfold turnStep firstShare secondShare
    exact (contDiff_const.add ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul
      contDiff_const)).add ((Real.smoothTransition.contDiff.comp (by fun_prop)).smul contDiff_const)

/-! ### One letter -/

theorem re_turnStep_left (l : Fin (n - 1) × Bool) {c : Fin n} (hc : c.val = l.1.val) (s : ℝ) :
    (turnStep l c s).re = l.1.val + (firstShare s + secondShare s) / 2 := by
  simp [turnStep, turnVertex, hc, adjSwap_val_left l.1 hc]
  ring

theorem im_turnStep_left (l : Fin (n - 1) × Bool) {c : Fin n} (hc : c.val = l.1.val) (s : ℝ) :
    (turnStep l c s).im = cond l.2 (-1) 1 * ((firstShare s - secondShare s) / 2) := by
  cases h : l.2 <;> simp [turnStep, turnVertex, hc, adjSwap_val_left l.1 hc, h] <;> ring

theorem re_turnStep_right (l : Fin (n - 1) × Bool) {c : Fin n} (hc : c.val = l.1.val + 1)
    (s : ℝ) : (turnStep l c s).re = l.1.val + 1 - (firstShare s + secondShare s) / 2 := by
  simp [turnStep, turnVertex, hc, adjSwap_val_right l.1 hc]
  ring

theorem im_turnStep_right (l : Fin (n - 1) × Bool) {c : Fin n} (hc : c.val = l.1.val + 1)
    (s : ℝ) : (turnStep l c s).im = -(cond l.2 (-1) 1 * ((firstShare s - secondShare s) / 2)) := by
  cases h : l.2 <;> simp [turnStep, turnVertex, hc, adjSwap_val_right l.1 hc, h] <;> ring

theorem turnStep_other (l : Fin (n - 1) × Bool) {c : Fin n} (hc : c.val ≠ l.1.val)
    (hc' : c.val ≠ l.1.val + 1) (s : ℝ) : turnStep l c s = (c.val : ℂ) := by
  simp [turnStep, turnVertex, hc, hc', adjSwap_val_other l.1 hc hc']

theorem share_bounds (s : ℝ) : 0 ≤ firstShare s + secondShare s ∧
    firstShare s + secondShare s ≤ 2 := by
  have h1 := Real.smoothTransition.nonneg (2 * s)
  have h2 := Real.smoothTransition.nonneg (2 * s - 1)
  have h3 := Real.smoothTransition.le_one (2 * s)
  have h4 := Real.smoothTransition.le_one (2 * s - 1)
  unfold firstShare secondShare
  constructor <;> linarith

theorem share_sub_pos {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : 0 < firstShare s - secondShare s := by
  unfold firstShare secondShare
  rcases le_total (2 * s) 1 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : 2 * s - 1 ≤ 0), sub_zero]
    exact Real.smoothTransition.pos_of_pos (by linarith)
  · rw [Real.smoothTransition.one_of_one_le h, sub_pos]
    exact Real.smoothTransition.lt_one_of_lt_one (by linarith)

theorem re_lt_of_lt (l : Fin (n - 1) × Bool) {c d : Fin n} (hcd : c.val < d.val)
    (h : ¬(c.val = l.1.val ∧ d.val = l.1.val + 1)) (s : ℝ) :
    (turnStep l c s).re < (turnStep l d s).re := by
  obtain ⟨h0, h1⟩ := share_bounds s
  by_cases hc : c.val = l.1.val
  · have hd : l.1.val + 2 ≤ d.val := by omega
    have hd' : (l.1.val : ℝ) + 2 ≤ d.val := by exact_mod_cast hd
    rw [re_turnStep_left l hc, turnStep_other l (by omega) (by omega), Complex.natCast_re]
    linarith
  by_cases hc' : c.val = l.1.val + 1
  · have hd : l.1.val + 2 ≤ d.val := by omega
    have hd' : (l.1.val : ℝ) + 2 ≤ d.val := by exact_mod_cast hd
    rw [re_turnStep_right l hc', turnStep_other l (by omega) (by omega), Complex.natCast_re]
    linarith
  rw [turnStep_other l hc hc', Complex.natCast_re]
  by_cases hd : d.val = l.1.val
  · have : (c.val : ℝ) + 1 ≤ l.1.val := by exact_mod_cast (show c.val + 1 ≤ l.1.val by omega)
    rw [re_turnStep_left l hd]
    linarith
  by_cases hd' : d.val = l.1.val + 1
  · have : (c.val : ℝ) + 1 ≤ l.1.val := by exact_mod_cast (show c.val + 1 ≤ l.1.val by omega)
    rw [re_turnStep_right l hd']
    linarith
  rw [turnStep_other l hd hd', Complex.natCast_re]
  exact_mod_cast hcd

theorem turnStep_injective (l : Fin (n - 1) × Bool) (s : ℝ) :
    Function.Injective fun c => turnStep l c s := by
  intro c d h
  by_contra hne
  have hval : c.val ≠ d.val := fun e => hne (Fin.ext e)
  wlog hlt : c.val < d.val generalizing c d
  · exact this h.symm (Ne.symm hne) hval.symm (by omega)
  by_cases hp : c.val = l.1.val ∧ d.val = l.1.val + 1
  · rcases le_or_gt s 0 with h0 | h0
    · simp only [turnStep_of_nonpos _ _ h0, Nat.cast_inj] at h
      exact hval h
    rcases le_or_gt 1 s with h1 | h1
    · simp only [turnStep_of_one_le _ _ h1, Nat.cast_inj] at h
      exact hne ((adjSwap n l.1).injective (Fin.ext h))
    have hy := congrArg Complex.im h
    simp only [im_turnStep_left l hp.1, im_turnStep_right l hp.2] at hy
    have := share_sub_pos h0 h1
    cases hb : l.2 <;> simp [hb] at hy <;> linarith
  · exact absurd (congrArg Complex.re h) (re_lt_of_lt l hlt hp s).ne

theorem turnPath_injective : ∀ (w : List (Fin (n - 1) × Bool)) (t : ℝ),
    Function.Injective fun c => turnPath w c t
  | [], _ => fun c d h => Fin.ext (by simpa [turnPath] using h)
  | l :: w, t => by
    rcases le_total t 1 with ht | ht
    · simp only [turnPath_cons_of_le l w _ ht]
      exact turnStep_injective l t
    · simp only [turnPath_cons_of_one_le l w _ ht]
      exact (turnPath_injective w _).comp (adjSwap n l.1).injective

/-- A path along the polygon of a word reads the word. -/
theorem readsOn_of_turnPath {A : Type*} {r z : A → ℝ → ℝ} (C : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (w : List (Fin (n - 1) × Bool)) (e : A ≃ Fin n) {α β : ℝ}, α + δ * w.length < β →
      (∀ θ ∈ Icc α β, ∀ a, r a θ = C - (turnPath w (e a) ((θ - α) / δ)).re) →
      (∀ θ ∈ Icc α β, ∀ a, z a θ = (turnPath w (e a) ((θ - α) / δ)).im) →
      ReadsOn r z w e α β
  | [], e, α, β, hβ, hr, _ => by
    refine ⟨by simpa using hβ, fun θ hθ a b hab => ?_⟩
    rw [hr θ hθ, hr θ hθ]
    have : ((e a : ℕ) : ℝ) < ((e b : ℕ) : ℝ) := by exact_mod_cast hab
    simp only [turnPath, Complex.natCast_re]
    linarith
  | l :: w, e, α, β, hβ, hr, hz => by
    rw [List.length_cons, Nat.cast_succ, mul_add, mul_one] at hβ
    have hw0 : (0 : ℝ) ≤ δ * w.length := by positivity
    have hin : ∀ θ, θ ∈ Icc α (α + δ) → θ ∈ Icc α β ∧ (θ - α) / δ ≤ 1 := fun θ hθ =>
      ⟨⟨hθ.1, by linarith [hθ.2]⟩, by rw [div_le_one hδ]; linarith [hθ.2]⟩
    have hrS : ∀ θ ∈ Icc α (α + δ), ∀ a,
        r a θ = C - (turnStep l (e a) ((θ - α) / δ)).re := fun θ hθ a => by
      rw [hr θ (hin θ hθ).1, turnPath_cons_of_le l w _ (hin θ hθ).2]
    refine ⟨α + δ * (1 / 8), α + δ * (7 / 8), by linarith, by linarith, by linarith,
      fun θ hθ a b hab => ?_, fun θ hθ => ?_, ?_⟩
    · rw [hrS θ ⟨hθ.1, by linarith [hθ.2]⟩, hrS θ ⟨hθ.1, by linarith [hθ.2]⟩]
      refine sub_lt_sub_left ?_ C
      by_cases hp : (e a).val = l.1.val ∧ (e b).val = l.1.val + 1
      · have hx : (θ - α) / δ ≤ 1 / 8 := by rw [div_le_iff₀ hδ]; linarith [hθ.2]
        have h1 : firstShare ((θ - α) / δ) < 1 / 2 :=
          (Real.smoothTransition.monotone (by linarith :
            2 * ((θ - α) / δ) ≤ 1 / 4)).trans_lt (Real.smoothTransition_lt_half (by norm_num))
        have h2 : secondShare ((θ - α) / δ) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by linarith)
        rw [re_turnStep_left l hp.1, re_turnStep_right l hp.2]
        linarith
      · exact re_lt_of_lt l hab hp _
    · have hθ' : θ ∈ Icc α (α + δ) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      have hx0 : 0 < (θ - α) / δ := div_pos (by linarith [hθ.1]) hδ
      have hx1 : (θ - α) / δ < 1 := by rw [div_lt_one hδ]; linarith [hθ.2]
      refine ⟨fun a b hab hp => ?_, fun a b ha hb => ?_⟩
      · rw [hrS θ hθ', hrS θ hθ']
        exact sub_lt_sub_left (re_lt_of_lt l hab hp _) C
      · have := share_sub_pos hx0 hx1
        rw [hz θ (hin θ hθ').1, hz θ (hin θ hθ').1, turnPath_cons_of_le l w _ (hin θ hθ').2,
          turnPath_cons_of_le l w _ (hin θ hθ').2, im_turnStep_left l ha, im_turnStep_right l hb]
        cases l.2 <;> simp <;> linarith
    · have hrec : ReadsOn r z w (e.trans (slotSwap l.1)) (α + δ) β := by
        have harg : ∀ θ ∈ Icc (α + δ) β, 1 ≤ (θ - α) / δ ∧
            (θ - α) / δ - 1 = (θ - (α + δ)) / δ := fun θ hθ =>
          ⟨by rw [le_div_iff₀ hδ]; linarith [hθ.1], by field_simp; ring⟩
        refine readsOn_of_turnPath C hδ w _ (by linarith) (fun θ hθ a => ?_) (fun θ hθ a => ?_)
        · rw [hr θ ⟨by linarith [hθ.1], hθ.2⟩, turnPath_cons_of_one_le l w _ (harg θ hθ).1,
            (harg θ hθ).2]
          rfl
        · rw [hz θ ⟨by linarith [hθ.1], hθ.2⟩, turnPath_cons_of_one_le l w _ (harg θ hθ).1,
            (harg θ hθ).2]
          rfl
      refine hrec.extend_left (by linarith) fun θ hθ a b hab => ?_
      have hθ' : θ ∈ Icc α (α + δ) := ⟨by linarith [hθ.1], hθ.2⟩
      rw [hrS θ hθ', hrS θ hθ']
      refine sub_lt_sub_left ?_ C
      have hab' : (adjSwap n l.1 (e a)).val < (adjSwap n l.1 (e b)).val := hab
      by_cases hp : (e b).val = l.1.val ∧ (e a).val = l.1.val + 1
      · have hx : 7 / 8 ≤ (θ - α) / δ := by rw [le_div_iff₀ hδ]; linarith [hθ.1]
        have h1 : firstShare ((θ - α) / δ) = 1 :=
          Real.smoothTransition.one_of_one_le (by linarith)
        have h2 : 0 < secondShare ((θ - α) / δ) :=
          Real.smoothTransition.pos_of_pos (by linarith)
        rw [re_turnStep_left l hp.1, re_turnStep_right l hp.2]
        linarith
      · rw [adjSwap_val, adjSwap_val] at hab'
        refine re_lt_of_lt l (show (e a).val < (e b).val by split_ifs at hab' <;> omega) ?_ _
        rintro ⟨h1, h2⟩
        rw [if_pos h1, if_neg (by omega), if_pos h2] at hab'
        omega

/-! ### The loop -/

/-- The loop of the point that starts at `c`, moving in the window from `0` to `δ`. -/
def feetLoop (w : List (Fin (n - 1) × Bool)) (δ : ℝ) (c : Fin n) (θ : ℝ) : ℂ :=
  turnPath w ((strandPerm w ^ ⌊θ / (2 * Real.pi)⌋) c)
    ((θ - 2 * Real.pi * ⌊θ / (2 * Real.pi)⌋) * (w.length + 1) / δ)

variable (w : List (Fin (n - 1) × Bool)) {δ : ℝ}

theorem feetLoop_add_two_pi (δ : ℝ) (c : Fin n) (θ : ℝ) :
    feetLoop w δ c (θ + 2 * Real.pi) = feetLoop w δ (strandPerm w c) θ := by
  have h : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
    field_simp
  unfold feetLoop
  rw [h, Int.floor_add_one, zpow_add_one, Equiv.Perm.mul_apply]
  congr 1
  push_cast
  ring

theorem feetLoop_injective (δ θ : ℝ) : Function.Injective fun c => feetLoop w δ c θ :=
  (turnPath_injective w _).comp (strandPerm w ^ _).injective

/-- In the first turn the loop is the path along the word. -/
theorem feetLoop_of_mem_Ico (δ : ℝ) (c : Fin n) {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    feetLoop w δ c θ = turnPath w c (θ * (w.length + 1) / δ) := by
  have h : ⌊θ / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, mem_Ico, div_lt_one Real.two_pi_pos]
    exact ⟨div_nonneg hθ.1 Real.two_pi_pos.le, hθ.2⟩
  simp [feetLoop, h]

/-- From the end of one window to the start of the next but one the loop is given by one
formula. -/
theorem feetLoop_eq (hδ : 0 < δ) (c : Fin n) (k : ℤ) {θ : ℝ}
    (h₁ : 2 * Real.pi * k - 2 * Real.pi + δ ≤ θ) (h₂ : θ ≤ 2 * Real.pi * k + 2 * Real.pi)
    (hδ' : δ < 2 * Real.pi) :
    feetLoop w δ c θ = turnPath w ((strandPerm w ^ k) c)
      ((θ - 2 * Real.pi * k) * (w.length + 1) / δ) := by
  have hπ := Real.pi_pos
  have hpast : ∀ x : ℝ, δ ≤ x → (w.length : ℝ) ≤ x * (w.length + 1) / δ := fun x hx => by
    rw [le_div_iff₀ hδ]
    nlinarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ _)]
  have hbefore : ∀ x : ℝ, x ≤ 0 → x * (w.length + 1) / δ ≤ 0 := fun x hx =>
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx (by positivity)) hδ.le
  have hfl : ∀ j : ℤ, 2 * Real.pi * j ≤ θ → θ < 2 * Real.pi * j + 2 * Real.pi →
      ⌊θ / (2 * Real.pi)⌋ = j := fun j ha hb => by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_lt_iff₀ (by positivity)]; linarith
  unfold feetLoop
  rcases lt_or_ge θ (2 * Real.pi * k) with ha | ha
  · rw [hfl (k - 1) (by push_cast; linarith) (by push_cast; linarith),
      turnPath_of_length_le w _ (hpast _ (by push_cast; linarith)),
      turnPath_of_nonpos w _ (hbefore _ (by linarith)), ← Equiv.Perm.mul_apply, ← zpow_one_add,
      add_sub_cancel]
  rcases lt_or_ge θ (2 * Real.pi * k + 2 * Real.pi) with hb | hb
  · rw [hfl k ha hb]
  · rw [hfl (k + 1) (by push_cast; linarith) (by push_cast; linarith),
      turnPath_of_nonpos w _ (hbefore _ (by push_cast; linarith)),
      turnPath_of_length_le w _ (hpast _ (by linarith)), ← Equiv.Perm.mul_apply, ← zpow_one_add,
      add_comm (1 : ℤ)]

theorem contDiff_feetLoop (hδ : 0 < δ) (hδ' : δ < 2 * Real.pi) (c : Fin n) :
    ContDiff ℝ ∞ (feetLoop w δ c) := by
  refine contDiff_iff_contDiffAt.2 fun θ₀ => ?_
  obtain ⟨k, hk₁, hk₂⟩ : ∃ k : ℤ, 2 * Real.pi * k - 2 * Real.pi + δ < θ₀ ∧
      θ₀ < 2 * Real.pi * k + 2 * Real.pi := by
    have h1 := Int.floor_le (θ₀ / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (θ₀ / (2 * Real.pi))
    rw [le_div_iff₀ (by positivity)] at h1
    rw [div_lt_iff₀ (by positivity)] at h2
    exact ⟨⌊θ₀ / (2 * Real.pi)⌋, by linarith, by linarith⟩
  refine ((contDiff_turnPath w ((strandPerm w ^ k) c)).comp (f := fun θ =>
    (θ - 2 * Real.pi * k) * (w.length + 1) / δ)
      (by fun_prop)).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hk₁ hk₂] with θ hθ
  exact feetLoop_eq w hδ c k hθ.1.le hθ.2.le hδ'

/-- **The holonomy of the loop, seen with the second coordinate reversed, is the braid of the
word up to conjugation.** -/
theorem exists_holonomy_feetLoop {N : ℕ} (w : List (Fin (N + 1 - 1) × Bool)) (hδ : 0 < δ)
    (hδ' : δ < 2 * Real.pi) :
    ∃ g, Holonomy (fun c θ => (feetLoop w δ c θ).re) (fun c θ => -(feetLoop w δ c θ).im) 0
        (2 * Real.pi) g ∧
      IsConj g (BraidGroup.mk (N + 1) (FreeGroup.mk w)) := by
  have hπ := Real.pi_pos
  have hz : ∀ c, Continuous (feetLoop w δ c) := fun c => (contDiff_feetLoop w hδ hδ' c).continuous
  obtain ⟨g, hg⟩ := exists_holonomy (r := fun c θ => (feetLoop w δ c θ).re)
    (z := fun c θ => -(feetLoop w δ c θ).im) (fun c => Complex.continuous_re.comp (hz c))
    (fun c => (Complex.continuous_im.comp (hz c)).neg) fun θ _ a b hab => by
      by_contra h
      simp only [not_or, not_ne_iff, neg_inj] at h
      exact hab (feetLoop_injective w δ θ (Complex.ext h.1 h.2))
  refine ⟨g, hg, ?_⟩
  set C : ℝ := N + 1
  -- the loop turned half way round
  set r : Fin (N + 1) → ℝ → ℝ := fun c θ => C - (feetLoop w δ c θ).re
  set h : Fin (N + 1) → ℝ → ℝ := fun c θ => (feetLoop w δ c θ).im
  have hlen : (0 : ℝ) < w.length + 1 := by positivity
  have hloc : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ c, feetLoop w δ c θ =
      turnPath w c ((θ - 0) / (δ / (w.length + 1))) := fun θ hθ c => by
    rw [feetLoop_eq w hδ c 0 (by push_cast; linarith [hθ.1]) (by push_cast; linarith [hθ.2]) hδ',
      zpow_zero, Equiv.Perm.one_apply, div_div_eq_mul_div]
    simp
  have hreads : ReadsOn r h w (Equiv.refl _) 0 (2 * Real.pi) := by
    refine readsOn_of_turnPath C (div_pos hδ hlen) w (Equiv.refl _) ?_
      (fun θ hθ c => by simp only [r, hloc θ hθ c, Equiv.refl_apply])
      (fun θ hθ c => by simp only [h, hloc θ hθ c, Equiv.refl_apply])
    have : δ / (w.length + 1) * w.length ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hlen]; nlinarith
    linarith
  set q : ℝ → Fin (N + 1) → ℝ → ℂ := fun u c θ => (u * C : ℝ) +
    Complex.exp ((u * Real.pi : ℝ) * Complex.I) * (starRingEnd ℂ) (feetLoop w δ c θ) with hq
  have hqc : ∀ c, Continuous fun p : ℝ × ℝ => q p.1 c p.2 := fun c => by
    have := hz c
    simp only [hq]
    fun_prop
  have hqend : ∀ u c, q u c (2 * Real.pi) = q u (strandPerm w c) 0 := fun u c => by
    have e := feetLoop_add_two_pi w δ c 0
    rw [zero_add] at e
    simp only [hq, e]
  refine (@Holonomy.isConj_of_family _ (fun u c θ => (q u c θ).re) (fun u c θ => (q u c θ).im)
    (strandPerm w)) (fun c => Complex.continuous_re.comp (hqc c))
    (fun c => Complex.continuous_im.comp (hqc c)) (fun u _ θ _ a b hab => ?_)
    (fun u _ c => by rw [hqend]) (fun u _ c => by rw [hqend]) ?_ ?_
  · by_contra hne
    simp only [not_or, not_ne_iff] at hne
    have := Complex.ext hne.1 hne.2
    simp only [hq, add_right_inj, mul_eq_mul_left_iff, Complex.exp_ne_zero, or_false] at this
    exact hab (feetLoop_injective w δ _ ((starRingEnd ℂ).injective this))
  · exact hg.congr (fun c θ _ => by simp [hq]) fun c θ _ => by simp [hq]
  · exact hreads.holonomy.congr (fun c θ _ => by simp [hq, r, sub_eq_add_neg, Complex.exp_pi_mul_I])
      fun c θ _ => by simp [hq, h, Complex.exp_pi_mul_I]

end Braid.Polygon

end
