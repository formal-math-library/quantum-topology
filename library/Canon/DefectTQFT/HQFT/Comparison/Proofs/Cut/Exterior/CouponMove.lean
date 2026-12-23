/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Bend
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.Exterior.Layout

/-!
# The chamfered box of a coupon made straight

For a coupon on the slots `0`, ..., `r - 1`, two maps of the drawn book.  The first spreads each
slice of the chamfered box over the rectangle of half height `1 / 4`.  The second bends the times
down and the heights in, so that this rectangle at the times within `1 / 8` of the coupon becomes
the box.

## Main definitions

* `FieldTheoryResults.CutExterior.spreadMove`, `lowerMove`: the two maps.

## Main results

* `FieldTheoryResults.CutExterior.spreadMove_mem_iff`, `lowerMove_mem_iff`: what goes onto what.
* `FieldTheoryResults.CutExterior.lowerMove_spreadMove`: at the time of the coupon they undo each other.
-/

open Set Complex Topology

noncomputable section

namespace FieldTheoryResults.CutExterior

theorem timeDist_eq (T : ℝ) : timeDist T = |T - round T| := rfl

theorem timeDist_nonneg (T : ℝ) : 0 ≤ timeDist T := abs_nonneg _

theorem continuous_timeDist : Continuous timeDist := by
  refine (LipschitzWith.of_le_add_mul 1 fun x y => ?_).continuous
  have h₁ := timeDist_le_abs x (round y)
  have h₂ := abs_sub_le x y (round y)
  rw [Real.dist_eq, NNReal.coe_one, one_mul, timeDist_eq y]
  linarith

/-- A change of the real part. -/
def reChange (f g : ℝ → ℝ → ℝ → ℝ) (hf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
    (hgf : ∀ y T x, g y T (f y T x) = x) (hfg : ∀ y T x, f y T (g y T x) = x) :
    ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun z := ((f z.1.im z.2 z.1.re : ℝ) + z.1.im * I, z.2)
  invFun z := ((g z.1.im z.2 z.1.re : ℝ) + z.1.im * I, z.2)
  left_inv z := by refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [hgf]
  right_inv z := by refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [hfg]
  continuous_toFun := ((continuous_ofReal.comp
    (hf.comp (f := fun z : ℂ × ℝ => (z.1.im, z.2, z.1.re)) (by fun_prop))).add
      (by fun_prop)).prodMk continuous_snd
  continuous_invFun := ((continuous_ofReal.comp
    (hg.comp (f := fun z : ℂ × ℝ => (z.1.im, z.2, z.1.re)) (by fun_prop))).add
      (by fun_prop)).prodMk continuous_snd

/-- A change of the imaginary part. -/
def imChange (f g : ℝ → ℝ → ℝ → ℝ) (hf : Continuous fun p : ℝ × ℝ × ℝ => f p.1 p.2.1 p.2.2)
    (hg : Continuous fun p : ℝ × ℝ × ℝ => g p.1 p.2.1 p.2.2)
    (hgf : ∀ x T y, g x T (f x T y) = y) (hfg : ∀ x T y, f x T (g x T y) = y) :
    ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun z := (z.1.re + (f z.1.re z.2 z.1.im : ℝ) * I, z.2)
  invFun z := (z.1.re + (g z.1.re z.2 z.1.im : ℝ) * I, z.2)
  left_inv z := by refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [hgf]
  right_inv z := by refine Prod.ext (Complex.ext ?_ ?_) rfl <;> simp [hfg]
  continuous_toFun := ((by fun_prop : Continuous fun z : ℂ × ℝ => (z.1.re : ℂ)).add
    ((continuous_ofReal.comp
      (hf.comp (f := fun z : ℂ × ℝ => (z.1.re, z.2, z.1.im)) (by fun_prop))).mul
        continuous_const)).prodMk continuous_snd
  continuous_invFun := ((by fun_prop : Continuous fun z : ℂ × ℝ => (z.1.re : ℂ)).add
    ((continuous_ofReal.comp
      (hg.comp (f := fun z : ℂ × ℝ => (z.1.re, z.2, z.1.im)) (by fun_prop))).mul
        continuous_const)).prodMk continuous_snd

/-! ### The amounts -/

/-- The inset of the chamfered box at a time. -/
def chamfer (T : ℝ) : ℝ :=
  max 0 (min (timeDist T) (1 / 4 - timeDist T)) / 4

/-- `1` at the times within `1 / 8` of a coupon, `0` from `1 / 4` on. -/
def fade (T : ℝ) : ℝ :=
  max 0 (min 1 (2 - 8 * timeDist T))

/-- `1` over the rectangle of a coupon with `r` inputs, `0` beyond half a slot at its ends. -/
def cover (r : ℕ) (x : ℝ) : ℝ :=
  max 0 (min 1 (min (8 * (x + 1 / 2)) (8 * (r - 1 / 2 - x))))

/-- `1` at the heights up to `1 / 4`, `0` from `1 / 2` on. -/
def sideFade (y : ℝ) : ℝ :=
  max 0 (min 1 (2 - 4 * |y|))

/-- The time to which the time `1 / 8` is bent over a point of the plane. -/
def timeHeight (r : ℕ) (q : ℂ) : ℝ :=
  1 / 8 - cover r q.re / 16 * max 0 (min (8 * (|q.im| - 1 / 8)) (4 * (1 / 2 - |q.im|)))

/-- The height of the bent box at a time. -/
def bentHeight (T : ℝ) : ℝ :=
  max (1 / 8) (min (1 / 4) (3 / 8 - 2 * timeDist T))

theorem chamfer_mem (T : ℝ) : chamfer T ∈ Icc (0 : ℝ) (1 / 32) := by
  have h := timeDist_nonneg T
  refine ⟨div_nonneg (le_max_left _ _) (by norm_num), ?_⟩
  rw [chamfer, div_le_iff₀ (by norm_num)]
  refine max_le (by norm_num) ?_
  rcases le_total (timeDist T) (1 / 8) with h' | h'
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem chamfer_of_le {T : ℝ} (h : timeDist T ≤ 1 / 8) : chamfer T = timeDist T / 4 := by
  rw [chamfer, min_eq_left (by linarith), max_eq_right (timeDist_nonneg T)]

theorem chamfer_of_ge {T : ℝ} (h : 1 / 4 ≤ timeDist T) : chamfer T = 0 := by
  rw [chamfer, max_eq_left ((min_le_right _ _).trans (by linarith)), zero_div]

theorem fade_mem (T : ℝ) : fade T ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem fade_of_le {T : ℝ} (h : timeDist T ≤ 1 / 8) : fade T = 1 := by
  rw [fade, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem fade_of_ge {T : ℝ} (h : 1 / 4 ≤ timeDist T) : fade T = 0 := by
  rw [fade, max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem cover_mem (r : ℕ) (x : ℝ) : cover r x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem cover_eq_zero {r : ℕ} {x : ℝ} (h : x ≤ -1 / 2 ∨ (r : ℝ) - 1 / 2 ≤ x) :
    cover r x = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rcases h with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

theorem cover_eq_one {r : ℕ} {x : ℝ} (h₁ : -3 / 8 ≤ x) (h₂ : x ≤ (r : ℝ) - 5 / 8) :
    cover r x = 1 := by
  rw [cover, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

theorem sideFade_mem (y : ℝ) : sideFade y ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem sideFade_of_le {y : ℝ} (h : |y| ≤ 1 / 4) : sideFade y = 1 := by
  rw [sideFade, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem sideFade_of_ge {y : ℝ} (h : 1 / 2 ≤ |y|) : sideFade y = 0 := by
  rw [sideFade, max_eq_left ((min_le_right _ _).trans (by linarith))]

theorem timeHeight_mem (r : ℕ) (q : ℂ) : timeHeight r q ∈ Icc (1 / 16 : ℝ) (1 / 8) := by
  obtain ⟨h₁, h₂⟩ := cover_mem r q.re
  have h : max 0 (min (8 * (|q.im| - 1 / 8)) (4 * (1 / 2 - |q.im|))) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    rcases le_total |q.im| (1 / 4) with h' | h'
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  constructor <;> rw [timeHeight] <;> nlinarith [h.1, h.2]

theorem timeHeight_eq {r : ℕ} {q : ℂ} (h : cover r q.re = 0 ∨ |q.im| ≤ 1 / 8 ∨ 1 / 2 ≤ |q.im|) :
    timeHeight r q = 1 / 8 := by
  rw [timeHeight]
  rcases h with h | h | h
  · rw [h, zero_div, zero_mul, sub_zero]
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)), mul_zero, sub_zero]
  · rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero, sub_zero]

theorem bentHeight_mem (T : ℝ) : bentHeight T ∈ Icc (1 / 8 : ℝ) (1 / 4) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem bentHeight_of_ge {T : ℝ} (h : 1 / 8 ≤ timeDist T) : bentHeight T = 1 / 8 :=
  max_eq_left ((min_le_right _ _).trans (by linarith))

theorem continuous_chamfer : Continuous chamfer := by
  have := continuous_timeDist
  unfold chamfer
  fun_prop

theorem continuous_fade : Continuous fade := by
  have := continuous_timeDist
  unfold fade
  fun_prop

theorem continuous_cover (r : ℕ) : Continuous (cover r) := by
  unfold cover
  fun_prop

theorem continuous_sideFade : Continuous sideFade := by
  unfold sideFade
  fun_prop

theorem continuous_timeHeight (r : ℕ) : Continuous (timeHeight r) := by
  have := continuous_cover r
  unfold timeHeight
  fun_prop

theorem continuous_bentHeight : Continuous bentHeight := by
  have := continuous_timeDist
  unfold bentHeight
  fun_prop

/-- The height to which the height of the chamfered box is spread. -/
def spreadKnot (r : ℕ) (x T : ℝ) : ℝ :=
  1 / 8 - chamfer T + (1 / 8 + chamfer T) * (cover r x * fade T)

theorem spreadKnot_mem (r : ℕ) (x T : ℝ) :
    spreadKnot r x T ∈ Icc (1 / 8 - chamfer T) (1 / 4) := by
  obtain ⟨c₁, c₂⟩ := chamfer_mem T
  have h₁ := mul_nonneg (cover_mem r x).1 (fade_mem T).1
  have h₂ := mul_le_one₀ (cover_mem r x).2 (fade_mem T).1 (fade_mem T).2
  constructor <;> rw [spreadKnot] <;> nlinarith

/-- The height of the bent box over a point at a time. -/
def lowerKnot (r : ℕ) (x T : ℝ) : ℝ :=
  1 / 8 + cover r x * (bentHeight T - 1 / 8)

theorem lowerKnot_mem (r : ℕ) (x T : ℝ) : lowerKnot r x T ∈ Icc (1 / 8 : ℝ) (1 / 4) := by
  obtain ⟨h₁, h₂⟩ := bentHeight_mem T
  obtain ⟨c₁, c₂⟩ := cover_mem r x
  constructor <;> rw [lowerKnot] <;> nlinarith

/-- The inset of the sides of the chamfered box, faded off its slices. -/
def sideInset (y T : ℝ) : ℝ :=
  chamfer T * sideFade y

theorem sideInset_mem (y T : ℝ) : sideInset y T ∈ Icc (0 : ℝ) (1 / 32) := by
  obtain ⟨c₁, c₂⟩ := chamfer_mem T
  obtain ⟨s₁, s₂⟩ := sideFade_mem y
  exact ⟨mul_nonneg c₁ s₁, (mul_le_of_le_one_right c₁ s₂).trans c₂⟩

theorem continuous_sideInset : Continuous fun p : ℝ × ℝ => sideInset p.1 p.2 := by
  have := continuous_chamfer
  have := continuous_sideFade
  unfold sideInset
  fun_prop

/-! ### The two maps -/

/-- The heights spread. -/
def spreadIm (r : ℕ) : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  imChange (fun x T => oddBend (1 / 16) (1 / 8 - chamfer T) (spreadKnot r x T) (1 / 2))
    (fun x T => oddBend (1 / 16) (spreadKnot r x T) (1 / 8 - chamfer T) (1 / 2))
    (by
      have := continuous_chamfer
      have := continuous_fade
      have := continuous_cover r
      exact continuous_oddBend continuous_const (by fun_prop) (by unfold spreadKnot; fun_prop)
        continuous_const (by fun_prop) (fun p => by linarith [(chamfer_mem p.2.1).2])
        fun p => by linarith [(chamfer_mem p.2.1).1])
    (by
      have := continuous_chamfer
      have := continuous_fade
      have := continuous_cover r
      exact continuous_oddBend continuous_const (by unfold spreadKnot; fun_prop) (by fun_prop)
        continuous_const (by fun_prop)
        (fun p => by linarith [(chamfer_mem p.2.1).2, (spreadKnot_mem r p.1 p.2.1).1])
        fun p => by linarith [(spreadKnot_mem r p.1 p.2.1).2])
    (fun x T => by
      obtain ⟨c₁, c₂⟩ := chamfer_mem T
      obtain ⟨b₁, b₂⟩ := spreadKnot_mem r x T
      exact oddBend_oddBend (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num))
    fun x T => by
      obtain ⟨c₁, c₂⟩ := chamfer_mem T
      obtain ⟨b₁, b₂⟩ := spreadKnot_mem r x T
      exact oddBend_oddBend (by linarith) (by linarith) (by linarith) (by linarith) (by norm_num)

/-- The ends spread. -/
def spreadRe (r : ℕ) : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  reChange
    (fun y T x => bend (r - 3 / 4) (r - 5 / 8 - sideInset y T) (r - 5 / 8) (r - 1 / 2)
      (bend (-1 / 2) (-3 / 8 + sideInset y T) (-3 / 8) (-1 / 4) x))
    (fun y T x => bend (-1 / 2) (-3 / 8) (-3 / 8 + sideInset y T) (-1 / 4)
      (bend (r - 3 / 4) (r - 5 / 8) (r - 5 / 8 - sideInset y T) (r - 1 / 2) x))
    (by
      have hs : Continuous fun p : ℝ × ℝ × ℝ => sideInset p.1 p.2.1 :=
        continuous_sideInset.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hx : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
      refine continuous_bend continuous_const (continuous_const.sub hs) continuous_const
        continuous_const (continuous_bend continuous_const (continuous_const.add hs)
          continuous_const continuous_const hx ?_ ?_) ?_ ?_
      all_goals intro p; have := sideInset_mem p.1 p.2.1; linarith [this.1, this.2])
    (by
      have hs : Continuous fun p : ℝ × ℝ × ℝ => sideInset p.1 p.2.1 :=
        continuous_sideInset.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
      have hx : Continuous fun p : ℝ × ℝ × ℝ => p.2.2 := continuous_snd.comp continuous_snd
      refine continuous_bend continuous_const continuous_const (continuous_const.add hs)
        continuous_const (continuous_bend continuous_const continuous_const
          (continuous_const.sub hs) continuous_const hx ?_ ?_) ?_ ?_
      all_goals intro p; norm_num)
    (fun y T x => by
      obtain ⟨s₁, s₂⟩ := sideInset_mem y T
      rw [bend_bend (l := (r : ℝ) - 3 / 4) (by linarith) (by linarith) (by linarith)
        (by linarith), bend_bend (by linarith) (by linarith) (by linarith) (by linarith)])
    fun y T x => by
      obtain ⟨s₁, s₂⟩ := sideInset_mem y T
      rw [bend_bend (l := (-1 / 2 : ℝ)) (by linarith) (by linarith) (by linarith) (by linarith),
        bend_bend (by linarith) (by linarith) (by linarith) (by linarith)]

/-- **The slices of the chamfered box spread over the rectangle of half height `1 / 4`.** -/
def spreadMove (r : ℕ) : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  (spreadIm r).trans (spreadRe r)

/-- The times bent. -/
def bendTimes (r : ℕ) : ℂ × ℝ ≃ₜ ℂ × ℝ where
  toFun z := (z.1, timeBend (1 / 8) (timeHeight r z.1) z.2)
  invFun z := (z.1, timeBend (timeHeight r z.1) (1 / 8) z.2)
  left_inv z := by
    obtain ⟨h₁, h₂⟩ := timeHeight_mem r z.1
    exact Prod.ext rfl (timeBend_timeBend (a := 1 / 8) (b := timeHeight r z.1) (by norm_num)
      (by norm_num) (by linarith) (by linarith) z.2)
  right_inv z := by
    obtain ⟨h₁, h₂⟩ := timeHeight_mem r z.1
    exact Prod.ext rfl (timeBend_timeBend (a := timeHeight r z.1) (b := 1 / 8) (by linarith)
      (by linarith) (by norm_num) (by norm_num) z.2)
  continuous_toFun := continuous_fst.prodMk (continuous_timeBend continuous_const
    ((continuous_timeHeight r).comp continuous_fst) continuous_snd (fun _ => by norm_num)
    fun _ => by norm_num)
  continuous_invFun := continuous_fst.prodMk (continuous_timeBend
    ((continuous_timeHeight r).comp continuous_fst) continuous_const continuous_snd
    (fun z => by show 0 < timeHeight r z.1; linarith [(timeHeight_mem r z.1).1])
    fun z => by show timeHeight r z.1 < 1 / 4; linarith [(timeHeight_mem r z.1).2])

/-- The heights bent in. -/
def lowerIm (r : ℕ) : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  imChange (fun x T => oddBend (1 / 16) (lowerKnot r x T) (1 / 8) (1 / 2))
    (fun x T => oddBend (1 / 16) (1 / 8) (lowerKnot r x T) (1 / 2))
    (by
      have := continuous_bentHeight
      have := continuous_cover r
      exact continuous_oddBend continuous_const (by unfold lowerKnot; fun_prop) continuous_const
        continuous_const (by fun_prop) (fun p => by linarith [(lowerKnot_mem r p.1 p.2.1).1])
        fun p => by linarith [(lowerKnot_mem r p.1 p.2.1).2])
    (by
      have := continuous_bentHeight
      have := continuous_cover r
      exact continuous_oddBend continuous_const continuous_const (by unfold lowerKnot; fun_prop)
        continuous_const (by fun_prop) (fun p => by norm_num) fun p => by norm_num)
    (fun x T => by
      obtain ⟨b₁, b₂⟩ := lowerKnot_mem r x T
      exact oddBend_oddBend (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num))
    fun x T => by
      obtain ⟨b₁, b₂⟩ := lowerKnot_mem r x T
      exact oddBend_oddBend (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num)

/-- **The times bent down and the heights in.** -/
def lowerMove (r : ℕ) : ℂ × ℝ ≃ₜ ℂ × ℝ :=
  (bendTimes r).trans (lowerIm r)

theorem spreadMove_apply (r : ℕ) (z : ℂ × ℝ) :
    spreadMove r z =
      let y := oddBend (1 / 16) (1 / 8 - chamfer z.2) (spreadKnot r z.1.re z.2) (1 / 2) z.1.im
      (((bend (r - 3 / 4) (r - 5 / 8 - sideInset y z.2) (r - 5 / 8) (r - 1 / 2)
        (bend (-1 / 2) (-3 / 8 + sideInset y z.2) (-3 / 8) (-1 / 4) z.1.re) : ℝ) : ℂ) + y * I,
        z.2) := by
  simp [spreadMove, spreadIm, spreadRe, reChange, imChange]

theorem lowerMove_apply (r : ℕ) (z : ℂ × ℝ) :
    lowerMove r z =
      let T := timeBend (1 / 8) (timeHeight r z.1) z.2
      ((z.1.re : ℂ) + (oddBend (1 / 16) (lowerKnot r z.1.re T) (1 / 8) (1 / 2) z.1.im : ℝ) * I,
        T) := rfl

@[simp] theorem spreadMove_snd (r : ℕ) (z : ℂ × ℝ) : (spreadMove r z).2 = z.2 := rfl

theorem spreadMove_add_one (r : ℕ) (z : ℂ × ℝ) :
    spreadMove r (z.1, z.2 + 1) = spreadMove r z + (0, 1) := by
  simp [spreadMove_apply, spreadKnot, sideInset, chamfer, fade, timeDist_add_one]

theorem lowerMove_add_one (r : ℕ) (z : ℂ × ℝ) :
    lowerMove r (z.1, z.2 + 1) = lowerMove r z + (0, 1) := by
  simp [lowerMove_apply, timeBend_add_one, lowerKnot, bentHeight, timeDist_add_one]

/-- **What the first map leaves alone**: what is beside the coupon, at height `1 / 2` or more, at
the times away from it, or low about a slot. -/
theorem spreadMove_eq_self {r : ℕ} (hr : 0 < r) {z : ℂ × ℝ}
    (h : z.1.re ≤ -1 / 2 ∨ (r : ℝ) - 1 / 2 ≤ z.1.re ∨ 1 / 2 ≤ |z.1.im| ∨ 1 / 4 ≤ timeDist z.2 ∨
      |z.1.im| ≤ 1 / 16 ∧ ∃ m : ℤ, |z.1.re - m| ≤ 1 / 4) :
    spreadMove r z = z := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  obtain ⟨c₁, c₂⟩ := chamfer_mem z.2
  have hy : oddBend (1 / 16) (1 / 8 - chamfer z.2) (spreadKnot r z.1.re z.2) (1 / 2) z.1.im =
      z.1.im := by
    have hK : cover r z.1.re * fade z.2 = 0 →
        spreadKnot r z.1.re z.2 = 1 / 8 - chamfer z.2 := fun e => by
      rw [spreadKnot, e, mul_zero, add_zero]
    rcases h with h | h | h | h | ⟨h, -⟩
    · rw [hK (by rw [cover_eq_zero (Or.inl h), zero_mul]), oddBend_self]
    · rw [hK (by rw [cover_eq_zero (Or.inr h), zero_mul]), oddBend_self]
    · rw [oddBend_of_le_abs (by linarith) (by linarith) (by norm_num) h]
    · rw [hK (by rw [fade_of_ge h, mul_zero]), oddBend_self]
    · rw [oddBend_of_abs_le (by linarith) h]
  obtain ⟨s₁, s₂⟩ := sideInset_mem z.1.im z.2
  have key : bend (r - 3 / 4) (r - 5 / 8 - sideInset z.1.im z.2) (r - 5 / 8) (r - 1 / 2)
      (bend (-1 / 2) (-3 / 8 + sideInset z.1.im z.2) (-3 / 8) (-1 / 4) z.1.re) = z.1.re := by
    rcases h with h | h | h | h | ⟨-, m, hm⟩
    · rw [bend_of_le (by linarith) h, bend_of_le (by linarith) (by linarith)]
    · rw [bend_of_ge (by linarith) (by linarith : -1 / 4 ≤ z.1.re), bend_of_ge (by linarith) h]
    · simp [sideInset, sideFade_of_ge h, bend_self]
    · simp [sideInset, chamfer_of_ge h, bend_self]
    · obtain ⟨m₁, m₂⟩ := abs_le.1 hm
      have e₁ : bend (-1 / 2) (-3 / 8 + sideInset z.1.im z.2) (-3 / 8) (-1 / 4) z.1.re =
          z.1.re := by
        rcases le_or_gt 0 m with hm' | hm'
        · have : (0 : ℝ) ≤ m := by exact_mod_cast hm'
          exact bend_of_ge (by linarith) (by linarith)
        · have : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast hm'
          exact bend_of_le (by linarith) (by linarith)
      rw [e₁]
      rcases le_or_gt (r : ℤ) m with hm' | hm'
      · have : (r : ℝ) ≤ m := by exact_mod_cast hm'
        exact bend_of_ge (by linarith) (by linarith)
      · have : (m : ℝ) + 1 ≤ r := by exact_mod_cast hm'
        exact bend_of_le (by linarith) (by linarith)
  rw [spreadMove_apply]
  simp only [hy, key, re_add_im]

/-- **The chamfered box goes onto the rectangle of half height `1 / 4`** at the times within
`1 / 8` of it. -/
theorem spreadMove_mem_iff {r : ℕ} (hr : 0 < r) (z : ℂ × ℝ) :
    ((spreadMove r z).1.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |(spreadMove r z).1.im| ≤ 1 / 4 ∧
      timeDist z.2 ≤ 1 / 8) ↔
    (z.1.re ∈ Icc (-3 / 8 + timeDist z.2 / 4) (r - 5 / 8 - timeDist z.2 / 4) ∧
      |z.1.im| ≤ 1 / 8 - timeDist z.2 / 4 ∧ timeDist z.2 ≤ 1 / 8) := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  by_cases ht : timeDist z.2 ≤ 1 / 8
  swap
  · exact iff_of_false (fun h => ht h.2.2) fun h => ht h.2.2
  simp only [ht, and_true]
  obtain ⟨c₁, c₂⟩ := chamfer_mem z.2
  obtain ⟨b₁, b₂⟩ := spreadKnot_mem r z.1.re z.2
  set y := oddBend (1 / 16) (1 / 8 - chamfer z.2) (spreadKnot r z.1.re z.2) (1 / 2) z.1.im with hy
  set d := timeDist z.2 / 4 with hd
  have hch : chamfer z.2 = d := chamfer_of_le ht
  have he : spreadMove r z = (((bend (r - 3 / 4) (r - 5 / 8 - sideInset y z.2) (r - 5 / 8)
      (r - 1 / 2) (bend (-1 / 2) (-3 / 8 + sideInset y z.2) (-3 / 8) (-1 / 4) z.1.re) : ℝ) : ℂ) +
      y * I, z.2) := spreadMove_apply r z
  have hre : |y| ≤ 1 / 4 → ((spreadMove r z).1.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ↔
      z.1.re ∈ Icc (-3 / 8 + d) (r - 5 / 8 - d)) := fun hy' => by
    have hs : sideInset y z.2 = d := by rw [sideInset, sideFade_of_le hy', mul_one, hch]
    simp only [he, hs, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, sub_zero,
      zero_mul, add_zero, mem_Icc]
    rw [bend_le_knot_iff (by linarith) (by linarith) (by linarith) (by linarith),
      le_bend_iff (l := (r : ℝ) - 3 / 4) (by linarith) (by linarith) (by linarith) (by linarith)
        (Or.inl (by linarith)),
      knot_le_bend_iff (by linarith) (by linarith) (by linarith) (by linarith),
      bend_le_iff (by linarith) (by linarith) (by linarith) (by linarith) (Or.inr (by linarith))]
  have him : (spreadMove r z).1.im = y := by simp [he]
  have hcov : z.1.re ∈ Icc (-3 / 8 + d) (r - 5 / 8 - d) → spreadKnot r z.1.re z.2 = 1 / 4 :=
    fun hx => by
    rw [spreadKnot, cover_eq_one (by linarith [hx.1]) (by linarith [hx.2]), fade_of_le ht]
    ring
  have key := abs_oddBend_le_knot_iff (x := z.1.im)
    (by linarith : (1 / 16 : ℝ) < 1 / 8 - chamfer z.2)
    (by linarith : 1 / 8 - chamfer z.2 < 1 / 2)
    (by linarith : (1 / 16 : ℝ) < spreadKnot r z.1.re z.2) (by linarith) (by norm_num)
  rw [← hy, hch] at key
  rw [him]
  constructor
  · rintro ⟨hx, hy'⟩
    have hx' := (hre hy').1 hx
    rw [hcov hx'] at key
    exact ⟨hx', key.1 hy'⟩
  · rintro ⟨hx, hy'⟩
    rw [hcov hx] at key
    exact ⟨(hre (key.2 hy')).2 hx, key.2 hy'⟩

theorem spreadMove_zero {r : ℕ} {z : ℂ × ℝ} (h : timeDist z.2 = 0) :
    (spreadMove r z).1.re = z.1.re ∧ (spreadMove r z).1.im =
      oddBend (1 / 16) (1 / 8) (spreadKnot r z.1.re z.2) (1 / 2) z.1.im := by
  have hc : chamfer z.2 = 0 := by
    rw [chamfer_of_le (by rw [h]; norm_num), h, zero_div]
  simp [spreadMove_apply, sideInset, hc, bend_self]

theorem abs_im_le_spreadMove {r : ℕ} {z : ℂ × ℝ} (h : timeDist z.2 = 0) :
    |z.1.im| ≤ |(spreadMove r z).1.im| := by
  obtain ⟨b₁, b₂⟩ := spreadKnot_mem r z.1.re z.2
  have hc : chamfer z.2 = 0 := by rw [chamfer_of_le (by rw [h]; norm_num), h, zero_div]
  rw [hc, sub_zero] at b₁
  rw [(spreadMove_zero h).2, abs_oddBend (by norm_num) (by norm_num) (by linarith) (by linarith)
    (by norm_num), bend]
  have := mul_nonneg (sub_nonneg.2 b₁)
    (le_max_left (0 : ℝ) (min ((|z.1.im| - 1 / 16) / (1 / 8 - 1 / 16))
      ((1 / 2 - |z.1.im|) / (1 / 2 - 1 / 8))))
  linarith

/-- **What the second map leaves alone.** -/
theorem lowerMove_eq_self {r : ℕ} {z : ℂ × ℝ}
    (h : z.1.re ≤ -1 / 2 ∨ (r : ℝ) - 1 / 2 ≤ z.1.re ∨ 1 / 2 ≤ |z.1.im| ∨ 1 / 4 ≤ timeDist z.2 ∨
      |z.1.im| ≤ 1 / 8 ∧ 1 / 8 ≤ timeDist z.2) :
    lowerMove r z = z := by
  have hT : timeBend (1 / 8) (timeHeight r z.1) z.2 = z.2 := by
    rcases h with h | h | h | h | ⟨h, -⟩
    · rw [timeHeight_eq (Or.inl (cover_eq_zero (Or.inl h))), timeBend_self]
    · rw [timeHeight_eq (Or.inl (cover_eq_zero (Or.inr h))), timeBend_self]
    · rw [timeHeight_eq (Or.inr (Or.inr h)), timeBend_self]
    · exact timeBend_of_le_abs (by norm_num) (by norm_num) h
    · rw [timeHeight_eq (Or.inr (Or.inl h)), timeBend_self]
  have hy : oddBend (1 / 16) (lowerKnot r z.1.re z.2) (1 / 8) (1 / 2) z.1.im = z.1.im := by
    obtain ⟨b₁, b₂⟩ := lowerKnot_mem r z.1.re z.2
    rcases h with h | h | h | h | ⟨-, h⟩
    · simp [lowerKnot, cover_eq_zero (Or.inl h), oddBend_self]
    · simp [lowerKnot, cover_eq_zero (Or.inr h), oddBend_self]
    · exact oddBend_of_le_abs (by linarith) (by linarith) (by norm_num) h
    · simp [lowerKnot, bentHeight_of_ge (by linarith : 1 / 8 ≤ timeDist z.2), oddBend_self]
    · simp [lowerKnot, bentHeight_of_ge h, oddBend_self]
  rw [lowerMove_apply]
  simp only [hT, hy, re_add_im]

/-- **The rectangle of half height `1 / 4` goes onto the box.** -/
theorem lowerMove_mem_iff {r : ℕ} (z : ℂ × ℝ) :
    ((lowerMove r z).1.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |(lowerMove r z).1.im| ≤ 1 / 8 ∧
      timeDist (lowerMove r z).2 ≤ 1 / 8) ↔
    (z.1.re ∈ Icc (-3 / 8 : ℝ) (r - 5 / 8) ∧ |z.1.im| ≤ 1 / 4 ∧ timeDist z.2 ≤ 1 / 8) := by
  obtain ⟨h₁, h₂⟩ := timeHeight_mem r z.1
  set T := timeBend (1 / 8) (timeHeight r z.1) z.2 with hT
  have he : lowerMove r z = ((z.1.re : ℂ) +
      (oddBend (1 / 16) (lowerKnot r z.1.re T) (1 / 8) (1 / 2) z.1.im : ℝ) * I, T) :=
    lowerMove_apply r z
  simp only [he, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero,
    mul_one, sub_zero, add_zero, zero_add]
  refine and_congr_right fun hx => ?_
  obtain ⟨b₁, b₂⟩ := lowerKnot_mem r z.1.re T
  rw [abs_oddBend_le_knot_iff (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by norm_num)]
  have hc := cover_eq_one hx.1 hx.2
  have hK : lowerKnot r z.1.re T = bentHeight T := by rw [lowerKnot, hc]; ring
  have hτ : timeDist T = bend 0 (1 / 8) (timeHeight r z.1) (1 / 4) (timeDist z.2) :=
    abs_timeBend_sub_round (by norm_num) (by norm_num) (by linarith) (by linarith) z.2
  rw [hK, ← bend_le_knot_iff (x := timeDist z.2) (b := timeHeight r z.1)
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 1 / 4) (by linarith)
    (by linarith), ← hτ]
  rw [bentHeight, le_max_iff, le_min_iff, timeHeight, hc]
  rcases le_total |z.1.im| (1 / 8) with hy | hy
  · rw [max_eq_left ((min_le_left _ _).trans (by linarith)), mul_zero, sub_zero]
    exact ⟨fun h => ⟨by linarith, h.2⟩, fun h => ⟨Or.inl hy, h.2⟩⟩
  rcases le_total |z.1.im| (1 / 4) with hy' | hy'
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    constructor
    · rintro ⟨h | ⟨-, h⟩, h'⟩ <;> exact ⟨hy', by linarith⟩
    · rintro ⟨-, h⟩
      exact ⟨Or.inr ⟨hy', by linarith⟩, by linarith⟩
  · constructor
    · rintro ⟨h | ⟨h, h'⟩, h''⟩
      · linarith
      · have e : |z.1.im| = 1 / 4 := le_antisymm h hy'
        rw [e] at h' ⊢
        refine ⟨le_rfl, ?_⟩
        norm_num
        linarith
    · rintro ⟨h, h'⟩
      have e : |z.1.im| = 1 / 4 := le_antisymm h hy'
      rw [e] at h' ⊢
      norm_num at h'
      exact ⟨Or.inr ⟨le_rfl, by linarith⟩, by linarith⟩

/-- **At the time of the coupon the second map undoes the first.** -/
theorem lowerMove_spreadMove {r : ℕ} {z : ℂ × ℝ} (h : timeDist z.2 = 0) :
    lowerMove r (spreadMove r z) = z := by
  have hu : z.2 - round z.2 = 0 := abs_eq_zero.1 h
  have hc : chamfer z.2 = 0 := by rw [chamfer_of_le (by rw [h]; norm_num), h, zero_div]
  obtain ⟨b₁, b₂⟩ := spreadKnot_mem r z.1.re z.2
  rw [hc, sub_zero] at b₁
  obtain ⟨e₁, e₂⟩ := spreadMove_zero (r := r) h
  have hT : timeBend (1 / 8) (timeHeight r (spreadMove r z).1) z.2 = z.2 := by
    rw [timeBend, hu, oddBend_of_abs_le (by norm_num) (by simp), add_zero]
    linarith
  have hK : lowerKnot r z.1.re z.2 = spreadKnot r z.1.re z.2 := by
    rw [lowerKnot, spreadKnot, hc, fade_of_le (by rw [h]; norm_num), bentHeight, h]
    norm_num
    ring
  rw [lowerMove_apply]
  simp only [spreadMove_snd, hT, e₁, hK, e₂]
  rw [oddBend_oddBend (by norm_num) (by norm_num) (by linarith) (by linarith) (by norm_num),
    re_add_im]

end FieldTheoryResults.CutExterior
