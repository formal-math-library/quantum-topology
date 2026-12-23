import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Times of frames of rising sheets are contractible

At a place of a sheet with first coordinate `x` of slopes `p` and `r` the times of a frame, with
last times `b`, are good when their determinant is positive, `b` avoids the downward ray and,
where `x` is zero, the second vector points to the positive side and `b` is on the side of a good
frame.  Such times are moved in three steps to the unit ones, by a formula continuous in all data:
the first times to a choice depending on `b` alone, `b` linearly to its unit value, and then the
first times to theirs.

## Main definitions

* `CobordismProgram.Walls.Planar.IsGoodTimes x p r A`: good times.
* `CobordismProgram.Walls.Planar.timesPath`: the path to the unit times.

## Main results

* `CobordismProgram.Walls.Planar.isGoodTimes_timesPath`: it stays among the good times.
-/

open Set

noncomputable section

namespace CobordismProgram.Walls.Planar

/-- Good times of a frame at a place where the first coordinate is `x`, with slopes `p` and `r`:
`A i j` is the time `j` of the vector `i`. -/
structure IsGoodTimes (x p r : ℝ) (A : Fin 2 → Fin 2 → ℝ) : Prop where
  /-- The determinant is positive. -/
  det_pos : 0 < A 0 0 * A 1 1 - A 1 0 * A 0 1
  /-- The last times avoid the downward ray. -/
  upper : A 0 1 ≠ 0 ∨ 0 < A 1 1
  /-- On the wall the second vector points inwards. -/
  inward : x = 0 → 0 < A 1 0 * p + A 1 1 * r
  /-- On the wall the frame is good. -/
  good : x = 0 → 0 < A 1 1 ∨ A 0 1 * p < 0

variable {x p r : ℝ}

/-- A bound below for the size of what makes first times admissible with given last times. -/
def timesMargin (x p r : ℝ) (b : Fin 2 → ℝ) : ℝ :=
  p ^ 2 * b 1 ^ 2 + max 0 (b 1 * r - b 0 * p) + |x|

/-- How far along the choice of first times goes. -/
def timesReach (x p r : ℝ) (b : Fin 2 → ℝ) : ℝ :=
  (|b 1 * r - b 0 * p| + 1) / timesMargin x p r b

/-- First times which go with given last times. -/
def freeTimes (x p r : ℝ) (b : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![b 1 + timesReach x p r b * (b 1 * max (b 0 * p) 0),
    -b 0 + timesReach x p r b * (p * b 1 ^ 2)]

/-- Last times which are those of good times. -/
def IsGoodLastTimes (x p : ℝ) (b : Fin 2 → ℝ) : Prop :=
  (b 0 ≠ 0 ∨ 0 < b 1) ∧ (x = 0 → 0 < b 1 ∨ b 0 * p < 0)

/-- The margin is positive at good last times. -/
theorem timesMargin_pos (hr : x = 0 → 0 < r) {b : Fin 2 → ℝ} (hb : IsGoodLastTimes x p b) :
    0 < timesMargin x p r b := by
  have h₁ : 0 ≤ p ^ 2 * b 1 ^ 2 := by positivity
  have h₂ : 0 ≤ max 0 (b 1 * r - b 0 * p) := le_max_left _ _
  by_cases hx : x = 0
  · subst hx
    simp only [timesMargin, abs_zero, add_zero]
    by_cases hm : 0 < b 1 * r - b 0 * p
    · linarith [le_max_right 0 (b 1 * r - b 0 * p)]
    · have hb₁ : b 1 ≠ 0 := fun e ↦ hm (by
        rcases hb.2 rfl with h | h
        · linarith
        · rw [e, zero_mul]
          linarith)
      have hp : p ≠ 0 := fun e ↦ hm (by
        rcases hb.2 rfl with h | h
        · rw [e, mul_zero, sub_zero]
          exact mul_pos h (hr rfl)
        · rw [e, mul_zero] at h
          exact absurd h (lt_irrefl 0))
      have : 0 < p ^ 2 * b 1 ^ 2 := by positivity
      linarith
  · have := abs_pos.2 hx
    simp only [timesMargin]
    linarith

/-- The chosen first times with their last times are good. -/
theorem isGoodTimes_freeTimes (hr : x = 0 → 0 < r) {b : Fin 2 → ℝ}
    (hb : IsGoodLastTimes x p b) :
    IsGoodTimes x p r ![![freeTimes x p r b 0, b 0], ![freeTimes x p r b 1, b 1]] := by
  have hm := timesMargin_pos hr hb
  have ht : 0 < timesReach x p r b := div_pos (by positivity) hm
  refine ⟨?_, by simpa using hb.1, fun hx ↦ ?_, fun hx ↦ by simpa using hb.2 hx⟩
  · have h₁ : 0 < b 0 ^ 2 + b 1 ^ 2 := by
      rcases hb.1 with h | h <;> positivity
    have h₂ : 0 ≤ timesReach x p r b * b 1 ^ 2 * (max (b 0 * p) 0 - b 0 * p) :=
      mul_nonneg (mul_nonneg ht.le (sq_nonneg _)) (sub_nonneg.2 (le_max_left _ _))
    simp [freeTimes]
    linarith
  · subst hx
    simp [freeTimes]
    rcases le_or_gt (b 1 * r - b 0 * p) 0 with h | h
    · have hM : timesMargin 0 p r b = p ^ 2 * b 1 ^ 2 := by
        simp [timesMargin, max_eq_left h]
      have e : timesReach 0 p r b * (p ^ 2 * b 1 ^ 2) = |b 1 * r - b 0 * p| + 1 := by
        rw [← hM]
        exact div_mul_cancel₀ _ hm.ne'
      rw [abs_of_nonpos h] at e
      linarith
    · nlinarith [mul_nonneg ht.le (mul_nonneg (sq_nonneg p) (sq_nonneg (b 1)))]

/-- Good times have good last times. -/
theorem IsGoodTimes.isGoodLastTimes {A : Fin 2 → Fin 2 → ℝ} (h : IsGoodTimes x p r A) :
    IsGoodLastTimes x p ![A 0 1, A 1 1] :=
  ⟨by simpa using h.upper, fun hx ↦ by simpa using h.good hx⟩

/-- With fixed last times the first times of good times form a convex set. -/
theorem IsGoodTimes.combine {A B : Fin 2 → Fin 2 → ℝ} (hA : IsGoodTimes x p r A)
    (hB : IsGoodTimes x p r B) (he₀ : A 0 1 = B 0 1) (he₁ : A 1 1 = B 1 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsGoodTimes x p r ![![(1 - u) * A 0 0 + u * B 0 0, A 0 1],
      ![(1 - u) * A 1 0 + u * B 1 0, A 1 1]] where
  det_pos := by
    have h := convex_Ioi (0 : ℝ) hA.det_pos hB.det_pos (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u)
    simp only [mem_Ioi, smul_eq_mul, he₀, he₁] at h ⊢
    simp
    linarith
  upper := by simpa using hA.upper
  inward hx := by
    have h := convex_Ioi (0 : ℝ) (hA.inward hx) (hB.inward hx) (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 u)
    simp only [mem_Ioi, smul_eq_mul, he₀, he₁] at h ⊢
    simp
    linarith
  good hx := by simpa using hA.good hx

/-- Good last times move linearly to the unit ones. -/
theorem IsGoodLastTimes.combine {b : Fin 2 → ℝ} (h : IsGoodLastTimes x p b) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsGoodLastTimes x p ![(1 - u) * b 0, (1 - u) * b 1 + u] := by
  rcases hu.2.eq_or_lt with rfl | hlt
  · simp [IsGoodLastTimes]
  have hu' : 0 < 1 - u := sub_pos.2 hlt
  refine ⟨h.1.imp (fun hb ↦ by simpa using mul_ne_zero hu'.ne' hb)
    fun hb ↦ by simpa using add_pos_of_pos_of_nonneg (mul_pos hu' hb) hu.1,
    fun hx ↦ (h.2 hx).imp
      (fun hb ↦ by simpa using add_pos_of_pos_of_nonneg (mul_pos hu' hb) hu.1)
      fun hb ↦ by simpa [mul_assoc] using mul_neg_of_pos_of_neg hu' hb⟩

/-- The amount of one of three stages. -/
def stageAmount (i : ℕ) (u : ℝ) : ℝ := projIcc 0 1 zero_le_one (3 * u - i)

/-- An amount is between none and all. -/
theorem stageAmount_mem (i : ℕ) (u : ℝ) : stageAmount i u ∈ Icc (0 : ℝ) 1 :=
  (projIcc 0 1 zero_le_one (3 * u - i)).2

/-- A stage which has begun has the earlier ones finished. -/
theorem stageAmount_eq_one {i j : ℕ} (hij : i < j) {u : ℝ} (h : 0 < stageAmount j u) :
    stageAmount i u = 1 := by
  have hj : ¬3 * u - j ≤ 0 := fun hle ↦ by
    rw [stageAmount, projIcc_of_le_left _ hle] at h
    exact lt_irrefl 0 h
  have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  rw [stageAmount, projIcc_of_right_le _ (by linarith [not_le.1 hj])]

/-- The last times along the path. -/
def pathLast (u : ℝ) (A : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 - stageAmount 1 u) * A 0 1, (1 - stageAmount 1 u) * A 1 1 + stageAmount 1 u]

/-- The first times along the path. -/
def pathFirst (x p r u : ℝ) (A : Fin 2 → Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (1 - stageAmount 0 u) * A i 0 + stageAmount 0 u *
    ((1 - stageAmount 2 u) * freeTimes x p r (pathLast u A) i +
      stageAmount 2 u * (if i = 0 then 1 else 0))

/-- **The path of times to the unit ones.** -/
def timesPath (x p r u : ℝ) (A : Fin 2 → Fin 2 → ℝ) : Fin 2 → Fin 2 → ℝ :=
  ![![pathFirst x p r u A 0, pathLast u A 0], ![pathFirst x p r u A 1, pathLast u A 1]]

/-- **The path stays among good times.** -/
theorem isGoodTimes_timesPath (hr : x = 0 → 0 < r) {A : Fin 2 → Fin 2 → ℝ}
    (hA : IsGoodTimes x p r A) (u : ℝ) : IsGoodTimes x p r (timesPath x p r u A) := by
  have hb : IsGoodLastTimes x p (pathLast u A) := by
    simpa [pathLast] using hA.isGoodLastTimes.combine (stageAmount_mem 1 u)
  have hfree := isGoodTimes_freeTimes hr hb
  rcases (stageAmount_mem 2 u).1.eq_or_lt with h₂ | h₂
  · rcases (stageAmount_mem 1 u).1.eq_or_lt with h₁ | h₁
    · have := hA.combine hfree (by simp [pathLast, ← h₁]) (by simp [pathLast, ← h₁])
        (stageAmount_mem 0 u)
      simpa [timesPath, pathFirst, pathLast, ← h₁, ← h₂] using this
    · simpa [timesPath, pathFirst, stageAmount_eq_one zero_lt_one h₁, ← h₂] using hfree
  · have h₀ := stageAmount_eq_one (show 0 < 2 by omega) h₂
    have h₁ := stageAmount_eq_one one_lt_two h₂
    have hone : IsGoodTimes x p r ![![1, 0], ![0, 1]] :=
      ⟨by simp, by simp, fun hx ↦ by simpa using hr hx, fun _ ↦ by simp⟩
    have := hfree.combine hone (by simp [pathLast, h₁]) (by simp [pathLast, h₁])
      (stageAmount_mem 2 u)
    simpa [timesPath, pathFirst, pathLast, h₀, h₁] using this

/-- The path starts at the times. -/
theorem timesPath_zero (A : Fin 2 → Fin 2 → ℝ) : timesPath x p r 0 A = A := by
  have h : ∀ i : ℕ, stageAmount i 0 = 0 := fun i ↦ by
    rw [stageAmount, projIcc_of_le_left _ (by simp)]
  funext i j
  fin_cases i <;> fin_cases j <;> simp [timesPath, pathFirst, pathLast, h]

/-- The path ends at the unit times. -/
theorem timesPath_one (A : Fin 2 → Fin 2 → ℝ) :
    timesPath x p r 1 A = fun i ↦ Pi.single i 1 := by
  have h : ∀ i : ℕ, i ≤ 2 → stageAmount i 1 = 1 := fun i hi ↦ by
    have : (i : ℝ) ≤ 2 := by exact_mod_cast hi
    rw [stageAmount, projIcc_of_right_le _ (by linarith)]
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [timesPath, pathFirst, pathLast, h 0 (by omega), h 1 (by omega), h 2 le_rfl]

/-- The path is continuous at good data. -/
theorem continuousOn_timesPath {X : Type*} [TopologicalSpace X] {s : Set X}
    {x p r u : X → ℝ} {A : X → Fin 2 → Fin 2 → ℝ} (hx : ContinuousOn x s)
    (hp : ContinuousOn p s) (hr : ContinuousOn r s) (hu : ContinuousOn u s)
    (hA : ContinuousOn A s) (hpos : ∀ y ∈ s, x y = 0 → 0 < r y)
    (hgood : ∀ y ∈ s, IsGoodTimes (x y) (p y) (r y) (A y)) :
    ContinuousOn (fun y ↦ timesPath (x y) (p y) (r y) (u y) (A y)) s := by
  have hA' : ∀ i j, ContinuousOn (fun y ↦ A y i j) s := fun i j ↦
    continuousOn_pi.1 (continuousOn_pi.1 hA i) j
  have hst : ∀ i : ℕ, ContinuousOn (fun y ↦ stageAmount i (u y)) s := fun i ↦
    (continuous_subtype_val.comp continuous_projIcc).comp_continuousOn
      (((continuousOn_const (c := (3 : ℝ))).mul hu).sub continuousOn_const)
  have hlast : ∀ i, ContinuousOn (fun y ↦ pathLast (u y) (A y) i) s := Fin.forall_fin_two.2
    ⟨(continuousOn_const.sub (hst 1)).mul (hA' 0 1),
      ((continuousOn_const.sub (hst 1)).mul (hA' 1 1)).add (hst 1)⟩
  have hreach : ContinuousOn
      (fun y ↦ timesReach (x y) (p y) (r y) (pathLast (u y) (A y))) s := by
    have hd := ((hlast 1).mul hr).sub ((hlast 0).mul hp)
    refine ((hd.abs).add continuousOn_const).div ?_ fun y hy ↦ (timesMargin_pos (hpos y hy)
      (by simpa [pathLast] using
        (hgood y hy).isGoodLastTimes.combine (stageAmount_mem 1 (u y)))).ne'
    exact (((hp.pow 2).mul ((hlast 1).pow 2)).add
      (continuous_max.comp_continuousOn (continuousOn_const.prodMk hd))).add hx.abs
  have hfree : ∀ i, ContinuousOn
      (fun y ↦ freeTimes (x y) (p y) (r y) (pathLast (u y) (A y)) i) s := Fin.forall_fin_two.2
    ⟨(hlast 1).add (hreach.mul ((hlast 1).mul (continuous_max.comp_continuousOn
      (((hlast 0).mul hp).prodMk continuousOn_const)))),
      (hlast 0).neg.add (hreach.mul (hp.mul ((hlast 1).pow 2)))⟩
  have hfirst : ∀ i, ContinuousOn (fun y ↦ pathFirst (x y) (p y) (r y) (u y) (A y) i) s :=
    fun i ↦ ((continuousOn_const.sub (hst 0)).mul (hA' i 0)).add ((hst 0).mul
      (((continuousOn_const.sub (hst 2)).mul (hfree i)).add ((hst 2).mul continuousOn_const)))
  exact continuousOn_pi.2 (Fin.forall_fin_two.2
    ⟨continuousOn_pi.2 (Fin.forall_fin_two.2 ⟨hfirst 0, hlast 0⟩),
      continuousOn_pi.2 (Fin.forall_fin_two.2 ⟨hfirst 1, hlast 1⟩)⟩)

end CobordismProgram.Walls.Planar
