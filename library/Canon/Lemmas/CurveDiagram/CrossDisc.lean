import Canon.Skein.Bracelet.Basic
import Canon.Lemmas.CurveDiagram.CrossedArcs
import Canon.Lemmas.CurveDiagram.ResolvedArcs

/-!
# The reduction disc at the crossing of the crossed arcs

The two diameters of the unit disc (`CurveDiagram.crossedArcs`) cross at the centre. We give a
reduction disc at this crossing in which the crossed arcs show the crossing picture and the two
resolutions `CurveDiagram.resolvedArcs` show the two smoothing pictures, so that each resolution
replaces the crossing by a smoothing.

Write `ρ` for the turn profile. A resolution runs along the curve `t ↦ ρ(-t) + ρ(t) u`, `u = ± i`,
and its negative. The disc is `x + i y ↦ β(x) + i β(y)` for an odd, continuous, injective function
`β` on `[-1, 1]`, chosen such that the arc of the circle of radius `1` about `1 + u` in the open
unit disc goes to the part `-1 < t < 1` of that curve.

* `CurveDiagram.turnRatio` : the ratio `τ(c) = (√(1 - c²) - c) / (√(1 - c²) + c)`.
* `CurveDiagram.turnCoord` : the coordinate change `β`, with `β(x) = ρ(τ(1 - x))` on `[0, 1]`.
* `CurveDiagram.crossDisc` : the reduction disc `x + i y ↦ β(x) + i β(y)`.
* `CurveDiagram.replaces_crossedArcs_pos`, `CurveDiagram.replaces_crossedArcs_neg` : in this disc
  the two resolutions replace the crossing picture by the two smoothing pictures.
-/

open Set Topology Complex
open scoped Manifold ContDiff

namespace CurveDiagram

/-! ### The turn profile -/

/-- The turn profile vanishes at `-1`. -/
theorem turnProfile_neg_one : turnProfile (-1) = 0 := turnProfile_of_le le_rfl

/-- The turn profile is monotone. -/
theorem monotone_turnProfile : Monotone turnProfile := by
  intro a b hab
  rcases le_or_gt a (-1) with h | h
  · rw [turnProfile_of_le h]
    exact turnProfile_nonneg b
  · exact strictMonoOn_turnProfile.monotoneOn (mem_Ici.2 h.le) (mem_Ici.2 (h.le.trans hab)) hab

/-- The value `ρ(1)` of the turn profile is less than `ρ(2) = 1`. -/
theorem turnProfile_one_lt_one : turnProfile 1 < 1 := by
  have h : turnProfile 1 < turnProfile 2 :=
    strictMonoOn_turnProfile (by norm_num) (by norm_num) (by norm_num)
  rwa [turnProfile_two] at h

/-- The value `ρ(1)` of the turn profile is positive. -/
theorem turnProfile_one_pos : 0 < turnProfile 1 := turnProfile_pos (by norm_num)

/-- Every number between `ρ(1)` and `ρ(2) = 1` is a value of the turn profile on `[1, 2]`. -/
theorem exists_turnProfile_eq {p : ℝ} (hp : p ∈ Icc (turnProfile 1) 1) :
    ∃ s ∈ Icc (1 : ℝ) 2, turnProfile s = p := by
  have h := intermediate_value_Icc (show (1 : ℝ) ≤ 2 by norm_num)
    contDiff_turnProfile.continuous.continuousOn
  rw [turnProfile_two] at h
  exact h hp

/-! ### The ratio of the coordinates of a point of the unit circle -/

/-- The ratio `τ(c) = (√(1 - c²) - c) / (√(1 - c²) + c)`: for a point `(c, s)` of the unit circle
in the closed first quadrant it is `(s - c) / (s + c)`, which falls from `1` to `-1` as `c` runs
from `0` to `1`. -/
noncomputable def turnRatio (c : ℝ) : ℝ := (√(1 - c ^ 2) - c) / (√(1 - c ^ 2) + c)

/-- For `0 ≤ c ≤ 1` the sum `√(1 - c²) + c` is at least `1`. -/
theorem one_le_sqrt_add {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : 1 ≤ √(1 - c ^ 2) + c := by
  have hs := Real.sqrt_nonneg (1 - c ^ 2)
  have h2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  by_contra h
  push Not at h
  nlinarith [mul_nonneg hs hc.1, mul_nonneg (add_nonneg hs hc.1) (sub_nonneg.2 h.le)]

/-- The number `√(1 - c²)` lies in `[0, 1]`. -/
theorem sqrt_one_sub_sq_mem_Icc (c : ℝ) : √(1 - c ^ 2) ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.2 (by nlinarith [sq_nonneg c])⟩

/-- The ratio at `c = 0`, the point `(0, 1)` of the circle, is `1`. -/
theorem turnRatio_zero : turnRatio 0 = 1 := by simp [turnRatio]

/-- The ratio at `c = 1`, the point `(1, 0)` of the circle, is `-1`. -/
theorem turnRatio_one : turnRatio 1 = -1 := by simp [turnRatio]

/-- The ratio `τ(c)` lies in `[-1, 1]` for `0 ≤ c ≤ 1`. -/
theorem turnRatio_mem_Icc {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) : turnRatio c ∈ Icc (-1 : ℝ) 1 := by
  have hs := Real.sqrt_nonneg (1 - c ^ 2)
  have hd : 0 < √(1 - c ^ 2) + c := lt_of_lt_of_le one_pos (one_le_sqrt_add hc)
  rw [turnRatio, mem_Icc, le_div_iff₀ hd, div_le_one hd]
  constructor <;> linarith [hc.1]

/-- Exchanging the two coordinates of a point of the unit circle changes the sign of the
ratio. -/
theorem turnRatio_sqrt {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    turnRatio (√(1 - c ^ 2)) = -turnRatio c := by
  have h2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  rw [turnRatio, turnRatio, h2, sub_sub_cancel, Real.sqrt_sq hc.1, ← neg_div, neg_sub, add_comm]

/-- The ratio `τ` is injective on `[0, 1]`. -/
theorem injOn_turnRatio : InjOn turnRatio (Icc (0 : ℝ) 1) := by
  intro c hc c' hc' h
  have h2 : √(1 - c ^ 2) ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith [hc.1, hc.2])
  have h2' : √(1 - c' ^ 2) ^ 2 = 1 - c' ^ 2 := Real.sq_sqrt (by nlinarith [hc'.1, hc'.2])
  have hd : 0 < √(1 - c ^ 2) + c := lt_of_lt_of_le one_pos (one_le_sqrt_add hc)
  have hd' : 0 < √(1 - c' ^ 2) + c' := lt_of_lt_of_le one_pos (one_le_sqrt_add hc')
  rw [turnRatio, turnRatio, div_eq_div_iff hd.ne' hd'.ne'] at h
  have h3 : √(1 - c ^ 2) * c' = √(1 - c' ^ 2) * c := by linarith
  have h4 := congrArg (· ^ 2) h3
  simp only [mul_pow, h2, h2'] at h4
  exact (sq_eq_sq₀ hc.1 hc'.1).1 (by linear_combination (-1 : ℝ) * h4)

/-- The ratio `τ` is continuous on `[0, 1]`. -/
theorem continuousOn_turnRatio : ContinuousOn turnRatio (Icc (0 : ℝ) 1) := by
  have h1 : Continuous fun c : ℝ => √(1 - c ^ 2) := by fun_prop
  exact ContinuousOn.div (h1.sub continuous_id).continuousOn (h1.add continuous_id).continuousOn
    fun c hc => (lt_of_lt_of_le one_pos (one_le_sqrt_add hc)).ne'

/-! ### The coordinate change -/

/-- The coordinate change of the reduction disc: the odd function with
`β(x) = ρ((√(1 - c²) - c) / (√(1 - c²) + c))`, `c = 1 - x`, for `0 ≤ x ≤ 1`. -/
noncomputable def turnCoord (x : ℝ) : ℝ :=
  if 0 ≤ x then
    turnProfile ((√(1 - (1 - x) ^ 2) - (1 - x)) / (√(1 - (1 - x) ^ 2) + (1 - x)))
  else
    -turnProfile ((√(1 - (1 + x) ^ 2) - (1 + x)) / (√(1 - (1 + x) ^ 2) + (1 + x)))

/-- The coordinate change at `x ≥ 0` is `ρ(τ(1 - x))`. -/
theorem turnCoord_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    turnCoord x = turnProfile (turnRatio (1 - x)) := if_pos hx

/-- The coordinate change at `x < 0` is `-ρ(τ(1 + x))`. -/
theorem turnCoord_of_neg {x : ℝ} (hx : x < 0) :
    turnCoord x = -turnProfile (turnRatio (1 + x)) := if_neg (not_le.2 hx)

/-- The coordinate change fixes `0`. -/
theorem turnCoord_zero : turnCoord 0 = 0 := by
  rw [turnCoord_of_nonneg le_rfl, sub_zero, turnRatio_one, turnProfile_neg_one]

/-- The coordinate change maps `1` to `ρ(1)`. -/
theorem turnCoord_one : turnCoord 1 = turnProfile 1 := by
  rw [turnCoord_of_nonneg zero_le_one, sub_self, turnRatio_zero]

/-- The coordinate change is an odd function. -/
theorem turnCoord_neg (x : ℝ) : turnCoord (-x) = -turnCoord x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [turnCoord_of_nonneg (by linarith), turnCoord_of_neg h, neg_neg, sub_neg_eq_add]
  · simp [turnCoord_zero]
  · rw [turnCoord_of_nonneg h.le, turnCoord_of_neg (by linarith), ← sub_eq_add_neg]

/-- On `[0, 1]` the coordinate change is at most `ρ(1)`. -/
theorem turnCoord_le {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : turnCoord x ≤ turnProfile 1 := by
  rw [turnCoord_of_nonneg hx.1]
  exact monotone_turnProfile (turnRatio_mem_Icc ⟨by linarith [hx.2], by linarith [hx.1]⟩).2

/-- The coordinate change is positive on `(0, 1]`. -/
theorem turnCoord_pos {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 < turnCoord x := by
  rw [turnCoord_of_nonneg hx.1.le]
  have hc : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  refine turnProfile_pos (lt_of_le_of_ne (turnRatio_mem_Icc hc).1 fun h => ?_)
  have := injOn_turnRatio hc (right_mem_Icc.2 zero_le_one) (h.symm.trans turnRatio_one.symm)
  linarith [hx.1]

/-- The coordinate change is negative on `[-1, 0)`. -/
theorem turnCoord_lt_zero {x : ℝ} (hx : x ∈ Ico (-1 : ℝ) 0) : turnCoord x < 0 := by
  have h := turnCoord_pos (x := -x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [turnCoord_neg] at h
  linarith

/-- On `[-1, 1]` the coordinate change keeps the sign. -/
theorem turnCoord_nonneg_iff {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : 0 ≤ turnCoord x ↔ 0 ≤ x := by
  constructor
  · intro h
    by_contra h'
    exact absurd (turnCoord_lt_zero ⟨hx.1, not_le.1 h'⟩) (not_lt.2 h)
  · intro h
    rw [turnCoord_of_nonneg h]
    exact turnProfile_nonneg _

/-- The coordinate change is injective on `[0, 1]`. -/
theorem injOn_turnCoord_Icc_zero_one : InjOn turnCoord (Icc (0 : ℝ) 1) := by
  intro x hx y hy h
  rw [turnCoord_of_nonneg hx.1, turnCoord_of_nonneg hy.1] at h
  have hcx : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcy : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have := injOn_turnRatio hcx hcy
    (strictMonoOn_turnProfile.injOn (turnRatio_mem_Icc hcx).1 (turnRatio_mem_Icc hcy).1 h)
  linarith

/-- The coordinate change is injective on `[-1, 1]`. -/
theorem injOn_turnCoord : InjOn turnCoord (Icc (-1 : ℝ) 1) := by
  intro x hx y hy h
  rcases le_or_gt 0 x with hx0 | hx0 <;> rcases le_or_gt 0 y with hy0 | hy0
  · exact injOn_turnCoord_Icc_zero_one ⟨hx0, hx.2⟩ ⟨hy0, hy.2⟩ h
  · have h1 := (turnCoord_nonneg_iff hx).2 hx0
    have h2 := turnCoord_lt_zero ⟨hy.1, hy0⟩
    linarith
  · have h1 := (turnCoord_nonneg_iff hy).2 hy0
    have h2 := turnCoord_lt_zero ⟨hx.1, hx0⟩
    linarith
  · have h1 : turnCoord (-x) = turnCoord (-y) := by rw [turnCoord_neg, turnCoord_neg, h]
    have := injOn_turnCoord_Icc_zero_one ⟨by linarith, by linarith [hx.1]⟩
      ⟨by linarith, by linarith [hy.1]⟩ h1
    linarith

/-- On `[-1, 1]` the coordinate change vanishes at `0` only. -/
theorem turnCoord_eq_zero_iff {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : turnCoord x = 0 ↔ x = 0 :=
  ⟨fun h => injOn_turnCoord hx ⟨by norm_num, by norm_num⟩ (h.trans turnCoord_zero.symm),
    fun h => h ▸ turnCoord_zero⟩

/-- On `[-1, 1]` the coordinate change is bounded by `ρ(1)`. -/
theorem abs_turnCoord_le {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |turnCoord x| ≤ turnProfile 1 := by
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg ((turnCoord_nonneg_iff hx).2 h)]
    exact turnCoord_le ⟨h, hx.2⟩
  · rw [abs_of_neg (turnCoord_lt_zero ⟨hx.1, h⟩), ← turnCoord_neg]
    exact turnCoord_le ⟨by linarith, by linarith [hx.1]⟩

/-- The coordinate change is continuous on `[-1, 1]`. -/
theorem continuousOn_turnCoord : ContinuousOn turnCoord (Icc (-1 : ℝ) 1) := by
  have h1 : ContinuousOn turnCoord (Icc (0 : ℝ) 1) := by
    have h : ContinuousOn (fun x : ℝ => turnProfile (turnRatio (1 - x))) (Icc (0 : ℝ) 1) :=
      contDiff_turnProfile.continuous.comp_continuousOn
        (continuousOn_turnRatio.comp (continuous_const.sub continuous_id).continuousOn
          fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    exact h.congr fun x hx => turnCoord_of_nonneg hx.1
  have h2 : ContinuousOn turnCoord (Icc (-1 : ℝ) 0) := by
    have h : ContinuousOn (fun x : ℝ => -turnCoord (-x)) (Icc (-1 : ℝ) 0) :=
      (h1.comp continuous_neg.continuousOn
        fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩).neg
    exact h.congr fun x _ => by simp only [turnCoord_neg, neg_neg]
  have h3 := h2.union_of_isClosed h1 isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)] at h3

/-- Every number of absolute value less than `ρ(1)` is a value of the coordinate change on the
open interval `(-1, 1)`. -/
theorem exists_turnCoord_eq {p : ℝ} (hp : |p| < turnProfile 1) :
    ∃ x : ℝ, |x| < 1 ∧ turnCoord x = p := by
  have h := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num) continuousOn_turnCoord
  rw [turnCoord_neg, turnCoord_one] at h
  obtain ⟨x, hx, rfl⟩ := h ⟨(abs_lt.1 hp).1.le, (abs_lt.1 hp).2.le⟩
  refine ⟨x, abs_lt.2 ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩, rfl⟩
  · rintro rfl
    rw [turnCoord_neg, turnCoord_one, abs_neg, abs_of_pos turnProfile_one_pos] at hp
    exact lt_irrefl _ hp
  · rintro rfl
    rw [turnCoord_one, abs_of_pos turnProfile_one_pos] at hp
    exact lt_irrefl _ hp

/-! ### The coordinate change and the circle about `(1, 1)` -/

/-- The coordinate change maps the arc of the circle of radius `1` about `(1, 1)` in the unit
square into the curve `t ↦ (ρ(-t), ρ(t))`. -/
theorem exists_turnCoord_eq_of_circle {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (h : (1 - x) ^ 2 + (1 - y) ^ 2 = 1) :
    ∃ t ∈ Icc (-1 : ℝ) 1, turnCoord x = turnProfile (-t) ∧ turnCoord y = turnProfile t := by
  have hcx : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hy' : 1 - y = √(1 - (1 - x) ^ 2) := by
    rw [← Real.sqrt_sq (show 0 ≤ 1 - y by linarith [hy.2])]
    congr 1
    linarith
  refine ⟨turnRatio (1 - y), turnRatio_mem_Icc ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_,
    turnCoord_of_nonneg hy.1⟩
  rw [turnCoord_of_nonneg hx.1, hy', turnRatio_sqrt hcx, neg_neg]

/-- Every point `(ρ(-t), ρ(t))` with `-1 < t < 1` is the image under the coordinate change of
a point of the open unit disc. -/
theorem exists_sq_add_sq_lt_one_turnCoord_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 < 1 ∧ turnCoord x = turnProfile (-t) ∧
      turnCoord y = turnProfile t := by
  obtain ⟨a, ha, hat⟩ : ∃ a ∈ Icc (0 : ℝ) 1, turnRatio a = -t := by
    have h := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) continuousOn_turnRatio
    rw [turnRatio_zero, turnRatio_one] at h
    exact h ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 : √(1 - a ^ 2) ^ 2 = 1 - a ^ 2 := Real.sq_sqrt (by nlinarith [ha.1, ha.2])
  have hs1 := (sqrt_one_sub_sq_mem_Icc a).2
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha.1 ?_
    rintro rfl
    rw [turnRatio_zero] at hat
    linarith [ht.1]
  have ha1 : a < 1 := by
    refine lt_of_le_of_ne ha.2 ?_
    rintro rfl
    rw [turnRatio_one] at hat
    linarith [ht.2]
  have hs : 0 < √(1 - a ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  have h1 : 1 < a + √(1 - a ^ 2) := by
    by_contra h
    push Not at h
    nlinarith [mul_pos ha0 hs, mul_nonneg (add_pos ha0 hs).le (sub_nonneg.2 h)]
  refine ⟨1 - a, 1 - √(1 - a ^ 2), ?_, ?_, ?_⟩
  · have h3 : (1 - a) ^ 2 + (1 - √(1 - a ^ 2)) ^ 2 = 3 - 2 * a - 2 * √(1 - a ^ 2) := by
      linear_combination h2
    linarith
  · rw [turnCoord_of_nonneg (by linarith), sub_sub_cancel, hat]
  · rw [turnCoord_of_nonneg (by linarith), sub_sub_cancel, turnRatio_sqrt ha, hat, neg_neg]

/-- A point of the open unit disc in the closed first quadrant that the coordinate change maps
to a point `(ρ(-t), ρ(t))` lies on the circle of radius `1` about `(1, 1)`. -/
theorem circle_of_turnCoord_eq {x y t : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hxy : x ^ 2 + y ^ 2 < 1) (h1 : turnCoord x = turnProfile (-t))
    (h2 : turnCoord y = turnProfile t) : (1 - x) ^ 2 + (1 - y) ^ 2 = 1 := by
  have hcx : 1 - x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hcy : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hx1 : x ≠ 1 := by
    rintro rfl
    nlinarith [sq_nonneg y]
  have hy1 : y ≠ 1 := by
    rintro rfl
    nlinarith [sq_nonneg x]
  have ht1 : t < 1 := by
    by_contra h
    have h3 : turnCoord y = turnCoord 1 :=
      le_antisymm (by rw [turnCoord_one]; exact turnCoord_le hy)
        (by rw [turnCoord_one, h2]; exact monotone_turnProfile (not_lt.1 h))
    exact hy1 (injOn_turnCoord_Icc_zero_one hy ⟨zero_le_one, le_rfl⟩ h3)
  have ht2 : -1 < t := by
    by_contra h
    have h3 : turnCoord x = turnCoord 1 :=
      le_antisymm (by rw [turnCoord_one]; exact turnCoord_le hx)
        (by rw [turnCoord_one, h1]; exact monotone_turnProfile (by linarith [not_lt.1 h]))
    exact hx1 (injOn_turnCoord_Icc_zero_one hx ⟨zero_le_one, le_rfl⟩ h3)
  rw [turnCoord_of_nonneg hx.1] at h1
  rw [turnCoord_of_nonneg hy.1] at h2
  have e1 : turnRatio (1 - x) = -t :=
    strictMonoOn_turnProfile.injOn (turnRatio_mem_Icc hcx).1 (show (-1 : ℝ) ≤ -t by linarith) h1
  have e2 : turnRatio (1 - y) = t :=
    strictMonoOn_turnProfile.injOn (turnRatio_mem_Icc hcy).1 ht2.le h2
  have e3 : turnRatio (1 - y) = turnRatio (√(1 - (1 - x) ^ 2)) := by
    rw [turnRatio_sqrt hcx, e1, e2, neg_neg]
  rw [injOn_turnRatio hcy (sqrt_one_sub_sq_mem_Icc _) e3,
    Real.sq_sqrt (by nlinarith [hcx.1, hcx.2])]
  ring

/-- A point `(x, y)` of the open unit disc has `x` in `[-1, 1]`. -/
theorem mem_Icc_of_sq_add_sq_lt_one {x y : ℝ} (h : x ^ 2 + y ^ 2 < 1) : x ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((sq_le_one_iff_abs_le_one x).1 (by nlinarith [sq_nonneg y]))

/-- The same with the circle of radius `1` about `(1, σ)`, `σ = ± 1`, and the curve
`t ↦ (ρ(-t), σ ρ(t))`. -/
theorem exists_turnCoord_eq_of_circle_sign {σ x y : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hxy : x ^ 2 + y ^ 2 < 1) (h : (x - 1) ^ 2 + (y - σ) ^ 2 = 1) :
    ∃ t ∈ Icc (-2 : ℝ) 2, turnCoord x = turnProfile (-t) ∧ turnCoord y = σ * turnProfile t := by
  have hx : x ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [sq_nonneg (y - σ)], by nlinarith [sq_nonneg y]⟩
  rcases hσ with rfl | rfl
  · have hy : y ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith [sq_nonneg (x - 1)], by nlinarith [sq_nonneg x]⟩
    obtain ⟨t, ht, h1, h2⟩ := exists_turnCoord_eq_of_circle hx hy (by linear_combination h)
    exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h1, by rw [h2, one_mul]⟩
  · have hy : -y ∈ Icc (0 : ℝ) 1 :=
      ⟨by nlinarith [sq_nonneg (x - 1)], by nlinarith [sq_nonneg x]⟩
    obtain ⟨t, ht, h1, h2⟩ := exists_turnCoord_eq_of_circle hx hy (by linear_combination h)
    refine ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, h1, ?_⟩
    rw [← h2, turnCoord_neg]
    ring

/-- Every point `(ρ(-t), σ ρ(t))` with `-1 < t < 1`, `σ = ± 1`, is the image under the coordinate
change of a point of the open unit disc. -/
theorem exists_sq_add_sq_lt_one_turnCoord_eq_sign {σ t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 < 1 ∧ turnCoord x = turnProfile (-t) ∧
      turnCoord y = σ * turnProfile t := by
  obtain ⟨x, y, hxy, h1, h2⟩ := exists_sq_add_sq_lt_one_turnCoord_eq ht
  rcases hσ with rfl | rfl
  · exact ⟨x, y, hxy, h1, by rw [h2, one_mul]⟩
  · refine ⟨x, -y, by rwa [neg_sq], h1, ?_⟩
    rw [turnCoord_neg, h2]
    ring

/-- A point of the open unit disc that the coordinate change maps to a point `(ρ(-t), σ ρ(t))`,
`σ = ± 1`, lies on the circle of radius `1` about `(1, σ)`. -/
theorem circle_of_turnCoord_eq_sign {σ x y t : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hxy : x ^ 2 + y ^ 2 < 1) (h1 : turnCoord x = turnProfile (-t))
    (h2 : turnCoord y = σ * turnProfile t) : (x - 1) ^ 2 + (y - σ) ^ 2 = 1 := by
  have hx1 := mem_Icc_of_sq_add_sq_lt_one hxy
  have hy1 := mem_Icc_of_sq_add_sq_lt_one (show y ^ 2 + x ^ 2 < 1 by linarith)
  have hx : x ∈ Icc (0 : ℝ) 1 :=
    ⟨(turnCoord_nonneg_iff hx1).1 ((turnProfile_nonneg _).trans_eq h1.symm), hx1.2⟩
  rcases hσ with rfl | rfl
  · rw [one_mul] at h2
    have hy : y ∈ Icc (0 : ℝ) 1 :=
      ⟨(turnCoord_nonneg_iff hy1).1 ((turnProfile_nonneg _).trans_eq h2.symm), hy1.2⟩
    linear_combination circle_of_turnCoord_eq hx hy hxy h1 h2
  · have hy1' : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy1.2], by linarith [hy1.1]⟩
    have h2' : turnCoord (-y) = turnProfile t := by
      rw [turnCoord_neg, h2]
      ring
    have hy : -y ∈ Icc (0 : ℝ) 1 :=
      ⟨(turnCoord_nonneg_iff hy1').1 ((turnProfile_nonneg _).trans_eq h2'.symm), hy1'.2⟩
    linear_combination circle_of_turnCoord_eq hx hy (by rwa [neg_sq]) h1 h2'

/-! ### The reduction disc -/

/-- The reduction disc at the crossing of the crossed arcs: `x + i y ↦ β(x) + i β(y)`. -/
noncomputable def crossDisc (z : Metric.closedBall (0 : ℂ) 1) : ℂ :=
  ⟨turnCoord (z : ℂ).re, turnCoord (z : ℂ).im⟩

/-- The real part of a point of the closed unit disc lies in `[-1, 1]`. -/
theorem re_mem_Icc (z : Metric.closedBall (0 : ℂ) 1) : (z : ℂ).re ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))

/-- The imaginary part of a point of the closed unit disc lies in `[-1, 1]`. -/
theorem im_mem_Icc (z : Metric.closedBall (0 : ℂ) 1) : (z : ℂ).im ∈ Icc (-1 : ℝ) 1 :=
  abs_le.1 ((abs_im_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))

/-- The reduction disc is continuous. -/
theorem continuous_crossDisc : Continuous crossDisc := by
  have h1 : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => turnCoord (z : ℂ).re :=
    continuousOn_turnCoord.comp_continuous (continuous_re.comp continuous_subtype_val) re_mem_Icc
  have h2 : Continuous fun z : Metric.closedBall (0 : ℂ) 1 => turnCoord (z : ℂ).im :=
    continuousOn_turnCoord.comp_continuous (continuous_im.comp continuous_subtype_val) im_mem_Icc
  exact equivRealProdCLM.symm.continuous.comp (h1.prodMk h2)

/-- The reduction disc is injective. -/
theorem injective_crossDisc : Function.Injective crossDisc := fun z z' h =>
  Subtype.ext (Complex.ext (injOn_turnCoord (re_mem_Icc z) (re_mem_Icc z') (congrArg re h))
    (injOn_turnCoord (im_mem_Icc z) (im_mem_Icc z') (congrArg im h)))

/-- The reduction disc is an embedding of the closed unit disc. -/
theorem isEmbedding_crossDisc : IsEmbedding crossDisc :=
  haveI : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  (continuous_crossDisc.isClosedEmbedding injective_crossDisc).isEmbedding

/-- No marked point of the crossed arcs lies in the reduction disc. -/
theorem marks_crossDisc :
    (↑({1, -1, I, -I} : Finset ℂ) : Set ℂ) ∩ range crossDisc =
      crossDisc '' {z | (z : ℂ) ∈ (∅ : Set ℂ)} := by
  have hb := turnProfile_one_lt_one
  rw [show {z : Metric.closedBall (0 : ℂ) 1 | (z : ℂ) ∈ (∅ : Set ℂ)} = ∅ from rfl, image_empty,
    eq_empty_iff_forall_notMem]
  rintro w ⟨hw, z, rfl⟩
  have h1 : |(crossDisc z).re| < 1 := (abs_turnCoord_le (re_mem_Icc z)).trans_lt hb
  have h2 : |(crossDisc z).im| < 1 := (abs_turnCoord_le (im_mem_Icc z)).trans_lt hb
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with h | h | h | h
  · rw [h] at h1
    norm_num at h1
  · rw [h] at h1
    norm_num at h1
  · rw [h] at h2
    norm_num at h2
  · rw [h] at h2
    norm_num at h2

/-- A complex number has norm less than `1` when the sum of the squares of its coordinates is
less than `1`. -/
theorem norm_lt_one_iff_sq_add_sq (z : ℂ) : ‖z‖ < 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
  rw [← sq_lt_one_iff₀ (norm_nonneg z), Complex.sq_norm, normSq_apply, sq, sq]

/-- A complex number has norm `1` when the sum of the squares of its coordinates is `1`. -/
theorem norm_eq_one_iff_sq_add_sq (z : ℂ) : ‖z‖ = 1 ↔ z.re ^ 2 + z.im ^ 2 = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero, Complex.sq_norm, normSq_apply, sq,
    sq]

/-- The image under the reduction disc of the part of the open unit disc in a set `A`, in
coordinates. -/
theorem mem_image_crossDisc {A : Set ℂ} {w : ℂ} :
    w ∈ crossDisc '' {z | ‖(z : ℂ)‖ < 1 ∧ (z : ℂ) ∈ A} ↔ ∃ x y : ℝ, x ^ 2 + y ^ 2 < 1 ∧
      (⟨x, y⟩ : ℂ) ∈ A ∧ turnCoord x = w.re ∧ turnCoord y = w.im := by
  constructor
  · rintro ⟨z, ⟨hz, hA⟩, rfl⟩
    exact ⟨(z : ℂ).re, (z : ℂ).im, (norm_lt_one_iff_sq_add_sq _).1 hz, hA, rfl, rfl⟩
  · rintro ⟨x, y, hxy, hA, hx, hy⟩
    have hn : ‖(⟨x, y⟩ : ℂ)‖ < 1 := (norm_lt_one_iff_sq_add_sq _).2 hxy
    exact ⟨⟨⟨x, y⟩, mem_closedBall_zero_iff.2 hn.le⟩, ⟨hn, hA⟩, Complex.ext hx hy⟩

/-- The image under the reduction disc of the open unit disc, in coordinates. -/
theorem mem_image_crossDisc_ball {w : ℂ} :
    w ∈ crossDisc '' {z | ‖(z : ℂ)‖ < 1} ↔
      ∃ x y : ℝ, x ^ 2 + y ^ 2 < 1 ∧ turnCoord x = w.re ∧ turnCoord y = w.im := by
  simpa using mem_image_crossDisc (A := univ) (w := w)

/-! ### The supports of the crossed arcs and of their resolutions -/

variable [Fact (Module.finrank ℝ ℂ = 2)]

/-- The crossed arcs cover the two diameters of the unit disc on the axes. -/
theorem mem_support_crossedArcs {w : ℂ} :
    w ∈ crossedArcs.support ↔ w.im = 0 ∧ |w.re| ≤ 1 ∨ w.re = 0 ∧ |w.im| ≤ 1 := by
  change w ∈ ⋃ c : Fin 2 ⊕ Fin 0, crossedPath c '' dom c ↔ _
  rw [mem_iUnion]
  constructor
  · rintro ⟨j | j, s, hs, rfl⟩
    swap
    · exact j.elim0
    have hs' : s ∈ Icc (0 : ℝ) 1 := hs
    fin_cases j
    · left
      simp [crossedPath, crossedDir]
      rw [abs_le]
      constructor <;> linarith [hs'.1, hs'.2]
    · right
      simp [crossedPath, crossedDir]
      rw [abs_le]
      constructor <;> linarith [hs'.1, hs'.2]
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · refine ⟨.inl 0, (w.re + 1) / 2,
        ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩, Complex.ext ?_ ?_⟩
      · simp [crossedPath, crossedDir]
        ring
      · simp [crossedPath, crossedDir, h0]
    · refine ⟨.inl 1, (w.im + 1) / 2,
        ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩, Complex.ext ?_ ?_⟩
      · simp [crossedPath, crossedDir, h0]
      · simp [crossedPath, crossedDir]
        ring

/-- The support of a resolution in coordinates: the curve `t ↦ (ρ(-t), σ ρ(t))` and its
negative, for `σ = ± 1` the imaginary part of the direction. -/
theorem mem_support_resolvedArcs {u : ℂ} (hu : u = I ∨ u = -I) {w : ℂ} :
    w ∈ (resolvedArcs u hu).support ↔ ∃ t ∈ Icc (-2 : ℝ) 2,
      w.re = turnProfile (-t) ∧ w.im = u.im * turnProfile t ∨
        w.re = -turnProfile (-t) ∧ w.im = -(u.im * turnProfile t) := by
  rw [support_resolvedArcs, mem_ofPred_eq]
  refine exists_congr fun t => and_congr_right fun _ => or_congr ?_ ?_
  · rw [Complex.ext_iff, resolvedPoint_re hu, resolvedPoint_im hu, mul_comm]
  · rw [Complex.ext_iff, neg_re, neg_im, resolvedPoint_re hu, resolvedPoint_im hu, mul_comm]

/-! ### The crossing picture and the smoothing pictures -/

/-- Inside the reduction disc the crossed arcs are the image of the two axes. -/
theorem support_crossedArcs_inter_crossDisc :
    crossedArcs.support ∩ crossDisc '' {z | ‖(z : ℂ)‖ < 1} =
      crossDisc '' {z | ‖(z : ℂ)‖ < 1 ∧ (z : ℂ) ∈ crossPicture} := by
  ext w
  rw [mem_inter_iff, mem_support_crossedArcs, mem_image_crossDisc_ball, mem_image_crossDisc]
  constructor
  · rintro ⟨hX, x, y, hxy, hx, hy⟩
    have hx1 := mem_Icc_of_sq_add_sq_lt_one hxy
    have hy1 := mem_Icc_of_sq_add_sq_lt_one (show y ^ 2 + x ^ 2 < 1 by linarith)
    rcases hX with ⟨h0, -⟩ | ⟨h0, -⟩
    · exact ⟨x, y, hxy, Or.inr ((turnCoord_eq_zero_iff hy1).1 (hy.trans h0)), hx, hy⟩
    · exact ⟨x, y, hxy, Or.inl ((turnCoord_eq_zero_iff hx1).1 (hx.trans h0)), hx, hy⟩
  · rintro ⟨x, y, hxy, hA, hx, hy⟩
    have hx1 := mem_Icc_of_sq_add_sq_lt_one hxy
    have hy1 := mem_Icc_of_sq_add_sq_lt_one (show y ^ 2 + x ^ 2 < 1 by linarith)
    have hb := turnProfile_one_lt_one
    refine ⟨?_, x, y, hxy, hx, hy⟩
    rcases hA with h | h
    · have h' : x = 0 := h
      refine Or.inr ⟨by rw [← hx, h', turnCoord_zero], ?_⟩
      rw [← hy]
      exact (abs_turnCoord_le hy1).trans hb.le
    · have h' : y = 0 := h
      refine Or.inl ⟨by rw [← hy, h', turnCoord_zero], ?_⟩
      rw [← hx]
      exact (abs_turnCoord_le hx1).trans hb.le

/-- Inside the reduction disc a resolution of the crossed arcs is the image of the two circles
of its smoothing picture. -/
theorem support_resolvedArcs_inter_crossDisc {u : ℂ} (hu : u = I ∨ u = -I) :
    (resolvedArcs u hu).support ∩ crossDisc '' {z | ‖(z : ℂ)‖ < 1} =
      crossDisc '' {z | ‖(z : ℂ)‖ < 1 ∧ (z : ℂ) ∈ smoothingPicture (1 + u)} := by
  have hre : u.re = 0 := by rcases hu with rfl | rfl <;> simp
  have hσ : u.im = 1 ∨ u.im = -1 := by rcases hu with rfl | rfl <;> simp
  ext w
  rw [mem_inter_iff, mem_support_resolvedArcs, mem_image_crossDisc_ball, mem_image_crossDisc]
  constructor
  · rintro ⟨⟨t, -, h⟩, x, y, hxy, hx, hy⟩
    refine ⟨x, y, hxy, ?_, hx, hy⟩
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine Or.inl ((norm_eq_one_iff_sq_add_sq _).2 ?_)
      have h3 := circle_of_turnCoord_eq_sign hσ hxy (hx.trans h1) (hy.trans h2)
      simpa [hre] using h3
    · refine Or.inr ((norm_eq_one_iff_sq_add_sq _).2 ?_)
      have h3 := circle_of_turnCoord_eq_sign hσ (x := -x) (y := -y) (t := t) (by simpa using hxy)
        (by rw [turnCoord_neg, hx, h1, neg_neg]) (by rw [turnCoord_neg, hy, h2, neg_neg])
      simp only [add_re, add_im, one_re, one_im, hre, add_zero, zero_add]
      linear_combination h3
  · rintro ⟨x, y, hxy, hA, hx, hy⟩
    refine ⟨?_, x, y, hxy, hx, hy⟩
    rcases hA with h | h
    · rw [norm_eq_one_iff_sq_add_sq] at h
      simp only [sub_re, sub_im, add_re, add_im, one_re, one_im, hre, add_zero, zero_add] at h
      obtain ⟨t, ht, h1, h2⟩ := exists_turnCoord_eq_of_circle_sign hσ hxy h
      exact ⟨t, ht, Or.inl ⟨hx.symm.trans h1, hy.symm.trans h2⟩⟩
    · rw [norm_eq_one_iff_sq_add_sq] at h
      simp only [add_re, add_im, one_re, one_im, hre, add_zero, zero_add] at h
      obtain ⟨t, ht, h1, h2⟩ := exists_turnCoord_eq_of_circle_sign hσ (x := -x) (y := -y)
        (by simpa using hxy) (by linear_combination h)
      rw [turnCoord_neg, hx] at h1
      rw [turnCoord_neg, hy] at h2
      exact ⟨t, ht, Or.inr ⟨by rw [← h1, neg_neg], by rw [← h2, neg_neg]⟩⟩

/-- The crossed arcs lie in the open reduction disc and on a resolution. -/
theorem support_crossedArcs_subset {u : ℂ} (hu : u = I ∨ u = -I) :
    crossedArcs.support ⊆ crossDisc '' {z | ‖(z : ℂ)‖ < 1} ∪ (resolvedArcs u hu).support := by
  have hσ : u.im = 1 ∨ u.im = -1 := by rcases hu with rfl | rfl <;> simp
  intro w hw
  rw [mem_union, mem_image_crossDisc_ball, mem_support_resolvedArcs]
  rcases mem_support_crossedArcs.1 hw with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rcases lt_or_ge |w.re| (turnProfile 1) with h | h
    · obtain ⟨x, hx, hβ⟩ := exists_turnCoord_eq h
      exact Or.inl ⟨x, 0, by nlinarith [abs_lt.1 hx], hβ, by rw [turnCoord_zero, h0]⟩
    · obtain ⟨s, hs, hρ⟩ := exists_turnProfile_eq ⟨h, h1⟩
      refine Or.inr ⟨-s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
      rw [neg_neg, turnProfile_of_le (show -s ≤ -1 by linarith [hs.1]), mul_zero, neg_zero, hρ,
        h0]
      rcases abs_choice w.re with h' | h'
      · exact Or.inl ⟨h'.symm, rfl⟩
      · exact Or.inr ⟨by rw [h', neg_neg], rfl⟩
  · rcases lt_or_ge |w.im| (turnProfile 1) with h | h
    · obtain ⟨y, hy, hβ⟩ := exists_turnCoord_eq h
      exact Or.inl ⟨0, y, by nlinarith [abs_lt.1 hy], by rw [turnCoord_zero, h0], hβ⟩
    · obtain ⟨s, hs, hρ⟩ := exists_turnProfile_eq ⟨h, h1⟩
      refine Or.inr ⟨s, ⟨by linarith [hs.1], hs.2⟩, ?_⟩
      rw [turnProfile_of_le (show -s ≤ -1 by linarith [hs.1]), neg_zero, hρ, h0]
      rcases hσ with hσ | hσ <;> rcases abs_choice w.im with h' | h' <;> rw [hσ, h'] <;> simp

/-- A resolution of the crossed arcs lies in the open reduction disc and on the crossed arcs. -/
theorem support_resolvedArcs_subset {u : ℂ} (hu : u = I ∨ u = -I) :
    (resolvedArcs u hu).support ⊆ crossDisc '' {z | ‖(z : ℂ)‖ < 1} ∪ crossedArcs.support := by
  have hσ : u.im = 1 ∨ u.im = -1 := by rcases hu with rfl | rfl <;> simp
  intro w hw
  rw [mem_union, mem_image_crossDisc_ball, mem_support_crossedArcs]
  obtain ⟨t, ht, h⟩ := (mem_support_resolvedArcs hu).1 hw
  rcases le_or_gt t (-1) with h1 | h1
  · rw [turnProfile_of_le h1, mul_zero, neg_zero] at h
    have hb : turnProfile (-t) ≤ 1 := turnProfile_le_one (by linarith [ht.1])
    have h0 := turnProfile_nonneg (-t)
    rcases h with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · exact Or.inr (Or.inl ⟨h3, by rwa [h2, abs_of_nonneg h0]⟩)
    · exact Or.inr (Or.inl ⟨h3, by rwa [h2, abs_neg, abs_of_nonneg h0]⟩)
  rcases le_or_gt 1 t with h2 | h2
  · rw [turnProfile_of_le (show -t ≤ -1 by linarith), neg_zero] at h
    have hb : turnProfile t ≤ 1 := turnProfile_le_one ht.2
    have h0 := turnProfile_nonneg t
    have h5 : |u.im * turnProfile t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h0]
      rcases hσ with h | h <;> rw [h] <;> simpa using hb
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inr (Or.inr ⟨h3, by rwa [h4]⟩)
    · exact Or.inr (Or.inr ⟨h3, by rwa [h4, abs_neg]⟩)
  · obtain ⟨x, y, hxy, hx, hy⟩ := exists_sq_add_sq_lt_one_turnCoord_eq_sign hσ ⟨h1, h2⟩
    rcases h with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact Or.inl ⟨x, y, hxy, hx.trans h3.symm, hy.trans h4.symm⟩
    · exact Or.inl ⟨-x, -y, by simpa using hxy, by rw [turnCoord_neg, hx, h3],
        by rw [turnCoord_neg, hy, h4]⟩

/-- **Move (C) at the crossing of the crossed arcs**: in the reduction disc `crossDisc` the
resolution in the direction `u = ± i` replaces the crossing picture by the smoothing picture of
the circles about `1 + u` and `-(1 + u)`. -/
theorem replaces_crossedArcs {u : ℂ} (hu : u = I ∨ u = -I) :
    crossedArcs.Replaces crossDisc ∅ crossPicture (smoothingPicture (1 + u))
      (resolvedArcs u hu) := by
  refine ⟨⟨isEmbedding_crossDisc, marks_crossDisc, support_crossedArcs_inter_crossDisc⟩,
    ⟨isEmbedding_crossDisc, marks_crossDisc, support_resolvedArcs_inter_crossDisc hu⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hn⟩
    exact ⟨(support_crossedArcs_subset hu hw).resolve_left fun h => hn (Or.inl h), hn⟩
  · rintro ⟨hw, hn⟩
    exact ⟨(support_resolvedArcs_subset hu hw).resolve_left fun h => hn (Or.inl h), hn⟩

/-- The resolution of the crossed arcs in the direction `i` replaces the crossing picture by
the smoothing picture of the circles about `1 + i` and `-1 - i`. -/
theorem replaces_crossedArcs_pos :
    crossedArcs.Replaces crossDisc ∅ crossPicture (smoothingPicture (1 + I))
      (resolvedArcs I (Or.inl rfl)) :=
  replaces_crossedArcs (Or.inl rfl)

/-- The resolution of the crossed arcs in the direction `-i` replaces the crossing picture by
the smoothing picture of the circles about `1 - i` and `-1 + i`. -/
theorem replaces_crossedArcs_neg :
    crossedArcs.Replaces crossDisc ∅ crossPicture (smoothingPicture (1 - I))
      (resolvedArcs (-I) (Or.inr rfl)) := by
  rw [sub_eq_add_neg]
  exact replaces_crossedArcs (Or.inr rfl)

end CurveDiagram
