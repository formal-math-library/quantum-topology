import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# From a critical point of a cancelling pair to a parabola

The cubic `(X ^ 3 - 3 X) / 2` has a maximum at `-1` and a minimum at `1`.  For a sign `η` the
critical point at `-η` is moved to the parabola `-η X ^ 2 / 4` through profiles with one critical
point, together with a box around it: first the interval of the values shrinks to the critical
value, then centre, value and box move linearly.  All along, the profile takes no value of the box
over the intervals of the first time at its sides and has no other critical point in it.

## Main definitions

* `CobordismLow.Sites.BirthPath.profile`: the profiles.
* `CobordismLow.Sites.BirthPath.lo`, `hi`: the ends of the intervals along the path.

## Main results

* `CobordismLow.Sites.BirthPath.notMem_values`: no fold point lies over the side intervals.
* `CobordismLow.Sites.BirthPath.eq_centre_of_deriv_eq_zero`, `iteratedDeriv_two_centre`: the one
  critical point.
* `CobordismLow.Sites.BirthPath.sq_le_of_mem`: the height over the box is bounded.
-/

open Set
open scoped ContDiff

noncomputable section

namespace CobordismLow.Sites.BirthPath

/-- The critical point of the profile. -/
def centre (η c : ℝ) : ℝ := -η * (1 - c)

/-- Its critical value. -/
def value (η c : ℝ) : ℝ := η * (1 - c)

/-- The quotient of the profile by the square of the distance from its critical point. -/
def shape (η c Z : ℝ) : ℝ := (1 - c) * (3 - η * Z) / 2 + c / 4

/-- The profile. -/
def profile (η c X : ℝ) : ℝ :=
  value η c - η * ((X - centre η c) ^ 2 * shape η c (X - centre η c))

variable {η c a X Z t : ℝ}

/-- The path starts at the cubic. -/
theorem profile_zero (hη : η = 1 ∨ η = -1) (X : ℝ) : profile η 0 X = (X ^ 3 - 3 * X) / 2 := by
  rcases hη with rfl | rfl <;> simp only [profile, value, centre, shape] <;> ring

/-- The path ends at the parabola. -/
theorem profile_one (η X : ℝ) : profile η 1 X = -η * X ^ 2 / 4 := by
  simp only [profile, value, centre, shape]
  ring

/-- The profiles are smooth, also in the parameter. -/
theorem contDiff_profile (η : ℝ) : ContDiff ℝ ∞ fun q : ℝ × ℝ ↦ profile η q.2 q.1 := by
  simp only [profile, value, centre, shape]
  fun_prop

/-- The derivative of a profile. -/
theorem hasDerivAt_profile (η c X : ℝ) : HasDerivAt (profile η c)
    (-η * (X - centre η c) *
      (2 * shape η c (X - centre η c) - η * (1 - c) / 2 * (X - centre η c))) X := by
  have h : HasDerivAt (fun Y ↦ Y - centre η c) 1 X := (hasDerivAt_id X).sub_const _
  have h₂ : HasDerivAt (fun Y ↦ shape η c (Y - centre η c)) (-(η * (1 - c) / 2)) X := by
    refine (((((h.const_mul η).const_sub 3).const_mul (1 - c)).div_const 2).add_const
      (c / 4)).congr_deriv ?_
    simp
    ring
  refine ((((h.pow 2).mul h₂).const_mul η).const_sub (value η c)).congr_deriv ?_
  simp
  ring

/-- At the critical point the profile bends against the sign. -/
theorem iteratedDeriv_two_centre (η c : ℝ) :
    iteratedDeriv 2 (profile η c) (centre η c) = -η * (3 * (1 - c) + c / 2) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun X ↦ (hasDerivAt_profile η c X).deriv]
  have h : HasDerivAt (fun Y ↦ Y - centre η c) 1 (centre η c) :=
    (hasDerivAt_id _).sub_const _
  refine ((h.const_mul (-η)).mul ((((((h.const_mul η).const_sub 3).const_mul (1 - c)).div_const
    2).add_const (c / 4)).const_mul 2 |>.sub
      (h.const_mul (η * (1 - c) / 2)))).deriv.trans ?_
  simp
  exact Or.inl (by ring)

/-- The shape is at least a quarter. -/
theorem quarter_le_shape (hc : c ∈ Icc (0 : ℝ) 1) (hZ : η * Z ≤ 2) : 1 / 4 ≤ shape η c Z := by
  have := mul_nonneg (sub_nonneg.2 hc.2) (sub_nonneg.2 hZ)
  simp only [shape]
  linarith [hc.1, hc.2]

/-- In the stretch before the other critical point of the cubic the profile has one. -/
theorem eq_centre_of_deriv_eq_zero (hη : η = 1 ∨ η = -1) (hc : c ∈ Icc (0 : ℝ) 1)
    (hX : η * (X - centre η c) < 2) (h : deriv (profile η c) X = 0) : X = centre η c := by
  rw [(hasDerivAt_profile η c X).deriv, mul_eq_zero, mul_eq_zero, neg_eq_zero] at h
  rcases h with (h | h) | h
  · rcases hη with rfl | rfl <;> norm_num at h
  · exact sub_eq_zero.1 h
  · exfalso
    simp only [shape] at h
    rcases hc.2.eq_or_lt with rfl | hc₁
    · linarith
    · nlinarith [mul_pos (sub_pos.2 hc₁) (sub_pos.2 hX), hc.1]

/-- The share of the first part of the path done: the interval of values shrinks. -/
def shrinking (a : ℝ) : ℝ := min (2 * a) 1

/-- The share of the second part of the path done: centre and box move. -/
def moving (a : ℝ) : ℝ := max (2 * a - 1) 0

/-- Both shares lie between zero and one. -/
theorem shares_mem (ha : a ∈ Icc (0 : ℝ) 1) :
    shrinking a ∈ Icc (0 : ℝ) 1 ∧ moving a ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨le_min (by linarith [ha.1]) zero_le_one, min_le_right _ _⟩,
    ⟨le_max_right _ _, max_le (by linarith [ha.2]) zero_le_one⟩⟩

/-- The second part begins when the first is done. -/
theorem moving_eq_zero_or (a : ℝ) : moving a = 0 ∨ shrinking a = 1 := by
  rcases le_total (2 * a) 1 with h | h
  · exact Or.inl (max_eq_right (by linarith))
  · exact Or.inr (min_eq_right h)

/-- The lower ends of the intervals at the start, measured from the critical point and value. -/
def startLo (η : ℝ) : Fin 2 → Fin 2 → ℝ :=
  if η = 1 then ![![-3, 31 / 32], ![-15 / 16, 1]] else ![![-13 / 8, 2], ![-2, 17 / 16]]

/-- The upper ends at the start. -/
def startHi (η : ℝ) : Fin 2 → Fin 2 → ℝ :=
  if η = 1 then ![![-2, 63 / 64], ![-7 / 8, 2]] else ![![-11 / 8, 3], ![-1, 9 / 8]]

/-- The lower ends of the intervals along the path. -/
def lo (η a : ℝ) (d j : Fin 2) : ℝ :=
  ![centre η (moving a), value η (moving a)] d +
    (1 - ![moving a, shrinking a] d) * startLo η d j +
      ![moving a, shrinking a] d * ![![-2, 1 / 8], ![-1 / 400, 1 / 800]] d j

/-- The upper ends along the path. -/
def hi (η a : ℝ) (d j : Fin 2) : ℝ :=
  ![centre η (moving a), value η (moving a)] d +
    (1 - ![moving a, shrinking a] d) * startHi η d j +
      ![moving a, shrinking a] d * ![![-1, 1 / 6], ![-1 / 800, 1 / 400]] d j

/-- The ends depend continuously on the parameter. -/
theorem continuous_lo (η : ℝ) (d j : Fin 2) : Continuous fun a ↦ lo η a d j := by
  fin_cases d <;> fin_cases j <;> simp [lo, centre, value, moving, shrinking] <;> fun_prop

/-- The upper ends depend continuously on the parameter. -/
theorem continuous_hi (η : ℝ) (d j : Fin 2) : Continuous fun a ↦ hi η a d j := by
  fin_cases d <;> fin_cases j <;> simp [hi, centre, value, moving, shrinking] <;> fun_prop

/-- The intervals are intervals. -/
theorem lo_lt_hi (η : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (d j : Fin 2) : lo η a d j < hi η a d j := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := shares_mem ha
  by_cases h : η = 1 <;> fin_cases d <;> fin_cases j <;>
    simp [lo, hi, startLo, startHi, h] <;> linarith

/-- The intervals of a direction are in order. -/
theorem lo_le_lo (η : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (d : Fin 2) :
    lo η a d 0 ≤ lo η a d 1 ∧ hi η a d 0 ≤ hi η a d 1 := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := shares_mem ha
  by_cases h : η = 1 <;> fin_cases d <;>
    simp [lo, hi, startLo, startHi, h] <;> constructor <;> linarith

/-- Over the box the distance from the critical point stays below three, towards the other
critical point of the cubic below two. -/
theorem dist_centre_of_mem (hη : η = 1 ∨ η = -1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hX : X ∈ Ioo (lo η a 0 0) (hi η a 0 1)) :
    |X - centre η (moving a)| ≤ 3 ∧ η * (X - centre η (moving a)) < 2 := by
  obtain ⟨-, h₃, h₄⟩ := shares_mem ha
  obtain ⟨h₁, h₂⟩ := hX
  rw [abs_le]
  rcases hη with rfl | rfl <;>
    norm_num [lo, hi, startLo, startHi] at h₁ h₂ <;>
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- **Over the side intervals the profile takes no value of the box.** -/
theorem notMem_values (hη : η = 1 ∨ η = -1) (ha : a ∈ Icc (0 : ℝ) 1) (j : Fin 2)
    (hX : X ∈ Icc (lo η a 0 j) (hi η a 0 j)) :
    profile η (moving a) X ∉ Ioo (lo η a 1 0) (hi η a 1 1) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨⟨hb₀, hb₁⟩, hc₀, hc₁⟩ := shares_mem ha
  obtain ⟨hX₀, hX₁⟩ := hX
  set c := moving a with hc
  set b := shrinking a with hb
  set Z := X - centre η c with hZ
  rcases moving_eq_zero_or a with h | h
  · rw [show c = 0 from hc.trans h, profile_zero hη] at h₁ h₂
    rcases hη with rfl | rfl <;> fin_cases j <;>
      norm_num [lo, hi, centre, value, startLo, startHi, h, ← hb] at hX₀ hX₁ h₁ h₂ <;>
      nlinarith [mul_self_nonneg X, mul_self_nonneg (X + 1), mul_self_nonneg (X + 3),
        mul_self_nonneg (X - 3)]
  have hside : (1 - c) * (31 / 32) + c / 8 ≤ |Z| ∧ η * Z ≤ (1 - c) * (13 / 8) + c * 2 := by
    rw [le_abs]
    rcases hη with rfl | rfl <;> fin_cases j <;>
      norm_num [lo, hi, startLo, startHi, ← hc] at hX₀ hX₁ <;>
      first
        | exact ⟨Or.inl (by simp only [hZ]; linarith), by simp only [hZ]; linarith⟩
        | exact ⟨Or.inr (by simp only [hZ]; linarith), by simp only [hZ]; linarith⟩
  have hval : Z ^ 2 * shape η c Z < (1 - b) * (9 / 8) + b / 400 := by
    simp only [profile, ← hZ] at h₁ h₂
    rcases hη with rfl | rfl <;>
      norm_num [lo, hi, startLo, startHi, ← hc, ← hb] at h₁ h₂ <;> linarith
  obtain ⟨hs, hs'⟩ := hside
  clear_value Z
  rw [hb, h] at hval
  have h₀ : (1 / 8 : ℝ) ^ 2 ≤ Z ^ 2 := by
    rw [← sq_abs Z]
    exact pow_le_pow_left₀ (by norm_num) (by linarith) 2
  have hg : 1 / 4 ≤ shape η c Z := quarter_le_shape ⟨hc₀, hc₁⟩ (by linarith)
  nlinarith [mul_le_mul h₀ hg (by norm_num) (sq_nonneg Z)]

/-- The critical value lies over no interval of the values. -/
theorem value_notMem (η : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (j : Fin 2) :
    value η (moving a) ∉ Icc (lo η a 1 j) (hi η a 1 j) := by
  obtain ⟨⟨h₁, h₂⟩, -⟩ := shares_mem ha
  rintro ⟨h, h'⟩
  by_cases hη : η = 1 <;> fin_cases j <;>
    simp [lo, hi, startLo, startHi, hη] at h h' <;> linarith

/-- The height over the box is bounded. -/
theorem sq_le_of_mem (hη : η = 1 ∨ η = -1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hX : X ∈ Ioo (lo η a 0 0) (hi η a 0 1)) (ht : t ∈ Ioo (lo η a 1 0) (hi η a 1 1)) {Y : ℝ}
    (he : t = profile η (moving a) X + η * Y ^ 2) : Y ^ 2 ≤ 36 := by
  obtain ⟨⟨hb₀, hb₁⟩, hc₀, hc₁⟩ := shares_mem ha
  obtain ⟨hZ, hZ'⟩ := dist_centre_of_mem hη ha hX
  obtain ⟨h₁, h₂⟩ := ht
  set c := moving a with hc
  set Z := X - centre η c with hZdef
  have hZ₂ : Z ^ 2 ≤ 3 ^ 2 := by
    rw [← sq_abs Z]
    exact pow_le_pow_left₀ (abs_nonneg _) hZ 2
  have hg : shape η c Z ≤ 3 := by
    simp only [shape]
    rcases hη with rfl | rfl <;> nlinarith [abs_le.1 hZ]
  have hg₀ : 0 ≤ shape η c Z := le_trans (by norm_num) (quarter_le_shape ⟨hc₀, hc₁⟩ hZ'.le)
  have hZg : Z ^ 2 * shape η c Z ≤ 3 ^ 2 * 3 := mul_le_mul hZ₂ hg hg₀ (by norm_num)
  rw [he] at h₁ h₂
  simp only [profile, ← hZdef] at h₁ h₂
  rcases hη with rfl | rfl <;>
    norm_num [lo, hi, startLo, startHi, ← hc] at h₁ h₂ <;> linarith

end CobordismLow.Sites.BirthPath
