/-
Two level functions nested into one.
-/
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Nested level functions

When the set `b < 7/5` lies inside `a ≤ 3/2` the two functions combine into one, equal to `b`
where that is below `11/10` and to `a` where that is at least `9/5`.  It cuts out `b < 1` at the
level `1` and `a < 2` at the level `2`, and is regular at these levels where `b` and `a` are.
Handlebodies inside one another and columns inside slabs are given by one function in this way.

## Main definitions and results

* `FarFloer.HaydenSundberg.nested`: the combination;
* `FarFloer.HaydenSundberg.nested_lt_one_iff`, `FarFloer.HaydenSundberg.nested_lt_two_iff`;
* `FarFloer.HaydenSundberg.fderiv_nested_ne_zero`.
-/

open Filter
open scoped ContDiff Topology

noncomputable section

namespace FarFloer.HaydenSundberg

variable {X : Type*} {a b : X → ℝ} {x : X}

/-- The weight of the outer function. -/
def nestedWeight (s : ℝ) : ℝ :=
  Real.smoothTransition ((s - 8/5) / (1/5))

/-- The inner function, flattened to `3/2` from `7/5` on. -/
def flattened (s : ℝ) : ℝ :=
  (1 - Real.smoothTransition ((s - 11/10) / (3/10))) * s +
    Real.smoothTransition ((s - 11/10) / (3/10)) * (3/2)

/-- The combination of the outer function `a` and the inner function `b`. -/
def nested (a b : X → ℝ) (x : X) : ℝ :=
  nestedWeight (a x) * a x + (1 - nestedWeight (a x)) * flattened (b x)

/-- The weight vanishes up to `8/5`. -/
theorem nestedWeight_eq_zero {s : ℝ} (h : s ≤ 8/5) : nestedWeight s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- From `9/5` on the weight is one. -/
theorem nestedWeight_eq_one {s : ℝ} (h : 9/5 ≤ s) : nestedWeight s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Below `11/10` the flattened value is the value. -/
theorem flattened_eq {s : ℝ} (h : s ≤ 11/10) : flattened s = s := by
  rw [flattened, Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Above `11/10` the flattened value lies in `[11/10, 3/2]`. -/
theorem flattened_mem {s : ℝ} (h : 11/10 < s) : 11/10 ≤ flattened s ∧ flattened s ≤ 3/2 := by
  rw [flattened]
  rcases le_or_gt s (7/5) with h' | h'
  · have h₀ := Real.smoothTransition.nonneg ((s - 11/10) / (3/10))
    have h₁ := Real.smoothTransition.le_one ((s - 11/10) / (3/10))
    constructor <;> nlinarith
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

/-- The flattened value is at most `3/2`. -/
theorem flattened_le (s : ℝ) : flattened s ≤ 3/2 := by
  rcases le_or_gt s (11/10) with h | h
  · rw [flattened_eq h]; linarith
  · exact (flattened_mem h).2

/-- From `9/5` on the combination is the outer function. -/
theorem nested_eq_outer (h : 9/5 ≤ a x) : nested a b x = a x := by
  rw [nested, nestedWeight_eq_one h]
  ring

/-- Below `9/5` the combination stays below `9/5`. -/
theorem nested_lt (h : a x < 9/5) : nested a b x < 9/5 := by
  have h₀ : 0 ≤ nestedWeight (a x) := Real.smoothTransition.nonneg _
  have h₁ : nestedWeight (a x) ≤ 1 := Real.smoothTransition.le_one _
  rw [nested]
  rcases h₁.eq_or_lt with h₂ | h₂
  · rw [h₂]; linarith
  · nlinarith [flattened_le (b x), mul_le_mul_of_nonneg_left h.le h₀,
      mul_le_mul_of_nonneg_left (flattened_le (b x)) (sub_nonneg.2 h₁)]

/-- **The combination cuts out `a < 2` at the level `2`.** -/
theorem nested_lt_two_iff : nested a b x < 2 ↔ a x < 2 := by
  rcases lt_or_ge (a x) (9/5) with h | h
  · exact ⟨fun _ => by linarith, fun _ => by linarith [nested_lt (b := b) h]⟩
  · rw [nested_eq_outer h]

/-- Where the inner function is small, deep inside, the combination is that function. -/
theorem nested_eq_inner (hb : b x ≤ 11/10) (ha : a x ≤ 8/5) : nested a b x = b x := by
  rw [nested, nestedWeight_eq_zero ha, flattened_eq hb]
  ring

/-- Where the combination is small it is the inner function. -/
theorem eq_inner_of_nested_lt (hab : b x ≤ 7/5 → a x ≤ 3/2) (h : nested a b x < 11/10) :
    b x < 11/10 ∧ nested a b x = b x := by
  have h₀ : 0 ≤ nestedWeight (a x) := Real.smoothTransition.nonneg _
  have h₁ : nestedWeight (a x) ≤ 1 := Real.smoothTransition.le_one _
  rcases le_or_gt (b x) (11/10) with hb | hb
  · have he := nested_eq_inner (a := a) hb (by linarith [hab (by linarith)])
    exact ⟨by rwa [← he], he⟩
  · exfalso
    rcases le_or_gt (a x) (8/5) with ha | ha
    · rw [nested, nestedWeight_eq_zero ha] at h
      linarith [(flattened_mem hb).1]
    · rw [nested] at h
      nlinarith [mul_le_mul_of_nonneg_left ha.le h₀,
        mul_le_mul_of_nonneg_left (flattened_mem hb).1 (sub_nonneg.2 h₁)]

/-- **The combination cuts out `b < 1` at the level `1`.** -/
theorem nested_lt_one_iff (hab : b x ≤ 7/5 → a x ≤ 3/2) : nested a b x < 1 ↔ b x < 1 := by
  constructor
  · intro h
    obtain ⟨-, he⟩ := eq_inner_of_nested_lt hab (by linarith)
    rwa [← he]
  · intro h
    rwa [nested_eq_inner (by linarith) (by linarith [hab (by linarith)])]

/-- The combination of values in `(0, 4)` is in `(0, 4)`. -/
theorem nested_mem_Ioo (ha : 0 < a x ∧ a x < 4) (hb : 0 < b x) :
    0 < nested a b x ∧ nested a b x < 4 := by
  have h₀ : 0 ≤ nestedWeight (a x) := Real.smoothTransition.nonneg _
  have h₁ : nestedWeight (a x) ≤ 1 := Real.smoothTransition.le_one _
  have hf : 0 < flattened (b x) := by
    rcases le_or_gt (b x) (11/10) with h | h
    · rwa [flattened_eq h]
    · linarith [(flattened_mem h).1]
  rw [nested]
  constructor
  · rcases h₀.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h ha.1, mul_nonneg (sub_nonneg.2 h₁) hf.le]
  · nlinarith [mul_le_mul_of_nonneg_left ha.2.le h₀,
      mul_le_mul_of_nonneg_left (flattened_le (b x)) (sub_nonneg.2 h₁)]

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The combination is smooth where the two functions are. -/
theorem contDiffAt_nested (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (nested a b) x := by
  have hw : ContDiffAt ℝ ∞ (fun y => nestedWeight (a y)) x :=
    Real.smoothTransition.contDiff.contDiffAt.comp x ((ha.sub contDiffAt_const).div_const _)
  have ht : ContDiffAt ℝ ∞ (fun y => Real.smoothTransition ((b y - 11/10) / (3/10))) x :=
    Real.smoothTransition.contDiff.contDiffAt.comp x ((hb.sub contDiffAt_const).div_const _)
  exact (hw.mul ha).add ((contDiffAt_const.sub hw).mul
    (((contDiffAt_const.sub ht).mul hb).add (ht.mul contDiffAt_const)))

/-- **The combination is regular at the levels `1` and `2`**, read through any map `p`, where the
inner function is so at `1` and the outer at `2`. -/
theorem fderiv_nested_ne_zero {p : X → X} (hp : ContinuousAt p x)
    (hca : ContinuousAt a (p x)) (hcn : ContinuousAt (nested a b) (p x))
    (hab : ∀ᶠ y in 𝓝 (p x), b y ≤ 7/5 → a y ≤ 3/2)
    (h₁ : b (p x) = 1 → fderiv ℝ (b ∘ p) x ≠ 0) (h₂ : a (p x) = 2 → fderiv ℝ (a ∘ p) x ≠ 0)
    (h : nested a b (p x) = 1 ∨ nested a b (p x) = 2) :
    fderiv ℝ (nested a b ∘ p) x ≠ 0 := by
  rcases h with h | h
  · have he : nested a b ∘ p =ᶠ[𝓝 x] b ∘ p := by
      refine hp.eventually (p := fun y => nested a b y = b y) ?_
      filter_upwards [hab, hcn.preimage_mem_nhds (Iio_mem_nhds (show nested a b (p x) < 11/10 by
        rw [h]; norm_num))] with y hy hy'
      exact (eq_inner_of_nested_lt hy hy').2
    rw [he.fderiv_eq]
    exact h₁ (by have := he.eq_of_nhds; simp only [Function.comp_apply] at this; linarith)
  · have ha : 9/5 < a (p x) := by
      by_contra hn
      rcases (not_lt.1 hn).lt_or_eq with hlt | heq
      · linarith [nested_lt (b := b) hlt]
      · rw [nested_eq_outer heq.ge] at h; linarith
    have he : nested a b ∘ p =ᶠ[𝓝 x] a ∘ p :=
      hp.eventually (p := fun y => nested a b y = a y)
        (mem_of_superset (hca.preimage_mem_nhds (Ioi_mem_nhds ha))
          fun y hy => nested_eq_outer (le_of_lt hy))
    rw [he.fderiv_eq]
    exact h₂ (by have := he.eq_of_nhds; simp only [Function.comp_apply] at this; linarith)

end FarFloer.HaydenSundberg

end
