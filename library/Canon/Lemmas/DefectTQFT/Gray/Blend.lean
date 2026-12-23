/-
A piecewise affine path between two functions.
-/
import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Mathlib.Order.Interval.Set.UnorderedInterval

/-!
# Blending two piecewise affine functions

The straight path `(1 - t) f + t g` between two piecewise affine functions is not piecewise affine
in `(t, x)`. Clamping `f` into a band of half width `K (1 - t)` around `g` gives a path which is:
at `t = 1` it is `g`, where the band contains `f` it is `f`, it always lies between the two
functions, and it is increasing in any variable in which both are.

## Main definitions and results

* `DefectTQFT.blend K t a b`.
* `DefectTQFT.blend_mem_uIcc`, `DefectTQFT.blend_strictMono`,
  `DefectTQFT.IsPiecewiseAffine.blend`.
-/

open Set

namespace DefectTQFT

/-- The number `a` clamped into the interval of half width `K (1 - t)` around `b`, the half width
read as `0` when negative. -/
def blend (K t a b : ℝ) : ℝ :=
  min (max a (b - max (K * (1 - t)) 0)) (b + max (K * (1 - t)) 0)

/-- At time one the second value is reached. -/
theorem blend_one (K a b : ℝ) : blend K 1 a b = b := by
  simp [blend]

/-- The first value is kept while the band contains it. -/
theorem blend_eq_left {K t a b : ℝ} (h : |a - b| ≤ K * (1 - t)) : blend K t a b = a := by
  have h0 : max (K * (1 - t)) 0 = K * (1 - t) := max_eq_left ((abs_nonneg _).trans h)
  rw [abs_le] at h
  rw [blend, h0, max_eq_left (by linarith [h.1]), min_eq_left (by linarith [h.2])]

/-- At time zero the first value is kept, for a wide enough band. -/
theorem blend_zero {K a b : ℝ} (h : |a - b| ≤ K) : blend K 0 a b = a :=
  blend_eq_left (by simpa using h)

/-- Equal values are not moved. -/
theorem blend_self (K t a : ℝ) : blend K t a a = a := by
  have : 0 ≤ max (K * (1 - t)) 0 := le_max_right _ _
  rw [blend, max_eq_left (by linarith), min_eq_left (by linarith)]

/-- The blend lies between the two values. -/
theorem blend_mem_uIcc (K t a b : ℝ) : blend K t a b ∈ uIcc a b := by
  have hd : 0 ≤ max (K * (1 - t)) 0 := le_max_right _ _
  simp only [blend, mem_uIcc]
  set d := max (K * (1 - t)) 0
  rcases le_total a b with h | h
  · left
    rw [min_eq_left (max_le (by linarith) (by linarith))]
    exact ⟨le_max_left _ _, max_le h (by linarith)⟩
  · right
    rw [max_eq_left (by linarith)]
    exact ⟨le_min h (by linarith), min_le_left _ _⟩

/-- Bounds shared by both values hold for the blend. -/
theorem blend_mem_Icc {K t a b l u : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) :
    blend K t a b ∈ Icc l u :=
  uIcc_subset_Icc ha hb (blend_mem_uIcc K t a b)

/-- The blend preserves strict inequalities that hold for both pairs of values. -/
theorem blend_lt_blend {K t a b a' b' : ℝ} (ha : a < a') (hb : b < b') :
    blend K t a b < blend K t a' b' := by
  simp only [blend]
  set d := max (K * (1 - t)) 0
  exact lt_min
    (lt_of_le_of_lt (min_le_left _ _) (max_lt_max ha (by linarith)))
    (lt_of_le_of_lt (min_le_right _ _) (by linarith))

/-- A blend of two strictly increasing functions is strictly increasing. -/
theorem blend_strictMono {α : Type*} [Preorder α] {f g : α → ℝ} (K t : ℝ) (hf : StrictMono f)
    (hg : StrictMono g) : StrictMono fun x => blend K t (f x) (g x) :=
  fun _ _ h => blend_lt_blend (hf h) (hg h)

/-- The blend of piecewise affine data is piecewise affine. -/
theorem IsPiecewiseAffine.blend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t f g : E → ℝ} (K : ℝ) (ht : IsPiecewiseAffine t) (hf : IsPiecewiseAffine f)
    (hg : IsPiecewiseAffine g) : IsPiecewiseAffine fun x =>
      DefectTQFT.blend K (t x) (f x) (g x) := by
  have hd : IsPiecewiseAffine fun x => Max.max (K * (1 - t x)) 0 :=
    (((IsPiecewiseAffine.const (1 : ℝ)).sub ht).const_mul K).max (IsPiecewiseAffine.const (0 : ℝ))
  exact (hf.max (hg.sub hd)).min (hg.add hd)

end DefectTQFT
