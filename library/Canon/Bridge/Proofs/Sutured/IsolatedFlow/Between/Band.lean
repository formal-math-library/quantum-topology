/-
The signs of the speed of the slab between its zeros, and points of the band by their angles.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.LevelZero
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Product

/-!
# The band of the slab

The speed of the slab is positive between the middle zeros and negative between a middle zero and
the outer one on its side.  So the middle zero of lower angle is left along the angle and the one
of higher angle is entered along it.

## Main results

* `Canon.Sutured.slabRate_pos`, `Canon.Sutured.slabRate_neg`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff
open Sutured

namespace Canon.Sutured

theorem slabAngle_zero (r : ℝ) : slabAngle r 0 = 0 := by simp [slabAngle]

theorem slabAngle_mem_Ioo (r τ : ℝ) : slabAngle r τ ∈ Ioo (-Real.pi) Real.pi := by
  have h1 := Real.neg_pi_div_two_lt_arctan (r * τ / 2)
  have h2 := Real.arctan_lt_pi_div_two (r * τ / 2)
  rw [slabAngle]
  constructor <;> linarith

/-- Every angle between two of the slab is one of a slope between theirs. -/
theorem exists_slabAngle_eq {r p q β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Ioo (slabAngle r p) (slabAngle r q)) : ∃ τ ∈ Ioo p q, slabAngle r τ = β := by
  have e : slabAngle r (2 / r * Real.tan (β / 2)) = β := by
    have h1 := (slabAngle_mem_Ioo r p).1
    have h2 := (slabAngle_mem_Ioo r q).2
    rw [slabAngle, show r * (2 / r * Real.tan (β / 2)) / 2 = Real.tan (β / 2) by field_simp,
      Real.arctan_tan (by linarith [hβ.1]) (by linarith [hβ.2])]
    ring
  rw [← e] at hβ
  exact ⟨_, ⟨(strictMono_slabAngle hr).lt_iff_lt.1 hβ.1, (strictMono_slabAngle hr).lt_iff_lt.1
    hβ.2⟩, e⟩

/-- Next to the sheet the speed is a positive multiple of that of the slopes. -/
theorem slabRate_eq_speed_mul {r τ : ℝ} (hr : 0 < r) (hr3 : 3 * r ≤ 1) (hτ : |τ| ≤ 3) :
    ∃ k : ℝ, 0 < k ∧ slabRate r (slabAngle r τ) = k * SlabProfile.speed τ := by
  have hre : 1 / 2 ≤ (Complex.exp (slabAngle r τ * Complex.I)).re := by
    rw [Complex.exp_ofReal_mul_I_re, slabAngle, Real.cos_two_mul, Real.cos_sq_arctan]
    have h1 : |r * τ / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos hr, abs_two]
      nlinarith [abs_nonneg τ]
    have h2 : (r * τ / 2) ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.1 h1]
    have h3 : 4 / 5 ≤ 1 / (1 + (r * τ / 2) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨SlabProfile.slowing r τ *
    ((1 + (Complex.exp (slabAngle r τ * Complex.I)).re) / 4),
    mul_pos (SlabProfile.slowing_pos (τ := τ) hr) (by linarith), ?_⟩
  rw [slabRate, SlabAngle.speedShift_inner hre (by rw [slope_exp τ hr.ne']; linarith),
    slope_exp τ hr.ne']
  ring

/-- The speed is positive between the middle zeros. -/
theorem slabRate_pos {r β : ℝ} (hr : 0 < r) (hr3 : 3 * r ≤ 1)
    (hβ : β ∈ Ioo (slabAngle r (-1)) (slabAngle r 1)) : 0 < slabRate r β := by
  obtain ⟨τ, ⟨hτ1, hτ2⟩, rfl⟩ := exists_slabAngle_eq hr hβ
  obtain ⟨k, hk, he⟩ := slabRate_eq_speed_mul hr hr3
    (abs_le.2 ⟨by linarith, by linarith⟩ : |τ| ≤ 3)
  rw [he, SlabProfile.speed]
  refine mul_pos hk (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (mul_pos ?_ ?_) ?_) ?_)
  exacts [SlabProfile.kink_pos (by linarith), SlabProfile.kink_pos (by linarith),
    SlabProfile.kink_neg (by linarith), SlabProfile.kink_neg (by linarith)]

/-- The speed is negative between a middle zero and the outer one on its side. -/
theorem slabRate_neg {r β : ℝ} (hr : 0 < r) (hr3 : 3 * r ≤ 1)
    (hβ : β ∈ Ioo (slabAngle r (-3)) (slabAngle r (-1)) ∨
      β ∈ Ioo (slabAngle r 1) (slabAngle r 3)) : slabRate r β < 0 := by
  rcases hβ with hβ | hβ <;> obtain ⟨τ, ⟨hτ1, hτ2⟩, rfl⟩ := exists_slabAngle_eq hr hβ <;>
    obtain ⟨k, hk, he⟩ := slabRate_eq_speed_mul hr hr3
      (abs_le.2 ⟨by linarith, by linarith⟩ : |τ| ≤ 3) <;>
    rw [he, SlabProfile.speed]
  · refine mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg
      (mul_neg_of_pos_of_neg ?_ ?_) ?_) ?_)
    exacts [SlabProfile.kink_pos (by linarith), SlabProfile.kink_neg (by linarith),
      SlabProfile.kink_neg (by linarith), SlabProfile.kink_neg (by linarith)]
  · refine mul_neg_of_pos_of_neg hk (mul_neg_of_pos_of_neg (mul_pos (mul_pos ?_ ?_) ?_) ?_)
    exacts [SlabProfile.kink_pos (by linarith), SlabProfile.kink_pos (by linarith),
      SlabProfile.kink_pos (by linarith), SlabProfile.kink_neg (by linarith)]

namespace SheetTube

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {h : N → ℝ} {φ : N → ℂ} (T : SheetTube h φ)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] in
/-- The angle of a point where the map is `exp (β i)`. -/
theorem arg_of_map_eq {y : N} {β : ℝ} (hβ : β ∈ Ioc (-Real.pi) Real.pi)
    (hy : φ y = Complex.exp (β * Complex.I)) : (φ y).arg = β := by
  rw [hy, Complex.arg_exp_mul_I, toIocMod_eq_self]
  exact ⟨hβ.1, by linarith [hβ.2]⟩

include T in
/-- A point of the side is `exp` of its angle. -/
theorem map_eq_exp {y : N} (hy : 0 ≤ h y) :
    φ y = Complex.exp ((φ y).arg * Complex.I) := by
  have := Complex.norm_mul_exp_arg_mul_I (φ y)
  rw [T.norm_eq_one y hy] at this
  simpa using this.symm

/-- Where the map is one the foot is the point. -/
theorem foot_of_eq_one {y : N} (hy : φ y = 1) : T.foot y = y := by
  rw [foot, hy, Complex.arg_one, neg_zero, T.isFlow.map_zero]

end SheetTube

end Canon.Sutured

end
