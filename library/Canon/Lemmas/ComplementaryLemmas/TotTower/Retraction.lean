import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.UnitInterval

/-!
# The retraction of a cylinder over a simplex onto its bottom and sides

A point `(z, t)` of the cylinder `Δᵐ × [0, 1]` is moved away from the point at height `2` over the
barycenter until it reaches the bottom `Δᵐ × 0` or a side `F × [0, 1]`, `F` a face.
-/

open scoped unitInterval

noncomputable section

namespace ComplementaryLemmas.SimplexCylinder

variable {m : ℕ}

/-- The smallest coordinate of a point of a simplex. -/
def lowest (z : stdSimplex ℝ (Fin (m + 1))) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty z

/-- The smallest coordinate is at most every coordinate. -/
theorem lowest_le (z : stdSimplex ℝ (Fin (m + 1))) (i : Fin (m + 1)) : lowest z ≤ z i :=
  Finset.inf'_le _ (Finset.mem_univ i)

/-- The smallest coordinate is a coordinate. -/
theorem exists_eq_lowest (z : stdSimplex ℝ (Fin (m + 1))) : ∃ i, z i = lowest z := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (z : Fin (m + 1) → ℝ)
  exact ⟨i, hi.symm⟩

/-- The smallest coordinate is not negative. -/
theorem lowest_nonneg (z : stdSimplex ℝ (Fin (m + 1))) : 0 ≤ lowest z := by
  obtain ⟨i, hi⟩ := exists_eq_lowest z
  exact hi ▸ stdSimplex.zero_le z i

/-- The smallest coordinate is a continuous function. -/
theorem continuous_lowest : Continuous (lowest (m := m)) :=
  Continuous.finset_inf'_apply _ fun i _ => (continuous_apply i).comp continuous_subtype_val

/-- The distance of a point `z` from the barycenter at the height `t`, measured so that the boundary
has distance `1`, but not less than `1 - t / 2`. -/
def scale (x : stdSimplex ℝ (Fin (m + 1)) × I) : ℝ :=
  max (1 - (m + 1) * lowest x.1) (1 - x.2 / 2)

/-- The distance is at most `1`. -/
theorem scale_le (x : stdSimplex ℝ (Fin (m + 1)) × I) : scale x ≤ 1 := by
  have h := lowest_nonneg x.1
  have h' := x.2.2.1
  refine max_le ?_ (by linarith)
  have : 0 ≤ (m + 1 : ℝ) * lowest x.1 := by positivity
  linarith

/-- The distance is at least `1 / 2`. -/
theorem half_le_scale (x : stdSimplex ℝ (Fin (m + 1)) × I) : 1 / 2 ≤ scale x :=
  le_max_of_le_right (by linarith [x.2.2.2])

/-- The distance is positive. -/
theorem scale_pos (x : stdSimplex ℝ (Fin (m + 1)) × I) : 0 < scale x :=
  lt_of_lt_of_le (by norm_num) (half_le_scale x)

/-- The distance is a continuous function. -/
theorem continuous_scale : Continuous (scale (m := m)) :=
  (continuous_const.sub (continuous_const.mul (continuous_lowest.comp continuous_fst))).max
    (continuous_const.sub ((continuous_subtype_val.comp continuous_snd).div_const 2))

/-- The coordinates of the point of the simplex in the retraction are not negative. -/
theorem push_nonneg (x : stdSimplex ℝ (Fin (m + 1)) × I) (i : Fin (m + 1)) :
    0 ≤ (m + 1 : ℝ)⁻¹ + (x.1 i - (m + 1 : ℝ)⁻¹) / scale x := by
  have h₁ := lowest_le x.1 i
  have h₂ : 1 - (m + 1) * lowest x.1 ≤ scale x := le_max_left _ _
  have hc : (0 : ℝ) < (m + 1 : ℝ)⁻¹ := by positivity
  have hm : (m + 1 : ℝ)⁻¹ * (m + 1) = 1 := inv_mul_cancel₀ (by positivity)
  have h₃ : (m + 1 : ℝ)⁻¹ - lowest x.1 ≤ (m + 1 : ℝ)⁻¹ * scale x := by
    have := mul_le_mul_of_nonneg_left h₂ hc.le
    rwa [mul_sub, mul_one, ← mul_assoc, hm, one_mul] at this
  have h₄ : -(m + 1 : ℝ)⁻¹ ≤ (x.1 i - (m + 1 : ℝ)⁻¹) / scale x :=
    (le_div_iff₀ (scale_pos x)).2 (by linarith)
  linarith

/-- The coordinates of the point of the simplex in the retraction have sum `1`. -/
theorem sum_push (x : stdSimplex ℝ (Fin (m + 1)) × I) :
    ∑ i, ((m + 1 : ℝ)⁻¹ + (x.1 i - (m + 1 : ℝ)⁻¹) / scale x) = 1 := by
  have hm : (m + 1 : ℝ) * (m + 1 : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, stdSimplex.sum_eq_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ, hm, sub_self,
    zero_div, add_zero]

/-- The first component of the retraction: the point of the simplex. -/
def push : C(stdSimplex ℝ (Fin (m + 1)) × I, stdSimplex ℝ (Fin (m + 1))) :=
  ⟨fun x => ⟨fun i => (m + 1 : ℝ)⁻¹ + (x.1 i - (m + 1 : ℝ)⁻¹) / scale x, push_nonneg x, sum_push x⟩,
    Continuous.subtype_mk (continuous_pi fun i => continuous_const.add
      (((((continuous_apply i).comp continuous_subtype_val).comp continuous_fst).sub
        continuous_const).div continuous_scale fun x => (scale_pos x).ne')) _⟩

/-- The height in the retraction lies between `0` and `1`. -/
theorem height_mem (x : stdSimplex ℝ (Fin (m + 1)) × I) : 2 - (2 - (x.2 : ℝ)) / scale x ∈ I := by
  have h := scale_pos x
  have h₁ : 1 - (x.2 : ℝ) / 2 ≤ scale x := le_max_right _ _
  have h₂ := scale_le x
  have h₃ := x.2.2.2
  have h₄ : (2 - (x.2 : ℝ)) / scale x ≤ 2 := (div_le_iff₀ h).2 (by linarith)
  have h₅ : 1 ≤ (2 - (x.2 : ℝ)) / scale x := (le_div_iff₀ h).2 (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- The second component of the retraction: the height. -/
def height : C(stdSimplex ℝ (Fin (m + 1)) × I, I) :=
  ⟨fun x => ⟨2 - (2 - x.2) / scale x, height_mem x⟩,
    Continuous.subtype_mk (continuous_const.sub ((continuous_const.sub
      (continuous_subtype_val.comp continuous_snd)).div continuous_scale
        fun x => (scale_pos x).ne')) _⟩

/-- The retraction ends on the bottom or on a side. -/
theorem height_eq_zero_or (x : stdSimplex ℝ (Fin (m + 1)) × I) :
    height x = 0 ∨ ∃ i, push x i = 0 := by
  have h := (scale_pos x).ne'
  rcases max_choice (1 - (m + 1) * lowest x.1) (1 - (x.2 : ℝ) / 2) with e | e
  · obtain ⟨i, hi⟩ := exists_eq_lowest x.1
    refine Or.inr ⟨i, ?_⟩
    change (m + 1 : ℝ)⁻¹ + (x.1 i - (m + 1 : ℝ)⁻¹) / scale x = 0
    have hm : (m + 1 : ℝ)⁻¹ * (m + 1) = 1 := inv_mul_cancel₀ (by positivity)
    have hs : x.1 i - (m + 1 : ℝ)⁻¹ = -(m + 1 : ℝ)⁻¹ * scale x := by
      rw [hi, show scale x = 1 - (m + 1) * lowest x.1 from e, mul_sub, neg_mul, neg_mul, mul_one,
        ← mul_assoc, hm, one_mul]
      ring
    rw [hs, mul_div_assoc, div_self h, mul_one, add_neg_cancel]
  · refine Or.inl (Subtype.ext ?_)
    change 2 - (2 - (x.2 : ℝ)) / scale x = 0
    have hs : 2 - (x.2 : ℝ) = 2 * scale x := by
      rw [show scale x = 1 - (x.2 : ℝ) / 2 from e]
      ring
    rw [hs, mul_div_assoc, div_self h, mul_one, sub_self]

/-- Where the distance is `1` the retraction does not change the point of the simplex. -/
theorem push_eq {x : stdSimplex ℝ (Fin (m + 1)) × I} (h : scale x = 1) : push x = x.1 := by
  refine stdSimplex.ext (funext fun i => ?_)
  change (m + 1 : ℝ)⁻¹ + (x.1 i - (m + 1 : ℝ)⁻¹) / scale x = x.1 i
  rw [h, div_one, add_sub_cancel]

/-- Where the distance is `1` the retraction does not change the height. -/
theorem height_eq {x : stdSimplex ℝ (Fin (m + 1)) × I} (h : scale x = 1) : height x = x.2 := by
  refine Subtype.ext ?_
  change 2 - (2 - (x.2 : ℝ)) / scale x = x.2
  rw [h, div_one, sub_sub_cancel]

/-- On the bottom the distance is `1`. -/
theorem scale_bottom (z : stdSimplex ℝ (Fin (m + 1))) : scale (z, 0) = 1 :=
  le_antisymm (scale_le _) (le_max_of_le_right (by simp))

/-- On the sides the distance is `1`. -/
theorem scale_side {z : stdSimplex ℝ (Fin (m + 1))} {i : Fin (m + 1)} (h : z i = 0) (t : I) :
    scale (z, t) = 1 := by
  have e : lowest z = 0 := le_antisymm (h ▸ lowest_le z i) (lowest_nonneg z)
  exact le_antisymm (scale_le _) (le_max_of_le_left (by simp [e]))

end ComplementaryLemmas.SimplexCylinder
