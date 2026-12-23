/-
Tests for continuous piecewise linear functions on a closed interval.
-/
import Canon.Analysis.PiecewiseLinearInterval
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for continuous piecewise linear functions on a closed interval
-/

namespace PiecewiseLinearFunctionsSanity

/-- Example. Affine functions, with a slope and a constant term. -/
theorem affine_mem (m c a b : ℝ) :
    (fun t : Set.Icc a b => m * (t : ℝ) + c) ∈ piecewiseLinearFunctions a b :=
  ⟨(continuous_const.mul continuous_subtype_val).add continuous_const, ∅,
    fun _ _ _ => ⟨m, c, fun _ _ => rfl⟩⟩

/-- Example. The tent `min(t, 2 - t)` on `[0, 2]`. -/
theorem tent_mem :
    (fun t : Set.Icc (0 : ℝ) 2 => min (t : ℝ) (2 - t)) ∈ piecewiseLinearFunctions 0 2 := by
  refine ⟨continuous_subtype_val.min (continuous_const.sub continuous_subtype_val), {1},
    fun u v huv => ?_⟩
  rw [Finset.coe_singleton, Set.disjoint_singleton_right, Set.mem_Ioo, not_and_or, not_lt,
    not_lt] at huv
  rcases huv with h | h
  · refine ⟨-1, 2, fun t ht => ?_⟩
    show min (t : ℝ) (2 - t) = _
    rw [min_eq_right (by linarith [ht.1])]; ring
  · refine ⟨1, 0, fun t ht => ?_⟩
    show min (t : ℝ) (2 - t) = _
    rw [min_eq_left (by linarith [ht.2])]; ring

/-- The tent is not affine on the whole interval: break points are allowed. -/
theorem tent_not_affine :
    ¬∃ m c : ℝ, ∀ t : Set.Icc (0 : ℝ) 2, min (t : ℝ) (2 - t) = m * t + c := by
  rintro ⟨m, c, h⟩
  have h0 := h ⟨0, by norm_num⟩
  have h1 := h ⟨1, by norm_num⟩
  have h2 := h ⟨2, by norm_num⟩
  norm_num at h0 h1 h2
  linarith

/-- Property. Every member is continuous. -/
theorem continuous_of_mem {a b : ℝ} {f : Set.Icc a b → ℝ}
    (hf : f ∈ piecewiseLinearFunctions a b) : Continuous f := hf.1

/-- Non-example. A function with a jump at the left end is not a member, although it is affine
off one point. -/
theorem jump_not_mem :
    (fun t : Set.Icc (0 : ℝ) 2 => if (t : ℝ) = 0 then (1 : ℝ) else 0) ∉
      piecewiseLinearFunctions 0 2 := by
  intro hf
  have hd : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hm : ∀ n : ℕ, (1 : ℝ) / (n + 1) ∈ Set.Icc (0 : ℝ) 2 := fun n =>
    ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]⟩
  have hs : Filter.Tendsto (fun n : ℕ => (⟨(1 : ℝ) / (n + 1), hm n⟩ : Set.Icc (0 : ℝ) 2))
      Filter.atTop (nhds ⟨0, by norm_num⟩) := tendsto_subtype_rng.2 hd
  have := (hf.1.tendsto _).comp hs
  have he : ((fun t : Set.Icc (0 : ℝ) 2 => if (t : ℝ) = 0 then (1 : ℝ) else 0) ∘
      fun n : ℕ => (⟨(1 : ℝ) / (n + 1), hm n⟩ : Set.Icc (0 : ℝ) 2)) = fun _ => 0 := by
    funext n
    exact if_neg (by positivity)
  rw [he] at this
  simpa using tendsto_nhds_unique this tendsto_const_nhds

/-- Non-example. The square is continuous and affine on no open interval of `[0, 2]`. -/
theorem square_not_mem :
    (fun t : Set.Icc (0 : ℝ) 2 => (t : ℝ) ^ 2) ∉ piecewiseLinearFunctions 0 2 := by
  rintro ⟨-, P, hP⟩
  obtain ⟨u, v, huv, hsub⟩ := (isOpen_Ioo.sdiff P.finite_toSet.isClosed).exists_Ioo_subset
    (((Set.Ioo_infinite (two_pos : (0 : ℝ) < 2)).sdiff P.finite_toSet).nonempty)
  obtain ⟨m, c, h⟩ := hP u v (Set.disjoint_left.2 fun x hx => (hsub hx).2)
  have hmem : ∀ x ∈ Set.Ioo u v, x ^ 2 = m * x + c := fun x hx =>
    h ⟨x, ⟨(hsub hx).1.1.le, (hsub hx).1.2.le⟩⟩ hx
  have h1 := hmem ((3 * u + v) / 4) ⟨by linarith, by linarith⟩
  have h2 := hmem ((u + v) / 2) ⟨by linarith, by linarith⟩
  have h3 := hmem ((u + 3 * v) / 4) ⟨by linarith, by linarith⟩
  nlinarith [mul_pos (sub_pos.2 huv) (sub_pos.2 huv)]

end PiecewiseLinearFunctionsSanity
