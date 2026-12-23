/-
Directions in which continuous functions grow at constant rates.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Straight directions

A piecewise-linear function `f` need not be differentiable at a point `x`, but there may be a
direction `v` along which it grows at a constant rate near `x`, the same for all points near `x`.

## Main definitions

* `KirbySiebenmann.IsStraightAt f x v r`: near `x` the function `f` grows along `v` at the rate `r`.
* `KirbySiebenmann.IsStraightPairAt f k x`: near `x` two functions are coordinates along two such
  directions.

## Main results

* `KirbySiebenmann.isStraightAt_norm`: the norm of the maximum grows at rate one in the radial
  direction.
* `KirbySiebenmann.exists_isStraightAt_box`: a direction in which the function that describes a box
  grows.
-/

open Set Topology Filter

namespace KirbySiebenmann

section Max

variable {X : Type*} [TopologicalSpace X] {f f' : X → ℝ} {x : X}

/-- Near a point the maximum of two functions is the one that is larger there. -/
theorem max_eventuallyEq_left (hf : ContinuousAt f x) (hf' : ContinuousAt f' x) (h : f' x < f x) :
    (fun y => max (f y) (f' y)) =ᶠ[𝓝 x] f :=
  (hf'.eventually_lt hf h).mono fun _ hy => max_eq_left hy.le

theorem max_eventuallyEq_right (hf : ContinuousAt f x) (hf' : ContinuousAt f' x) (h : f x < f' x) :
    (fun y => max (f y) (f' y)) =ᶠ[𝓝 x] f' :=
  (hf.eventually_lt hf' h).mono fun _ hy => max_eq_right hy.le

end Max

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' k k' : E → ℝ} {x v w : E}
  {r r' : ℝ}

/-- Near `x` the function `f` grows along the direction `v` at the constant rate `r`. -/
def IsStraightAt (f : E → ℝ) (x v : E) (r : ℝ) : Prop :=
  ∀ᶠ y in 𝓝 (x, (0 : ℝ)), f (y.1 + y.2 • v) = f y.1 + y.2 * r

theorem IsStraightAt.congr (h : IsStraightAt f x v r) (hf : f' =ᶠ[𝓝 x] f) :
    IsStraightAt f' x v r := by
  have h' : Tendsto (fun y : E × ℝ => y.1 + y.2 • v) (𝓝 (x, 0)) (𝓝 x) := by
    have : Continuous fun y : E × ℝ => y.1 + y.2 • v := by fun_prop
    simpa using this.tendsto (x, 0)
  filter_upwards [h, h'.eventually hf, continuousAt_fst.eventually hf] with y h1 h2 h3
  rw [h2, h3, h1]

theorem isStraightAt_linear (l : E →L[ℝ] ℝ) (x v : E) : IsStraightAt (fun y => l y) x v (l v) :=
  .of_forall fun y => by simp

theorem IsStraightAt.comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    (l : E →L[ℝ] F) (h : IsStraightAt f (l x) (l v) r) : IsStraightAt (fun y => f (l y)) x v r := by
  have h' : Tendsto (fun y : E × ℝ => (l y.1, y.2)) (𝓝 (x, 0)) (𝓝 (l x, 0)) := by
    have : Continuous fun y : E × ℝ => (l y.1, y.2) := by fun_prop
    simpa using this.tendsto (x, 0)
  filter_upwards [h'.eventually h] with y hy
  rw [map_add, map_smul, hy]

theorem IsStraightAt.sub_const (h : IsStraightAt f x v r) (c : ℝ) :
    IsStraightAt (fun y => f y - c) x v r :=
  h.mono fun y hy => by linear_combination hy

theorem IsStraightAt.const_sub (h : IsStraightAt f x v r) (c : ℝ) :
    IsStraightAt (fun y => c - f y) x v (-r) :=
  h.mono fun y hy => by linear_combination -hy

theorem IsStraightAt.max (h : IsStraightAt f x v r) (h' : IsStraightAt f' x v r) :
    IsStraightAt (fun y => max (f y) (f' y)) x v r := by
  filter_upwards [h, h'] with y h1 h2
  rw [h1, h2, max_add_add_right]

/-- For the maximum only the functions that attain it at the point count. -/
theorem isStraightAt_max (hf : ContinuousAt f x) (hf' : ContinuousAt f' x)
    (h : f' x ≤ f x → IsStraightAt f x v r) (h' : f x ≤ f' x → IsStraightAt f' x v r) :
    IsStraightAt (fun y => max (f y) (f' y)) x v r := by
  rcases lt_trichotomy (f x) (f' x) with h0 | h0 | h0
  · exact (h' h0.le).congr (max_eventuallyEq_right hf hf' h0)
  · exact (h h0.ge).max (h' h0.le)
  · exact (h h0.le).congr (max_eventuallyEq_left hf hf' h0)

theorem IsStraightAt.neg_right (h : IsStraightAt f x v r) : IsStraightAt f x (-v) (-r) := by
  have h' : Tendsto (fun y : E × ℝ => (y.1, -y.2)) (𝓝 (x, 0)) (𝓝 (x, 0)) := by
    have : Continuous fun y : E × ℝ => (y.1, -y.2) := by fun_prop
    simpa using this.tendsto (x, 0)
  filter_upwards [h'.eventually h] with y hy
  simpa using hy

/-- Two directions at once. -/
theorem IsStraightAt.add (h : IsStraightAt f x v r) (h' : IsStraightAt f x w r') :
    ∀ᶠ y in 𝓝 (x, (0 : ℝ), (0 : ℝ)),
      f (y.1 + y.2.1 • v + y.2.2 • w) = f y.1 + y.2.1 * r + y.2.2 * r' := by
  have h1 : Tendsto (fun y : E × ℝ × ℝ => (y.1, y.2.1)) (𝓝 (x, 0, 0)) (𝓝 (x, 0)) := by
    have : Continuous fun y : E × ℝ × ℝ => (y.1, y.2.1) := by fun_prop
    simpa using this.tendsto (x, 0, 0)
  have h2 : Tendsto (fun y : E × ℝ × ℝ => (y.1 + y.2.1 • v, y.2.2)) (𝓝 (x, 0, 0)) (𝓝 (x, 0)) := by
    have : Continuous fun y : E × ℝ × ℝ => (y.1 + y.2.1 • v, y.2.2) := by fun_prop
    simpa using this.tendsto (x, 0, 0)
  filter_upwards [h1.eventually h, h2.eventually h'] with y hy hy'
  rw [hy', hy]

/-- The sum of two directions. -/
theorem IsStraightAt.add_right (h : IsStraightAt f x v r) (h' : IsStraightAt f x w r') :
    IsStraightAt f x (v + w) (r + r') := by
  have h1 : Tendsto (fun y : E × ℝ => (y.1, y.2, y.2)) (𝓝 (x, 0)) (𝓝 (x, 0, 0)) := by
    have : Continuous fun y : E × ℝ => (y.1, y.2, y.2) := by fun_prop
    simpa using this.tendsto (x, 0)
  filter_upwards [h1.eventually (h.add h')] with y hy
  rw [smul_add, ← add_assoc, hy]
  ring

/-- Near `x` the functions `f` and `k` are coordinates along two straight directions. -/
def IsStraightPairAt (f k : E → ℝ) (x : E) : Prop :=
  ∃ v w : E, IsStraightAt f x v 1 ∧ IsStraightAt f x w 0 ∧ IsStraightAt k x v 0 ∧
    IsStraightAt k x w 1

theorem IsStraightPairAt.congr (h : IsStraightPairAt f k x) (hf : f' =ᶠ[𝓝 x] f)
    (hk : k' =ᶠ[𝓝 x] k) : IsStraightPairAt f' k' x := by
  obtain ⟨v, w, h1, h2, h3, h4⟩ := h
  exact ⟨v, w, h1.congr hf, h2.congr hf, h3.congr hk, h4.congr hk⟩

theorem isStraightPairAt_of_section {v : ℝ × ℝ →ₗ[ℝ] E}
    (h : ∀ᶠ y in 𝓝 (x, (0 : ℝ × ℝ)), (f (y.1 + v y.2), k (y.1 + v y.2)) = (f y.1, k y.1) + y.2) :
    IsStraightPairAt f k x := by
  have key (u : ℝ × ℝ) : IsStraightAt f x (v u) u.1 ∧ IsStraightAt k x (v u) u.2 := by
    have h1 : Tendsto (fun y : E × ℝ => (y.1, y.2 • u)) (𝓝 (x, 0)) (𝓝 (x, 0)) := by
      have : Continuous fun y : E × ℝ => (y.1, y.2 • u) := by fun_prop
      simpa using this.tendsto (x, 0)
    have h2 := h1.eventually h
    simp only [map_smul, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h2
    exact eventually_and.1 h2
  exact ⟨v (1, 0), v (0, 1), (key _).1, (key _).1, (key _).2, (key _).2⟩

/-- The norm of the maximum grows at rate one in the radial direction. -/
theorem isStraightAt_norm {ι : Type*} [Fintype ι] {z : ι → ℝ} (hz : z ≠ 0) :
    IsStraightAt (fun y : ι → ℝ => ‖y‖) z (‖z‖⁻¹ • z) 1 := by
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  set ζ := ‖z‖⁻¹ • z with hζ
  -- the coordinates at which the maximum is attained, and the others
  have h1 (i) (hi : |z i| = ‖z‖) : ∀ᶠ y in 𝓝 (z, (0 : ℝ)), |y.1 i + y.2 * ζ i| = |y.1 i| + y.2 := by
    have hc : ContinuousAt (fun y : (ι → ℝ) × ℝ => y.1 i) (z, 0) := by fun_prop
    have hc' : ContinuousAt (fun y : (ι → ℝ) × ℝ => y.1 i + y.2 * ζ i) (z, 0) := by fun_prop
    rcases abs_cases (z i) with ⟨h, -⟩ | ⟨h, -⟩
    · have h0 : 0 < z i := h ▸ hi ▸ hr
      have hz' : ζ i = 1 := by
        rw [hζ, Pi.smul_apply, smul_eq_mul, ← hi, h, inv_mul_cancel₀ h0.ne']
      filter_upwards [hc.eventually_mem (Ioi_mem_nhds h0),
        hc'.eventually_mem (Ioi_mem_nhds (by simpa using h0))] with y hy hy'
      rw [abs_of_pos hy', abs_of_pos hy, hz', mul_one]
    · have h0 : z i < 0 := neg_pos.1 (h ▸ hi ▸ hr)
      have hz' : ζ i = -1 := by
        rw [hζ, Pi.smul_apply, smul_eq_mul, ← hi, h, inv_neg, neg_mul, inv_mul_cancel₀ h0.ne]
      filter_upwards [hc.eventually_mem (Iio_mem_nhds h0),
        hc'.eventually_mem (Iio_mem_nhds (by simpa using h0))] with y hy hy'
      rw [abs_of_neg hy', abs_of_neg hy, hz']
      ring
  have h2 (i) (hi : |z i| ≠ ‖z‖) : ∀ᶠ y in 𝓝 (z, (0 : ℝ)),
      |y.1 i + y.2 * ζ i| < ‖y.1‖ + y.2 ∧ |y.1 i| < ‖y.1 + y.2 • ζ‖ - y.2 := by
    have hi' : |z i| < ‖z‖ := (norm_le_pi_norm z i).lt_of_ne hi
    refine .and ?_ ?_
    · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hi')
    · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hi')
  have h3 : ∀ᶠ y in 𝓝 (z, (0 : ℝ)), 0 < ‖y.1‖ + y.2 ∧ 0 < ‖y.1 + y.2 • ζ‖ - y.2 := by
    refine .and ?_ ?_
    · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hr)
    · exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa using hr)
  have h4 : ∀ᶠ y in 𝓝 (z, (0 : ℝ)), ∀ i, |y.1 i + y.2 * ζ i| ≤ ‖y.1‖ + y.2 ∧
      |y.1 i| ≤ ‖y.1 + y.2 • ζ‖ - y.2 := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : |z i| = ‖z‖
    · filter_upwards [h1 i hi] with y hy
      refine ⟨?_, ?_⟩
      · rw [hy]; gcongr; exact norm_le_pi_norm y.1 i
      · rw [le_sub_iff_add_le, ← hy]; exact norm_le_pi_norm (y.1 + y.2 • ζ) i
    · exact (h2 i hi).mono fun y hy => ⟨hy.1.le, hy.2.le⟩
  filter_upwards [h3, h4] with y h3 h4
  rw [mul_one]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg h3.1.le).2 fun i => (h4 i).1) ?_
  rw [← le_sub_iff_add_le]
  exact (pi_norm_le_iff_of_nonneg h3.2.le).2 fun i => (h4 i).2

/-- The sides, the top and the bottom of a box: a direction in which the function that describes the
box grows, and which has no first coordinate. -/
theorem exists_isStraightAt_box {b L : ℝ} (hL : 0 < L) (hb : -L < b) {x : (Fin 3 → ℝ) × ℝ × ℝ}
    (hx : max (x.2.2 - b) (max (‖x.1‖ - L) (-L - x.2.2)) = 0) :
    ∃ v : (Fin 3 → ℝ) × ℝ × ℝ, v.2.1 = 0 ∧ IsStraightAt
      (fun y : (Fin 3 → ℝ) × ℝ × ℝ => max (y.2.2 - b) (max (‖y.1‖ - L) (-L - y.2.2))) x v 1 := by
  let l : (Fin 3 → ℝ) × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (.snd ℝ _ _)
  refine ⟨(if ‖x.1‖ = L then ‖x.1‖⁻¹ • x.1 else 0, 0, if x.2.2 = b then 1 else -1), rfl,
    isStraightAt_max (by fun_prop) (by fun_prop) (fun h => ?_) fun h =>
      isStraightAt_max (by fun_prop) (by fun_prop) (fun h' => ?_) fun h' => ?_⟩
  · have h0 : x.2.2 = b := by rw [max_eq_left h] at hx; linarith
    simpa [l, h0] using (isStraightAt_linear l x _).sub_const b
  · have h0 : ‖x.1‖ = L := by rw [max_eq_right h, max_eq_left h'] at hx; linarith
    have hz : x.1 ≠ 0 := fun h1 => hL.ne (by rw [← h0, h1, norm_zero])
    have h1 := isStraightAt_norm hz
    rw [if_pos h0]
    exact (h1.comp (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (ℝ × ℝ)) (x := x)
      (v := (‖x.1‖⁻¹ • x.1, 0, if x.2.2 = b then 1 else -1))).sub_const L
  · have h0 : x.2.2 = -L := by rw [max_eq_right h, max_eq_right h'] at hx; linarith
    have h1 := (isStraightAt_linear l x
      (if ‖x.1‖ = L then ‖x.1‖⁻¹ • x.1 else 0, 0, -1)).const_sub (-L)
    rw [h0, if_neg hb.ne]
    simpa [l] using h1

end KirbySiebenmann
