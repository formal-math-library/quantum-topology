/-
A family of planar fields with two saddles and two minima.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide.Flow
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A family of planar fields

A family of fields on the plane with the saddles `p = (0, 0)` and `q = (1, 0)` and the minima
`(1, 1)` and `(1, -1)`. In the region `x² y² < 1`, with the coordinate `v = y / (1 - x² y²)` in
place of `y`, the equation of the trajectories is linear in `v`.

## Main definitions

* `ComplementaryLemmas.ZPath.SlideComplex.vel`: the velocity of the trajectories.
* `ComplementaryLemmas.ZPath.SlideComplex.ξ`: the field, which is minus the velocity.
* `ComplementaryLemmas.ZPath.SlideComplex.downP`, `ComplementaryLemmas.ZPath.SlideComplex.upQ`: functions that
  vanish on the descending manifold of `p` and on the ascending manifold of `q`.
* `ComplementaryLemmas.ZPath.SlideComplex.height`: the coordinate `y` in terms of `x` and `v`.
-/

open Set Filter Bundle
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.SlideComplex

open HandleSlide (Tot)

/-- The velocity of the trajectories in the fibre over `b`. -/
def vel (b : ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![w 0 - w 0 ^ 2, ((2 * w 0 - 1) * w 1 - w 0 ^ 2 * w 1 ^ 3 +
    2 * b * (w 0 - w 0 ^ 2) * (1 - w 0 ^ 2 * w 1 ^ 2) ^ 2) / (1 + w 0 ^ 2 * w 1 ^ 2)]

/-- The first component of the velocity. -/
theorem vel_zero (b : ℝ) (w : Fin 2 → ℝ) : vel b w 0 = w 0 - w 0 ^ 2 := rfl

/-- The second component of the velocity. -/
theorem vel_one (b : ℝ) (w : Fin 2 → ℝ) : vel b w 1 = ((2 * w 0 - 1) * w 1 - w 0 ^ 2 * w 1 ^ 3 +
    2 * b * (w 0 - w 0 ^ 2) * (1 - w 0 ^ 2 * w 1 ^ 2) ^ 2) / (1 + w 0 ^ 2 * w 1 ^ 2) := rfl

theorem continuous_vel (b : ℝ) : Continuous (vel b) := by
  refine continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · simp only [vel_zero]
    fun_prop
  · simp only [vel_one]
    exact Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by positivity

/-- The field along the fibres. -/
def ξ (z : Tot) : Fin 2 → ℝ := -vel z.proj z.2

/-- A function that vanishes on the descending manifold of `p`. -/
def downP (b : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  3 * (1 - w 0) * w 1 - b * w 0 * (3 - 2 * w 0) * (1 - w 0 ^ 2 * w 1 ^ 2)

/-- A function that vanishes on the ascending manifold of `q`. -/
def upQ (b : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  3 * w 0 * w 1 + b * (1 - w 0) * (1 + 2 * w 0) * (1 - w 0 ^ 2 * w 1 ^ 2)

/-- The rate at which `downP` decays along the trajectories. -/
def rateP (b : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  1 - w 0 + 2 * w 0 ^ 2 * w 1 * (w 0 * w 1 + 2 * b * (w 0 - w 0 ^ 2) * (1 - w 0 ^ 2 * w 1 ^ 2)) /
    (1 + w 0 ^ 2 * w 1 ^ 2)

/-- The rate at which `upQ` grows along the trajectories. -/
def rateQ (b : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  w 0 * (1 - w 0 ^ 2 * w 1 ^ 2) * (1 - 4 * b * w 0 * w 1 * (w 0 - w 0 ^ 2)) /
    (1 + w 0 ^ 2 * w 1 ^ 2)

theorem continuous_rateP (b : ℝ) : Continuous (rateP b) :=
  (by fun_prop : Continuous fun w : Fin 2 → ℝ ↦ 1 - w 0).add
    (Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by positivity)

theorem continuous_rateQ (b : ℝ) : Continuous (rateQ b) :=
  Continuous.div (by fun_prop) (by fun_prop) fun w ↦ by positivity

theorem continuous_downP (b : ℝ) : Continuous (downP b) := by
  unfold downP
  fun_prop

theorem continuous_upQ (b : ℝ) : Continuous (upQ b) := by
  unfold upQ
  fun_prop

section Derivatives

variable {b c t : ℝ} {w : ℝ → Fin 2 → ℝ}

/-- The function `downP` decays along the trajectories. -/
theorem hasDerivAt_downP (h : HasDerivAt w (c • vel b (w t)) t) :
    HasDerivAt (fun t ↦ downP b (w t)) (-(c * rateP b (w t) * downP b (w t))) t := by
  have hx : HasDerivAt (fun t ↦ w t 0) (c * vel b (w t) 0) t := hasDerivAt_pi.1 h 0
  have hy : HasDerivAt (fun t ↦ w t 1) (c * vel b (w t) 1) t := hasDerivAt_pi.1 h 1
  have hq : HasDerivAt (fun t ↦ 1 - w t 0 ^ 2 * w t 1 ^ 2) _ t :=
    ((hx.fun_pow 2).mul (hy.fun_pow 2)).const_sub 1
  refine ((((hx.const_sub 1).const_mul 3).mul hy).sub (((hx.const_mul b).mul
    ((hx.const_mul 2).const_sub 3)).mul hq)).congr_deriv ?_
  simp only [vel_zero, vel_one, downP, rateP, Pi.mul_apply]
  have : 1 + w t 0 ^ 2 * w t 1 ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The function `upQ` grows along the trajectories. -/
theorem hasDerivAt_upQ (h : HasDerivAt w (c • vel b (w t)) t) :
    HasDerivAt (fun t ↦ upQ b (w t)) (c * rateQ b (w t) * upQ b (w t)) t := by
  have hx : HasDerivAt (fun t ↦ w t 0) (c * vel b (w t) 0) t := hasDerivAt_pi.1 h 0
  have hy : HasDerivAt (fun t ↦ w t 1) (c * vel b (w t) 1) t := hasDerivAt_pi.1 h 1
  have hq : HasDerivAt (fun t ↦ 1 - w t 0 ^ 2 * w t 1 ^ 2) _ t :=
    ((hx.fun_pow 2).mul (hy.fun_pow 2)).const_sub 1
  refine (((hx.const_mul 3).mul hy).add ((((hx.const_sub 1).const_mul b).mul
    ((hx.const_mul 2).const_add 1)).mul hq)).congr_deriv ?_
  simp only [vel_zero, vel_one, upQ, rateQ, Pi.mul_apply]
  have : 1 + w t 0 ^ 2 * w t 1 ^ 2 ≠ 0 := by positivity
  field_simp
  ring

end Derivatives

/-- The solution `y` of `v = y / (1 - x² y²)` with `x² y² < 1`. -/
def height (x v : ℝ) : ℝ := 2 * v / (1 + √(1 + 4 * x ^ 2 * v ^ 2))

/-- The solution lies in the region `x² y² < 1`. -/
theorem sq_height_lt (x v : ℝ) : x ^ 2 * height x v ^ 2 < 1 := by
  have h1 := Real.sqrt_nonneg (1 + 4 * x ^ 2 * v ^ 2)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + 4 * x ^ 2 * v ^ 2 by positivity)
  rw [height, div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
  nlinarith

/-- The equation that defines `height`. -/
theorem height_spec (x v : ℝ) : v * (1 - x ^ 2 * height x v ^ 2) = height x v := by
  have h1 := Real.sqrt_nonneg (1 + 4 * x ^ 2 * v ^ 2)
  have h2 := Real.sq_sqrt (show 0 ≤ 1 + 4 * x ^ 2 * v ^ 2 by positivity)
  rw [height]
  generalize √(1 + 4 * x ^ 2 * v ^ 2) = s at h1 h2 ⊢
  have h3 : 1 + s ≠ 0 := by positivity
  field_simp
  linear_combination v * h2

/-- The equation has one solution in the region `x² y² < 1`. -/
theorem height_eq {x y v : ℝ} (h : x ^ 2 * y ^ 2 < 1) (hv : v * (1 - x ^ 2 * y ^ 2) = y) :
    height x v = y := by
  have h1 : 0 < 1 - x ^ 2 * y ^ 2 := by linarith
  have h2 : √(1 + 4 * x ^ 2 * v ^ 2) = (1 + x ^ 2 * y ^ 2) / (1 - x ^ 2 * y ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    obtain rfl : v = y / (1 - x ^ 2 * y ^ 2) := by rw [eq_div_iff h1.ne', hv]
    field_simp
    ring
  have h3 : 1 + (1 + x ^ 2 * y ^ 2) / (1 - x ^ 2 * y ^ 2) = 2 / (1 - x ^ 2 * y ^ 2) := by
    field_simp
    ring
  rw [height, h2, h3, div_div_eq_mul_div, mul_assoc, hv, mul_div_cancel_left₀ _ two_ne_zero]

/-- A point of the region `x² y² < 1` in terms of `x` and `v`. -/
theorem height_div {w : Fin 2 → ℝ} (h : w 0 ^ 2 * w 1 ^ 2 < 1) :
    ![w 0, height (w 0) (w 1 / (1 - w 0 ^ 2 * w 1 ^ 2))] = w :=
  funext (Fin.forall_fin_two.2 ⟨rfl, height_eq h (div_mul_cancel₀ _ (sub_pos.2 h).ne')⟩)

/-- Reflection in the line `y = 0`. -/
theorem height_mul {τ : ℝ} (hτ : τ ^ 2 = 1) (x v : ℝ) : height x (τ * v) = τ * height x v := by
  rw [height, height, mul_pow, hτ, one_mul, mul_left_comm, mul_div_assoc]

theorem continuous_height : Continuous fun z : ℝ × ℝ ↦ height z.1 z.2 := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun z ↦ ?_
  have := Real.sqrt_nonneg (1 + 4 * z.1 ^ 2 * z.2 ^ 2)
  positivity

/-- If `v` grows without bound, the point tends to the minimum `(1, 1)`. -/
theorem tendsto_height {l : Filter ℝ} {x v : ℝ → ℝ} (hx : Tendsto x l (𝓝 1))
    (hv : Tendsto v l atTop) : Tendsto (fun t ↦ height (x t) (v t)) l (𝓝 1) := by
  have h1 : Tendsto (fun t ↦ 2 / ((v t)⁻¹ + √((v t)⁻¹ ^ 2 + 4 * x t ^ 2))) l
      (𝓝 (2 / (0 + √(0 ^ 2 + 4 * 1 ^ 2)))) := by
    have hi := tendsto_inv_atTop_zero.comp hv
    exact tendsto_const_nhds.div (hi.add (((hi.pow 2).add ((hx.pow 2).const_mul 4)).sqrt))
      (by norm_num)
  have h2 : (2 : ℝ) / (0 + √(0 ^ 2 + 4 * 1 ^ 2)) = 1 := by
    rw [show (0 : ℝ) ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 0] with t ht
  have h3 : √(1 + 4 * x t ^ 2 * v t ^ 2) = v t * √((v t)⁻¹ ^ 2 + 4 * x t ^ 2) := by
    rw [show 1 + 4 * x t ^ 2 * v t ^ 2 = v t ^ 2 * ((v t)⁻¹ ^ 2 + 4 * x t ^ 2) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq ht.le]
  rw [height, h3]
  have h4 := Real.sqrt_nonneg ((v t)⁻¹ ^ 2 + 4 * x t ^ 2)
  field_simp

/-- Solutions in the coordinates `x` and `v`. -/
theorem hasDerivAt_height {b t : ℝ} {x v : ℝ → ℝ} (hx : HasDerivAt x (x t - x t ^ 2) t)
    (hv : HasDerivAt v ((2 * x t - 1) * v t + 2 * b * (x t - x t ^ 2)) t) :
    HasDerivAt (fun t ↦ ![x t, height (x t) (v t)]) (vel b ![x t, height (x t) (v t)]) t := by
  have hd : DifferentiableAt ℝ (fun t ↦ height (x t) (v t)) t := by
    have h1 := hx.differentiableAt
    have h2 := hv.differentiableAt
    have h3 := Real.sqrt_nonneg (1 + 4 * x t ^ 2 * v t ^ 2)
    refine DifferentiableAt.div (by fun_prop)
      (DifferentiableAt.const_add _ (DifferentiableAt.sqrt (by fun_prop) ?_)) ?_ <;> positivity
  obtain ⟨y', hy⟩ : ∃ y', HasDerivAt (fun t ↦ height (x t) (v t)) y' t := ⟨_, hd.hasDerivAt⟩
  refine hasDerivAt_pi.2 (Fin.forall_fin_two.2 ⟨hx, hy.congr_deriv ?_⟩)
  have h1 := hv.mul (((hx.fun_pow 2).mul (hy.fun_pow 2)).const_sub 1)
  have h2 := h1.unique (hy.congr_of_eventuallyEq (.of_forall fun t ↦ height_spec (x t) (v t)))
  have h3 := height_spec (x t) (v t)
  simp only [Pi.mul_apply] at h2
  norm_num at h2
  refine Eq.trans ?_ (vel_one b ![x t, height (x t) (v t)]).symm
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize height (x t) (v t) = y at h2 h3 ⊢
  rw [eq_div_iff (by positivity)]
  linear_combination (-(1 - x t ^ 2 * y ^ 2)) * h2 - (-(2 * x t - 1) * (1 - x t ^ 2 * y ^ 2) +
    2 * x t ^ 2 * y * y' + 2 * x t * (x t - x t ^ 2) * y ^ 2) * h3

section Manifolds

variable {b : ℝ} {w : Fin 2 → ℝ} {S : Set Tot}

/-- A curve in a fibre tends to a point of `S` if its coordinates do. -/
theorem tendsto_fiberPoint_iff {γ : ℝ → Fin 2 → ℝ} {l : Filter ℝ} [l.NeBot] :
    (∃ y ∈ S, Tendsto (fun t ↦ fiberPoint (E := Bundle.Trivial ℝ (Fin 2 → ℝ)) b (γ t)) l (𝓝 y)) ↔
      ∃ c, (⟨b, c⟩ : Tot) ∈ S ∧ Tendsto γ l (𝓝 c) := by
  constructor
  · rintro ⟨⟨b', c⟩, hy, hlim⟩
    have h2 : Tendsto (fun _ : ℝ ↦ b) l (𝓝 b') := (HandleSlide.continuous_proj.tendsto _).comp hlim
    obtain rfl : b' = b := tendsto_nhds_unique h2 tendsto_const_nhds
    exact ⟨c, hy, (HandleSlide.continuous_snd.tendsto _).comp hlim⟩
  · rintro ⟨c, hy, hlim⟩
    exact ⟨_, hy, (HandleSlide.continuous_mk.tendsto (b, c)).comp
      (tendsto_const_nhds.prodMk_nhds hlim)⟩

/-- The descending manifold in terms of the velocity. -/
theorem mem_descendingManifold : (⟨b, w⟩ : Tot) ∈ descendingManifold ξ S ↔ ∃ γ : ℝ → Fin 2 → ℝ,
    (∀ t, HasDerivAt γ (vel b (γ t)) t) ∧ γ 0 = w ∧
      ∃ c, (⟨b, c⟩ : Tot) ∈ S ∧ Tendsto γ atBot (𝓝 c) :=
  exists_congr fun γ ↦ and_congr
    (forall_congr' fun t ↦ iff_of_eq (congrArg (HasDerivAt γ · t) (neg_neg (vel b (γ t)))))
    (and_congr Iff.rfl tendsto_fiberPoint_iff)

/-- The ascending manifold in terms of the velocity. -/
theorem mem_ascendingManifold : (⟨b, w⟩ : Tot) ∈ ascendingManifold ξ S ↔ ∃ γ : ℝ → Fin 2 → ℝ,
    (∀ t, HasDerivAt γ (vel b (γ t)) t) ∧ γ 0 = w ∧
      ∃ c, (⟨b, c⟩ : Tot) ∈ S ∧ Tendsto γ atTop (𝓝 c) :=
  exists_congr fun γ ↦ and_congr
    (forall_congr' fun t ↦ iff_of_eq (congrArg (HasDerivAt γ · t) (neg_neg (vel b (γ t)))))
    (and_congr Iff.rfl tendsto_fiberPoint_iff)

end Manifolds

end ComplementaryLemmas.ZPath.SlideComplex
