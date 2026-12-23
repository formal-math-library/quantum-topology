/-
A family of flows in dimension three with a handle slide.
-/
import Canon.Lemmas.ComplementaryLemmas.ZPath.HandleSlide.Flow
import Canon.Lemmas.ComplementaryLemmas.ZPath.OddSlide.Function
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The flow of a handle slide in dimension three

A family of fields with two saddles and two minima. In suitable coordinates it is the linear family
of `HandleSlide.Flow` near the saddles. We compute the descending and the ascending manifolds.
-/

open Set Filter Bundle Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas.ZPath.OddSlide

/-- The second coordinate of the field: the linear field `(2 x - 1) Y + b (x - x²)`, read in the
coordinate `w` with `Y = w / (1 - x² w²)`. -/
def wdot (b x w : ℝ) : ℝ :=
  ((2 * x - 1) * w * (1 - x ^ 2 * w ^ 2) + b * (x - x ^ 2) * (1 - x ^ 2 * w ^ 2) ^ 2 -
    2 * x * (x - x ^ 2) * w ^ 3) / (1 + x ^ 2 * w ^ 2)

theorem hasDerivAt_Y {b t C : ℝ} {x w : ℝ → ℝ} (hx : HasDerivAt x (C * (x t - x t ^ 2)) t)
    (hw : HasDerivAt w (C * wdot b (x t) (w t)) t) (hs : 1 - x t ^ 2 * w t ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ w t / (1 - x t ^ 2 * w t ^ 2))
      (C * ((2 * x t - 1) * (w t / (1 - x t ^ 2 * w t ^ 2)) + b * (x t - x t ^ 2))) t := by
  refine (hw.div (((hx.pow 2).mul (hw.pow 2)).const_sub 1) hs).congr_deriv ?_
  have h1 : 1 + x t ^ 2 * w t ^ 2 ≠ 0 := by positivity
  simp [wdot]
  field_simp
  ring

/-- The coordinate `w` of a point with the coordinates `x` and `Y`. -/
def wOf (x Y : ℝ) : ℝ := 2 * Y / (1 + √(1 + 4 * x ^ 2 * Y ^ 2))

theorem exists_wOf (x Y : ℝ) : ∃ D : ℝ, 0 ≤ D ∧ D ^ 2 = 1 + 4 * x ^ 2 * Y ^ 2 ∧
    D = √(1 + 4 * x ^ 2 * Y ^ 2) ∧ wOf x Y = 2 * Y / (1 + D) ∧
    1 - x ^ 2 * wOf x Y ^ 2 = 2 / (1 + D) := by
  have hD := Real.sq_sqrt (show 0 ≤ 1 + 4 * x ^ 2 * Y ^ 2 by positivity)
  have hD0 := Real.sqrt_nonneg (1 + 4 * x ^ 2 * Y ^ 2)
  refine ⟨_, hD0, hD, rfl, rfl, ?_⟩
  rw [wOf]
  generalize √(1 + 4 * x ^ 2 * Y ^ 2) = D at hD hD0
  field_simp
  linear_combination hD

/-- Each point of the plane gives one of the strip. -/
theorem wOf_eq (x Y : ℝ) : 0 < 1 - x ^ 2 * wOf x Y ^ 2 ∧
    wOf x Y / (1 - x ^ 2 * wOf x Y ^ 2) = Y := by
  obtain ⟨D, hD0, hD, -, h1, h2⟩ := exists_wOf x Y
  rw [h2, h1]
  exact ⟨by positivity, by field_simp⟩

/-- The coordinate `w` is determined by `x` and `Y`. -/
theorem wOf_unique {x w : ℝ} (hs : 0 < 1 - x ^ 2 * w ^ 2) :
    wOf x (w / (1 - x ^ 2 * w ^ 2)) = w := by
  obtain ⟨D, hD0, hD, -, h1, h2⟩ := exists_wOf x (w / (1 - x ^ 2 * w ^ 2))
  have e : D = (1 + x ^ 2 * w ^ 2) / (1 - x ^ 2 * w ^ 2) := by
    refine (sq_eq_sq₀ hD0 (by positivity)).1 (hD.trans ?_)
    field_simp
    ring
  have e' : 1 + D = 2 / (1 - x ^ 2 * w ^ 2) := by
    rw [e]
    field_simp
    ring
  rw [h1, e']
  generalize 1 - x ^ 2 * w ^ 2 = s at hs
  field_simp

theorem continuous_wOf : Continuous fun p : ℝ × ℝ ↦ wOf p.1 p.2 := by
  refine Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_
  positivity

/-- Along a solution of the linear equation, `w` has the given derivative. -/
theorem hasDerivAt_wOf {b t : ℝ} {x Y : ℝ → ℝ} (hx : HasDerivAt x (x t - x t ^ 2) t)
    (hY : HasDerivAt Y ((2 * x t - 1) * Y t + b * (x t - x t ^ 2)) t) :
    HasDerivAt (fun t ↦ wOf (x t) (Y t)) (wdot b (x t) (wOf (x t) (Y t))) t := by
  have hx' := hx.differentiableAt
  have hY' := hY.differentiableAt
  have hw : DifferentiableAt ℝ (fun t ↦ wOf (x t) (Y t)) t := by
    unfold wOf
    fun_prop (disch := positivity)
  refine hw.hasDerivAt.congr_deriv ?_
  obtain ⟨hs, hY0⟩ := wOf_eq (x t) (Y t)
  have h := (hw.hasDerivAt.div (((hx.pow 2).mul (hw.hasDerivAt.pow 2)).const_sub 1) hs.ne').unique
    (hY.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ (wOf_eq (x r) (Y r)).2))
  generalize deriv (fun t ↦ wOf (x t) (Y t)) t = e at h ⊢
  simp only [Pi.pow_apply, Pi.mul_apply] at h
  generalize wOf (x t) (Y t) = w at h hs hY0 ⊢
  rw [← hY0] at h
  rw [wdot, eq_div_iff (by positivity)]
  push_cast at h
  field_simp at h
  linear_combination h

/-- A trajectory that meets the strip stays in it. -/
theorem strip_pos {b : ℝ} {x w : ℝ → ℝ} (hx : ∀ t, HasDerivAt x (x t - x t ^ 2) t)
    (hw : ∀ t, HasDerivAt w (wdot b (x t) (w t)) t) {t₀ : ℝ} (h : 0 < 1 - x t₀ ^ 2 * w t₀ ^ 2)
    (t : ℝ) : 0 < 1 - x t ^ 2 * w t ^ 2 := by
  have hxc : Continuous x := continuous_iff_continuousAt.2 fun t ↦ (hx t).continuousAt
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t ↦ (hw t).continuousAt
  let K : ℝ → ℝ := fun t ↦ -(2 * x t ^ 2 * w t) * (x t * w t + b * (x t - x t ^ 2) *
    (1 - x t ^ 2 * w t ^ 2)) / (1 + x t ^ 2 * w t ^ 2)
  have hK : Continuous K := Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity
  have hd (t : ℝ) : HasDerivAt (fun t ↦ (1 - x t ^ 2 * w t ^ 2) *
      Real.exp (-∫ r in t₀..t, K r)) 0 t := by
    refine (((((hx t).pow 2).mul ((hw t).pow 2)).const_sub 1).mul
      (hK.integral_hasStrictDerivAt t₀ t).hasDerivAt.neg.exp).congr_deriv ?_
    simp only [Pi.pow_apply, Pi.mul_apply, K, wdot]
    push_cast
    have : 1 + x t ^ 2 * w t ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t t₀
  simp only [intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one] at this
  exact pos_of_mul_pos_left (this ▸ h) (Real.exp_pos _).le

/-- The trajectories that tend to a saddle are those of the linear equation. -/
theorem exists_trajectory_iff {l : Filter ℝ} [l.NeBot] {b c x₀ w₀ : ℝ} :
    (∃ x w : ℝ → ℝ, (∀ t, HasDerivAt x (x t - x t ^ 2) t) ∧
      (∀ t, HasDerivAt w (wdot b (x t) (w t)) t) ∧ x 0 = x₀ ∧ w 0 = w₀ ∧ Tendsto x l (𝓝 c) ∧
      Tendsto w l (𝓝 0)) ↔
    0 < 1 - x₀ ^ 2 * w₀ ^ 2 ∧ ∃ γ : ℝ → Fin 2 → ℝ, (∀ t, HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t ∧
      HasDerivAt (γ · 1) ((2 * γ t 0 - 1) * γ t 1 + b * (γ t 0 - γ t 0 ^ 2)) t) ∧
      γ 0 = ![x₀, w₀ / (1 - x₀ ^ 2 * w₀ ^ 2)] ∧ Tendsto (γ · 0) l (𝓝 c) ∧
      Tendsto (γ · 1) l (𝓝 0) := by
  constructor
  · rintro ⟨x, w, hx, hw, rfl, rfl, hxl, hwl⟩
    have hl : Tendsto (fun t ↦ 1 - x t ^ 2 * w t ^ 2) l (𝓝 1) := by
      simpa using ((hxl.pow 2).mul (hwl.pow 2)).const_sub 1
    obtain ⟨t₀, ht₀⟩ := (hl.eventually (lt_mem_nhds one_pos)).exists
    have hs := strip_pos hx hw ht₀
    refine ⟨hs 0, fun t ↦ ![x t, w t / (1 - x t ^ 2 * w t ^ 2)], fun t ↦ ⟨hx t, ?_⟩, rfl, hxl, ?_⟩
    · have := hasDerivAt_Y (C := 1) (by simpa using hx t) (by simpa using hw t) (hs t).ne'
      simpa using this
    · have := hwl.div hl one_ne_zero
      rwa [zero_div] at this
  · rintro ⟨hs, γ, h, h0, hx, hY⟩
    have hx0 : γ 0 0 = x₀ := congrFun h0 0
    have hY0 : γ 0 1 = w₀ / (1 - x₀ ^ 2 * w₀ ^ 2) := congrFun h0 1
    refine ⟨(γ · 0), fun t ↦ wOf (γ t 0) (γ t 1), fun t ↦ (h t).1,
      fun t ↦ hasDerivAt_wOf (h t).1 (h t).2, hx0, ?_, hx, ?_⟩
    · simp only [hx0, hY0, wOf_unique hs]
    · have h0 : wOf c 0 = 0 := by simp [wOf]
      rw [← h0]
      exact (continuous_wOf.tendsto (c, 0)).comp (hx.prodMk_nhds hY)

/-- A field along the fibres. -/
def ξ (z : Tot) : Fin 3 → ℝ := ![z.2 0 ^ 2 - z.2 0, -wdot z.proj (z.2 0) (z.2 1), z.2 2]

/-- The critical locus of the point `(c, e, 0)`. -/
def locus (c e : ℝ) : Set Tot := {z | z.2 = ![c, e, 0]}

theorem trajectory_iff {b : ℝ} {γ : ℝ → Fin 3 → ℝ} :
    IsVerticalTrajectory (E := Bundle.Trivial ℝ (Fin 3 → ℝ)) ξ b γ ↔
      ∀ t, HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t ∧
        HasDerivAt (γ · 1) (wdot b (γ t 0) (γ t 1)) t ∧ HasDerivAt (γ · 2) (-γ t 2) t := by
  have h0 (t : ℝ) : (-ξ (⟨b, γ t⟩ : Tot)) 0 = γ t 0 - γ t 0 ^ 2 := by simp [ξ]
  have h1 (t : ℝ) : (-ξ (⟨b, γ t⟩ : Tot)) 1 = wdot b (γ t 0) (γ t 1) := by simp [ξ]
  have h2 (t : ℝ) : (-ξ (⟨b, γ t⟩ : Tot)) 2 = -γ t 2 := by simp [ξ]
  refine forall_congr' fun t ↦ hasDerivAt_pi.trans (forall_three.trans ?_)
  change HasDerivAt (γ · 0) ((-ξ (⟨b, γ t⟩ : Tot)) 0) t ∧
    HasDerivAt (γ · 1) ((-ξ (⟨b, γ t⟩ : Tot)) 1) t ∧
      HasDerivAt (γ · 2) ((-ξ (⟨b, γ t⟩ : Tot)) 2) t ↔ _
  rw [h0, h1, h2]

theorem exists_tendsto_iff {l : Filter ℝ} {b c e : ℝ} {γ : ℝ → Fin 3 → ℝ} :
    (∃ y ∈ locus c e, Tendsto (fun t ↦ fiberPoint b (γ t)) l (𝓝 y)) ↔
      Tendsto (γ · 0) l (𝓝 c) ∧ Tendsto (γ · 1) l (𝓝 e) ∧ Tendsto (γ · 2) l (𝓝 0) := by
  constructor
  · rintro ⟨y, hy, h⟩
    have h := (HandleSlide.continuous_snd.tendsto y).comp h
    rw [show y.2 = ![c, e, 0] from hy] at h
    exact forall_three.1 (tendsto_pi_nhds.1 h)
  · intro h
    exact ⟨⟨b, ![c, e, 0]⟩, rfl, (HandleSlide.continuous_mk.tendsto (b, ![c, e, 0])).comp
      (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.2 (forall_three.2 h)))⟩

theorem mem_descendingManifold_iff {b c e : ℝ} {z : Fin 3 → ℝ} :
    (⟨b, z⟩ : Tot) ∈ descendingManifold ξ (locus c e) ↔
      ∃ γ : ℝ → Fin 3 → ℝ, (∀ t, HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t ∧
        HasDerivAt (γ · 1) (wdot b (γ t 0) (γ t 1)) t ∧ HasDerivAt (γ · 2) (-γ t 2) t) ∧ γ 0 = z ∧
        Tendsto (γ · 0) atBot (𝓝 c) ∧ Tendsto (γ · 1) atBot (𝓝 e) ∧ Tendsto (γ · 2) atBot (𝓝 0) :=
  exists_congr fun _ ↦ and_congr trajectory_iff (and_congr Iff.rfl exists_tendsto_iff)

theorem mem_ascendingManifold_iff {b c e : ℝ} {z : Fin 3 → ℝ} :
    (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ (locus c e) ↔
      ∃ γ : ℝ → Fin 3 → ℝ, (∀ t, HasDerivAt (γ · 0) (γ t 0 - γ t 0 ^ 2) t ∧
        HasDerivAt (γ · 1) (wdot b (γ t 0) (γ t 1)) t ∧ HasDerivAt (γ · 2) (-γ t 2) t) ∧ γ 0 = z ∧
        Tendsto (γ · 0) atTop (𝓝 c) ∧ Tendsto (γ · 1) atTop (𝓝 e) ∧ Tendsto (γ · 2) atTop (𝓝 0) :=
  exists_congr fun _ ↦ and_congr trajectory_iff (and_congr Iff.rfl exists_tendsto_iff)

theorem eq_mul_exp {v : ℝ → ℝ} (h : ∀ t, HasDerivAt v (-v t) t) (t : ℝ) :
    v t * Real.exp t = v 0 := by
  have hd (t : ℝ) : HasDerivAt (fun t ↦ v t * Real.exp t) 0 t :=
    ((h t).mul (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  have := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t 0
  simpa using this

theorem hasDerivAt_exp_neg (a t : ℝ) :
    HasDerivAt (fun t ↦ a * Real.exp (-t)) (-(a * Real.exp (-t))) t :=
  ((hasDerivAt_neg t).exp.const_mul a).congr_deriv (by ring)

/-- The descending manifold of a saddle. -/
theorem mem_descendingManifold_saddle {b c : ℝ} {z : Fin 3 → ℝ} :
    (⟨b, z⟩ : Tot) ∈ descendingManifold ξ (locus c 0) ↔ 0 < 1 - z 0 ^ 2 * z 1 ^ 2 ∧
      (⟨b, ![z 0, z 1 / (1 - z 0 ^ 2 * z 1 ^ 2)]⟩ : HandleSlide.Tot) ∈
        descendingManifold HandleSlide.ξ (HandleSlide.locus c) ∧ z 2 = 0 := by
  rw [HandleSlide.mem_descendingManifold_iff, ← and_assoc, ← exists_trajectory_iff,
    mem_descendingManifold_iff]
  constructor
  · rintro ⟨γ, h, rfl, h0, h1, h2⟩
    refine ⟨⟨_, _, fun t ↦ (h t).1, fun t ↦ (h t).2.1, rfl, rfl, h0, h1⟩, ?_⟩
    have := h2.mul Real.tendsto_exp_atBot
    rw [mul_zero] at this
    exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦
      (eq_mul_exp (fun t ↦ (h t).2.2) t).symm) this
  · rintro ⟨⟨x, w, hx, hw, hx0, hw0, hxl, hwl⟩, h2⟩
    refine ⟨fun t ↦ ![x t, w t, 0], fun t ↦ ⟨hx t, hw t, ?_⟩, funext (forall_three.2
      ⟨hx0, hw0, h2.symm⟩), hxl, hwl, tendsto_const_nhds⟩
    simpa using hasDerivAt_const t (0 : ℝ)

/-- The ascending manifold of a saddle. -/
theorem mem_ascendingManifold_saddle {b c : ℝ} {z : Fin 3 → ℝ} :
    (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ (locus c 0) ↔ 0 < 1 - z 0 ^ 2 * z 1 ^ 2 ∧
      (⟨b, ![z 0, z 1 / (1 - z 0 ^ 2 * z 1 ^ 2)]⟩ : HandleSlide.Tot) ∈
        ascendingManifold HandleSlide.ξ (HandleSlide.locus c) := by
  rw [HandleSlide.mem_ascendingManifold_iff, ← exists_trajectory_iff, mem_ascendingManifold_iff]
  constructor
  · rintro ⟨γ, h, rfl, h0, h1, -⟩
    exact ⟨_, _, fun t ↦ (h t).1, fun t ↦ (h t).2.1, rfl, rfl, h0, h1⟩
  · rintro ⟨x, w, hx, hw, hx0, hw0, hxl, hwl⟩
    refine ⟨fun t ↦ ![x t, w t, z 2 * Real.exp (-t)], fun t ↦ ⟨hx t, hw t,
      hasDerivAt_exp_neg _ _⟩, funext (forall_three.2 ⟨hx0, hw0, by simp⟩), hxl, hwl, ?_⟩
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (z 2)

theorem mem_descendingManifold_zero {b : ℝ} {z : Fin 3 → ℝ} :
    (⟨b, z⟩ : Tot) ∈ descendingManifold ξ (locus 0 0) ↔ 0 < 1 - z 0 ^ 2 * z 1 ^ 2 ∧ z 0 ∈ Ico 0 1 ∧
      6 * (1 - z 0) * z 1 = b * z 0 * (3 - 2 * z 0) * (1 - z 0 ^ 2 * z 1 ^ 2) ∧ z 2 = 0 := by
  rw [mem_descendingManifold_saddle, HandleSlide.mem_descendingManifold_zero]
  refine and_congr_right fun hs ↦ ?_
  rw [← and_assoc]
  refine and_congr_left fun _ ↦ and_congr_right fun _ ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← mul_div_assoc, div_eq_iff hs.ne']

theorem mem_ascendingManifold_zero {b : ℝ} {z : Fin 3 → ℝ} :
    (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ (locus 0 0) ↔ z 0 = 0 := by
  rw [mem_ascendingManifold_saddle, HandleSlide.mem_ascendingManifold_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨by simp [h], h⟩⟩

theorem mem_descendingManifold_one {b : ℝ} {z : Fin 3 → ℝ} :
    (⟨b, z⟩ : Tot) ∈ descendingManifold ξ (locus 1 0) ↔ z 0 = 1 ∧ z 1 ^ 2 < 1 ∧ z 2 = 0 := by
  rw [mem_descendingManifold_saddle, HandleSlide.mem_descendingManifold_one]
  refine ⟨fun ⟨hs, h0, h2⟩ ↦ ⟨h0, ?_, h2⟩, fun ⟨h0, h1, h2⟩ ↦ ⟨?_, h0, h2⟩⟩
  · rw [show z 0 = 1 from h0] at hs
    linarith
  · rw [h0]
    linarith

theorem mem_ascendingManifold_one {b : ℝ} {z : Fin 3 → ℝ} :
    (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ (locus 1 0) ↔ 0 < 1 - z 0 ^ 2 * z 1 ^ 2 ∧ z 0 ∈ Ioc 0 1 ∧
      6 * z 0 * z 1 = -(b * (1 - z 0) * (1 + 2 * z 0)) * (1 - z 0 ^ 2 * z 1 ^ 2) := by
  rw [mem_ascendingManifold_saddle, HandleSlide.mem_ascendingManifold_one]
  refine and_congr_right fun hs ↦ and_congr_right fun _ ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← mul_div_assoc, div_eq_iff hs.ne']

/-- The descending manifold of a minimum is the minimum. -/
theorem eq_of_mem_descendingManifold {b e : ℝ} (he : e ^ 2 = 1) {z : Fin 3 → ℝ}
    (hz : (⟨b, z⟩ : Tot) ∈ descendingManifold ξ (locus 1 e)) : z = ![1, e, 0] := by
  obtain ⟨γ, h, rfl, h0, h1, h2⟩ := mem_descendingManifold_iff.1 hz
  have hx (t : ℝ) : γ t 0 = 1 := le_antisymm (HandleSlide.logistic_mem' (fun t ↦ (h t).1) t).2
    (le_of_tendsto h0 ((eventually_le_atBot t).mono fun r hr ↦
      HandleSlide.monotone_of_logistic (fun t ↦ (h t).1) hr))
  have hw (t : ℝ) : HasDerivAt (γ · 1) (γ t 1 * (1 - γ t 1 ^ 2) / (1 + γ t 1 ^ 2)) t :=
    (h t).2.1.congr_deriv (by rw [hx, wdot]; ring)
  have hs : Antitone fun t ↦ (1 - γ t 1 ^ 2) ^ 2 :=
    antitone_of_hasDerivAt_nonpos
      (f' := fun t ↦ -(4 * γ t 1 ^ 2 * (1 - γ t 1 ^ 2) ^ 2 / (1 + γ t 1 ^ 2)))
      (fun t ↦ ((((hw t).pow 2).const_sub 1).pow 2).congr_deriv (by
        simp only [Pi.pow_apply]
        push_cast
        ring)) fun t ↦ neg_nonpos.2 (by positivity)
  have hs0 (t : ℝ) : 1 - γ t 1 ^ 2 = 0 := by
    have hl := ((h1.pow 2).const_sub 1).pow 2
    rw [he, sub_self, zero_pow two_ne_zero] at hl
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (ge_of_tendsto hl
      ((eventually_le_atBot t).mono fun r hr ↦ hs hr)) (sq_nonneg _))
  have hc (t : ℝ) : γ t 1 = γ 0 1 := is_const_of_deriv_eq_zero
    (fun t ↦ (hw t).differentiableAt) (fun t ↦ by rw [(hw t).deriv, hs0]; simp) t 0
  refine funext (forall_three.2 ⟨hx 0, tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦
    (hc t).symm) h1, ?_⟩)
  have := h2.mul Real.tendsto_exp_atBot
  rw [mul_zero] at this
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦
    (eq_mul_exp (fun t ↦ (h t).2.2) t).symm) this

theorem wOf_inv {x y : ℝ} (hy : 0 < y) : wOf x y⁻¹ = 2 / (y + √(y ^ 2 + 4 * x ^ 2)) := by
  have h : √(1 + 4 * x ^ 2 * y⁻¹ ^ 2) = √(y ^ 2 + 4 * x ^ 2) / y := by
    rw [eq_div_iff hy.ne', ← Real.sqrt_sq hy.le, ← Real.sqrt_mul (by positivity),
      Real.sqrt_sq hy.le]
    congr 1
    field_simp
  rw [wOf, h]
  field_simp

/-- A solution of the logistic equation that tends to `1`. -/
theorem exists_logistic {x₀ : ℝ} (hx₀ : x₀ ∈ Ioc 0 1) : ∃ x W : ℝ → ℝ,
    (∀ t, HasDerivAt x (x t - x t ^ 2) t) ∧ (∀ t, HasDerivAt W (x t * W t) t) ∧ x 0 = x₀ ∧ W 0 = 1 ∧
      (∀ t, 0 < x t) ∧ Tendsto x atTop (𝓝 1) ∧ Tendsto W atTop atTop := by
  have hW (t : ℝ) : 0 < 1 - x₀ + x₀ * Real.exp t :=
    add_pos_of_nonneg_of_pos (sub_nonneg.2 hx₀.2) (mul_pos hx₀.1 (Real.exp_pos t))
  have hd (t : ℝ) := (Real.hasDerivAt_exp t).const_mul x₀
  have hl : Tendsto (fun t ↦ 1 - x₀ + x₀ * Real.exp t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_exp_atTop.const_mul_atTop hx₀.1)
  refine ⟨fun t ↦ x₀ * Real.exp t / (1 - x₀ + x₀ * Real.exp t), fun t ↦ 1 - x₀ + x₀ * Real.exp t,
    fun t ↦ ((hd t).div ((hd t).const_add (1 - x₀)) (hW t).ne').congr_deriv ?_,
    fun t ↦ ((hd t).const_add (1 - x₀)).congr_deriv (div_mul_cancel₀ _ (hW t).ne').symm, by simp,
    by simp, fun t ↦ div_pos (mul_pos hx₀.1 (Real.exp_pos t)) (hW t), ?_, hl⟩
  · have := (hW t).ne'
    field_simp
  · have h1 := ((tendsto_const_nhds (x := 1 - x₀)).div_atTop hl).const_sub 1
    rw [sub_zero] at h1
    refine h1.congr fun t ↦ ?_
    have := (hW t).ne'
    field_simp
    ring

/-- The part in the strip of the ascending manifold of the minimum `(1, 1, 0)`. -/
theorem mem_ascendingManifold_min {b : ℝ} {z : Fin 3 → ℝ} (hs : 0 < 1 - z 0 ^ 2 * z 1 ^ 2)
    (hx : z 0 ∈ Ioc 0 1) : (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ (locus 1 1) ↔
      0 < 6 * z 0 * z 1 + b * (1 - z 0) * (1 + 2 * z 0) * (1 - z 0 ^ 2 * z 1 ^ 2) := by
  rw [mem_ascendingManifold_iff]
  constructor
  · rintro ⟨γ, h, rfl, h0, h1, -⟩
    have hst := strip_pos (fun t ↦ (h t).1) (fun t ↦ (h t).2.1) hs
    have hM (t : ℝ) : HasDerivAt (fun t ↦ (6 * γ t 0 * (γ t 1 / (1 - γ t 0 ^ 2 * γ t 1 ^ 2)) +
        b * (1 + γ t 0 - 2 * γ t 0 ^ 2)) * γ t 0 * Real.exp (-t)) 0 t := by
      have hY := hasDerivAt_Y (C := 1) (by simpa using (h t).1) (by simpa using (h t).2.1)
        (hst t).ne'
      have hx := (h t).1
      refine (((((hx.const_mul 6).mul hY).add (((hx.const_add 1).sub
        ((hx.pow 2).const_mul 2)).const_mul b)).mul hx).mul
        (hasDerivAt_neg t).exp).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.add_apply]
      push_cast
      ring
    have hN : Tendsto (fun t ↦ 6 * γ t 0 * γ t 1 + b * (1 + γ t 0 - 2 * γ t 0 ^ 2) *
        (1 - γ t 0 ^ 2 * γ t 1 ^ 2)) atTop (𝓝 6) := by
      have := ((h0.const_mul 6).mul h1).add (((((h0.const_add 1).sub
        ((h0.pow 2).const_mul 2)).const_mul b)).mul (((h0.pow 2).mul (h1.pow 2)).const_sub 1))
      rwa [show (6 * 1 * 1 + b * (1 + 1 - 2 * 1 ^ 2) * (1 - 1 ^ 2 * 1 ^ 2) : ℝ) = 6 by ring] at this
    have hE (t : ℝ) : 6 * γ t 0 * γ t 1 + b * (1 + γ t 0 - 2 * γ t 0 ^ 2) *
        (1 - γ t 0 ^ 2 * γ t 1 ^ 2) = (6 * γ t 0 * (γ t 1 / (1 - γ t 0 ^ 2 * γ t 1 ^ 2)) +
          b * (1 + γ t 0 - 2 * γ t 0 ^ 2)) * (1 - γ t 0 ^ 2 * γ t 1 ^ 2) := by
      have := (hst t).ne'
      field_simp
    obtain ⟨t, ht, ht0⟩ := ((hN.eventually (lt_mem_nhds (show (0 : ℝ) < 6 by norm_num))).and
      (eventually_ge_atTop 0)).exists
    have hxt : 0 < γ t 0 :=
      hx.1.trans_le (HandleSlide.monotone_of_logistic (fun t ↦ (h t).1) ht0)
    have hc := is_const_of_deriv_eq_zero (fun t ↦ (hM t).differentiableAt)
      (fun t ↦ (hM t).deriv) t 0
    simp only [neg_zero, Real.exp_zero, mul_one] at hc
    rw [hE] at ht
    have h2 := mul_pos (mul_pos (pos_of_mul_pos_left ht (hst t).le) hxt) (Real.exp_pos (-t))
    rw [hc] at h2
    have h3 := mul_pos (pos_of_mul_pos_left h2 hx.1.le) hs
    rw [← hE] at h3
    refine h3.trans_eq ?_
    ring
  · intro h
    obtain ⟨x, W, hxd, hWd, hx0, hW0, hxp, hxl, hWl⟩ := exists_logistic hx
    obtain ⟨E, hE⟩ : ∃ E, E = 6 * z 0 * (z 1 / (1 - z 0 ^ 2 * z 1 ^ 2)) +
      b * (1 + z 0 - 2 * z 0 ^ 2) := ⟨_, rfl⟩
    have hE0 : 0 < E := by
      refine pos_of_mul_pos_left (b := 1 - z 0 ^ 2 * z 1 ^ 2) (h.trans_eq ?_) hs.le
      rw [hE]
      field_simp
      ring
    have hnum : Tendsto (fun t ↦ E * W t + -(b * (1 + x t - 2 * x t ^ 2))) atTop atTop :=
      (hWl.const_mul_atTop hE0).atTop_add
        (((hxl.const_add 1).sub ((hxl.pow 2).const_mul 2)).const_mul b).neg
    have hY (t : ℝ) : HasDerivAt (fun t ↦ (E * W t + -(b * (1 + x t - 2 * x t ^ 2))) / (6 * x t))
        ((2 * x t - 1) * ((E * W t + -(b * (1 + x t - 2 * x t ^ 2))) / (6 * x t)) +
          b * (x t - x t ^ 2)) t := by
      have := (hxp t).ne'
      refine ((((hWd t).const_mul E).add (((((hxd t).const_add 1).sub
        (((hxd t).pow 2).const_mul 2)).const_mul b).neg)).div ((hxd t).const_mul 6)
        (by positivity)).congr_deriv ?_
      simp only [Pi.sub_apply, Pi.pow_apply, Pi.add_apply, Pi.neg_apply]
      push_cast
      field_simp
      ring
    refine ⟨fun t ↦ ![x t, wOf (x t) ((E * W t + -(b * (1 + x t - 2 * x t ^ 2))) / (6 * x t)),
      z 2 * Real.exp (-t)], fun t ↦ ⟨hxd t, hasDerivAt_wOf (hxd t) (hY t), hasDerivAt_exp_neg _ _⟩,
      funext (forall_three.2 ⟨hx0, ?_, by simp⟩), hxl, ?_, ?_⟩
    · have : (E * W 0 + -(b * (1 + x 0 - 2 * x 0 ^ 2))) / (6 * x 0) =
          z 1 / (1 - z 0 ^ 2 * z 1 ^ 2) := by
        have := hx.1.ne'
        rw [hx0, hW0, hE, div_eq_iff (by positivity)]
        ring
      change wOf (x 0) _ = _
      rw [this, hx0, wOf_unique hs]
    · have hy := (hxl.const_mul 6).div_atTop hnum
      have hl : Tendsto (fun t ↦ 2 / ((6 * x t) / (E * W t + -(b * (1 + x t - 2 * x t ^ 2))) +
          √(((6 * x t) / (E * W t + -(b * (1 + x t - 2 * x t ^ 2)))) ^ 2 + 4 * x t ^ 2))) atTop
          (𝓝 (2 / (0 + √(0 ^ 2 + 4 * 1 ^ 2)))) :=
        tendsto_const_nhds.div (hy.add (((hy.pow 2).add ((hxl.pow 2).const_mul 4)).sqrt))
          (by positivity)
      rw [show (2 / (0 + √(0 ^ 2 + 4 * 1 ^ 2)) : ℝ) = 1 by
        rw [show (0 ^ 2 + 4 * 1 ^ 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]
        norm_num] at hl
      refine hl.congr' ((hnum.eventually_gt_atTop 0).mono fun t ht ↦ ?_)
      have := hxp t
      rw [← wOf_inv (by positivity), inv_div]
      rfl
    · simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (z 2)

/-- The symmetry that exchanges the two minima. -/
theorem mem_ascendingManifold_neg {b e : ℝ} {z : Fin 3 → ℝ}
    (hz : (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ (locus 1 e)) :
    (⟨-b, ![z 0, -z 1, z 2]⟩ : Tot) ∈ ascendingManifold ξ (locus 1 (-e)) := by
  obtain ⟨γ, h, rfl, h0, h1, h2⟩ := mem_ascendingManifold_iff.1 hz
  exact mem_ascendingManifold_iff.2 ⟨fun t ↦ ![γ t 0, -γ t 1, γ t 2], fun t ↦ ⟨(h t).1,
    (h t).2.1.neg.congr_deriv (by simp [wdot]; ring), (h t).2.2⟩, rfl, h0, h1.neg, h2⟩

/-- The part in the strip of the ascending manifold of a minimum. -/
theorem mem_ascendingManifold_min' {b e : ℝ} (he : e = 1 ∨ e = -1) {z : Fin 3 → ℝ}
    (hs : 0 < 1 - z 0 ^ 2 * z 1 ^ 2) (hx : z 0 ∈ Ioc 0 1) :
    (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ (locus 1 e) ↔
      0 < e * (6 * z 0 * z 1 + b * (1 - z 0) * (1 + 2 * z 0) * (1 - z 0 ^ 2 * z 1 ^ 2)) := by
  rcases he with rfl | rfl
  · rw [mem_ascendingManifold_min hs hx, one_mul]
  · have e1 : (⟨b, z⟩ : Tot) ∈ ascendingManifold ξ (locus 1 (-1)) ↔
        (⟨-b, ![z 0, -z 1, z 2]⟩ : Tot) ∈ ascendingManifold ξ (locus 1 1) := by
      refine ⟨fun h ↦ by simpa using mem_ascendingManifold_neg h, fun h ↦ ?_⟩
      have := mem_ascendingManifold_neg h
      rwa [neg_neg, show ![![z 0, -z 1, z 2] 0, -![z 0, -z 1, z 2] 1, ![z 0, -z 1, z 2] 2] = z from
        funext (forall_three.2 ⟨rfl, neg_neg _, rfl⟩)] at this
    rw [e1, mem_ascendingManifold_min (z := ![z 0, -z 1, z 2]) (by simpa using hs) hx]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring_nf

end ComplementaryLemmas.ZPath.OddSlide
