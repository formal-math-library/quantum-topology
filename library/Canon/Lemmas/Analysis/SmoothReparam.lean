/-
Smooth increasing reparametrisations of the real line with prescribed affine germs.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Smooth reparametrisations of the line

Collars of manifolds are stretched, squeezed and shifted by diffeomorphisms of the line which are
a given affine map near one end and another affine map near the other.  This file constructs them.

## Main results

* `SmoothReparam.step a b`: a smooth monotone function equal to `0` on `(-∞, a]` and to `1` on
  `[b, ∞)`, a rescaling of Mathlib's `Real.smoothTransition`.
* `SmoothReparam.exists_contDiff_deriv_pos_eq_affine`: two increasing affine functions `f₀`, `f₁`
  with `f₀ a < f₁ b`, `a < b`, are interpolated by a smooth function with positive derivative
  which is `f₀` on `(-∞, a]` and `f₁` on `[b, ∞)`.
* `SmoothReparam.diffeomorph`: a smooth function with positive derivative tending to `±∞` at
  `±∞` is a diffeomorphism of the line.
* `SmoothReparam.exists_diffeomorph_eq_affine`: the interpolating function as a diffeomorphism.
-/

open scoped ContDiff Topology Manifold
open Filter

noncomputable section

namespace SmoothReparam

/-- The smooth step from `0` on `(-∞, a]` to `1` on `[b, ∞)`. -/
def step (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

/-- The step function is smooth. -/
theorem contDiff_step (a b : ℝ) : ContDiff ℝ ∞ (step a b) := by
  unfold step
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The step function vanishes to the left of `a`. -/
theorem step_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : step a b t = 0 := by
  unfold step
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

/-- The step function is `1` to the right of `b`. -/
theorem step_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : step a b t = 1 := by
  unfold step
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- The step function is nonnegative. -/
theorem step_nonneg (a b t : ℝ) : 0 ≤ step a b t := Real.smoothTransition.nonneg _

/-- The step function is at most `1`. -/
theorem step_le_one (a b t : ℝ) : step a b t ≤ 1 := Real.smoothTransition.le_one _

/-- The step function is monotone. -/
theorem monotone_step {a b : ℝ} (hab : a < b) : Monotone (step a b) := by
  intro s t hst
  unfold step
  apply Real.smoothTransition.monotone
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- The derivative of the step function is nonnegative. -/
theorem deriv_step_nonneg {a b : ℝ} (hab : a < b) (t : ℝ) : 0 ≤ deriv (step a b) t :=
  (monotone_step hab).deriv_nonneg

/-- The derivative of the step function vanishes to the left of `a`. -/
theorem deriv_step_of_le {a b t : ℝ} (hab : a < b) (ht : t ≤ a) : deriv (step a b) t = 0 := by
  apply IsLocalMin.deriv_eq_zero
  filter_upwards with s
  rw [step_of_le hab ht]
  exact step_nonneg a b s

/-- The derivative of the step function vanishes to the right of `b`. -/
theorem deriv_step_of_ge {a b t : ℝ} (hab : a < b) (ht : b ≤ t) : deriv (step a b) t = 0 := by
  apply IsLocalMax.deriv_eq_zero
  filter_upwards with s
  rw [step_of_ge hab ht]
  exact step_le_one a b s

/-- The step function has its `deriv` as derivative at every point. -/
theorem hasDerivAt_step (a b t : ℝ) : HasDerivAt (step a b) (deriv (step a b) t) t :=
  ((contDiff_step a b).differentiable (by simp)).differentiableAt.hasDerivAt

/-- Interpolation between two increasing affine functions: if `a < b` and the value at `a` of
`t ↦ α₀ * t + β₀` is below the value at `b` of `t ↦ α₁ * t + β₁` (both slopes positive), then some
smooth function with everywhere positive derivative agrees with the first on `(-∞, a]` and with the
second on `[b, ∞)`. -/
theorem exists_contDiff_deriv_pos_eq_affine {a b α₀ β₀ α₁ β₁ : ℝ} (hab : a < b) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (h : α₀ * a + β₀ < α₁ * b + β₁) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ t, 0 < deriv φ t) ∧ (∀ t, t ≤ a → φ t = α₀ * t + β₀) ∧
      ∀ t, b ≤ t → φ t = α₁ * t + β₁ := by
  -- the gap between the two values, and the length `δ` of the two transition intervals
  set D : ℝ := α₁ * b + β₁ - (α₀ * a + β₀) with hD
  have hDpos : 0 < D := by rw [hD]; linarith
  have hαpos : 0 < α₀ + α₁ := by linarith
  set δ : ℝ := min ((b - a) / 2) (D / (2 * (α₀ + α₁))) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : 2 * δ ≤ b - a := by
    have := min_le_left ((b - a) / 2) (D / (2 * (α₀ + α₁)))
    rw [← hδ] at this; linarith
  have hδ2 : 2 * ((α₀ + α₁) * δ) ≤ D := by
    have h2 := min_le_right ((b - a) / 2) (D / (2 * (α₀ + α₁)))
    rw [← hδ, le_div_iff₀ (by positivity)] at h2
    linarith
  -- the intermediate affine function `t ↦ ε * (t - a) + c` of small slope `ε`
  set c : ℝ := α₀ * (a + δ) + β₀ with hc
  set top : ℝ := α₁ * (b - δ) + β₁ with htop
  have hgap : D / 2 ≤ top - c := by rw [htop, hc, hD] at *; nlinarith
  set ε : ℝ := (top - c) / (2 * (b - a)) with hε
  have hεpos : 0 < ε := by rw [hε]; apply div_pos <;> linarith
  have hεba : ε * (b - a) = (top - c) / 2 := by
    have hne : b - a ≠ 0 := by linarith
    rw [hε]; field_simp
  set χ₁ : ℝ → ℝ := step a (a + δ) with hχ₁
  set χ₂ : ℝ → ℝ := step (b - δ) b with hχ₂
  have h1 : a < a + δ := by linarith
  have h2 : b - δ < b := by linarith
  refine ⟨fun t => α₀ * t + β₀ + χ₁ t * (ε * (t - a) + c - (α₀ * t + β₀)) +
    χ₂ t * (α₁ * t + β₁ - (ε * (t - a) + c)), ?_, ?_, ?_, ?_⟩
  · have e1 : ContDiff ℝ ∞ χ₁ := contDiff_step _ _
    have e2 : ContDiff ℝ ∞ χ₂ := contDiff_step _ _
    fun_prop
  · intro t
    have hd : HasDerivAt (fun t => α₀ * t + β₀ + χ₁ t * (ε * (t - a) + c - (α₀ * t + β₀)) +
        χ₂ t * (α₁ * t + β₁ - (ε * (t - a) + c)))
        (α₀ + (deriv χ₁ t * (ε * (t - a) + c - (α₀ * t + β₀)) + χ₁ t * (ε - α₀)) +
          (deriv χ₂ t * (α₁ * t + β₁ - (ε * (t - a) + c)) + χ₂ t * (α₁ - ε))) t := by
      have d1 : HasDerivAt χ₁ (deriv χ₁ t) t := hasDerivAt_step _ _ _
      have d2 : HasDerivAt χ₂ (deriv χ₂ t) t := hasDerivAt_step _ _ _
      have l0 : HasDerivAt (fun t : ℝ => α₀ * t + β₀) α₀ t := by
        simpa using ((hasDerivAt_id t).const_mul α₀).add_const β₀
      have lg : HasDerivAt (fun t : ℝ => ε * (t - a) + c) ε t := by
        simpa using (((hasDerivAt_id t).sub_const a).const_mul ε).add_const c
      have l1 : HasDerivAt (fun t : ℝ => α₁ * t + β₁) α₁ t := by
        simpa using ((hasDerivAt_id t).const_mul α₁).add_const β₁
      exact (l0.add (d1.mul (lg.sub l0))).add (d2.mul (l1.sub lg))
    rw [hd.deriv]
    -- the two bump terms are nonnegative
    have b1 : 0 ≤ deriv χ₁ t * (ε * (t - a) + c - (α₀ * t + β₀)) := by
      rcases le_or_gt t a with hta | hta
      · rw [hχ₁, deriv_step_of_le h1 hta]; simp
      rcases le_or_gt (a + δ) t with hta' | hta'
      · rw [hχ₁, deriv_step_of_ge h1 hta']; simp
      · apply mul_nonneg (deriv_step_nonneg h1 t)
        have : 0 ≤ ε * (t - a) := mul_nonneg hεpos.le (by linarith)
        rw [hc]; nlinarith
    have b2 : 0 ≤ deriv χ₂ t * (α₁ * t + β₁ - (ε * (t - a) + c)) := by
      rcases le_or_gt t (b - δ) with hta | hta
      · rw [hχ₂, deriv_step_of_le h2 hta]; simp
      rcases le_or_gt b t with hta' | hta'
      · rw [hχ₂, deriv_step_of_ge h2 hta']; simp
      · apply mul_nonneg (deriv_step_nonneg h2 t)
        have : ε * (t - a) ≤ ε * (b - a) := mul_le_mul_of_nonneg_left (by linarith) hεpos.le
        have : α₁ * (b - δ) ≤ α₁ * t := mul_le_mul_of_nonneg_left hta.le hα₁.le
        rw [htop] at hεba hgap; nlinarith
    -- the convex combination of the three slopes is positive
    have c1 : 0 ≤ χ₂ t := step_nonneg _ _ _
    have c2 : χ₁ t ≤ 1 := step_le_one _ _ _
    have c3 : χ₂ t ≤ χ₁ t := by
      rcases le_or_gt t (b - δ) with hta | hta
      · rw [hχ₂, step_of_le h2 hta]; exact step_nonneg _ _ _
      · rw [hχ₁, step_of_ge h1 (by linarith)]; exact step_le_one _ _ _
    have key : 0 < (1 - χ₁ t) * α₀ + (χ₁ t - χ₂ t) * ε + χ₂ t * α₁ := by
      rcases eq_or_lt_of_le c2 with e | e
      · rcases eq_or_lt_of_le c3 with e' | e'
        · rw [e'] at *; rw [e]; simp; exact hα₁
        · have : 0 < (χ₁ t - χ₂ t) * ε := mul_pos (by linarith) hεpos
          have : 0 ≤ χ₂ t * α₁ := mul_nonneg c1 hα₁.le
          rw [e] at *; simp; linarith
      · have : 0 < (1 - χ₁ t) * α₀ := mul_pos (by linarith) hα₀
        have : 0 ≤ (χ₁ t - χ₂ t) * ε := mul_nonneg (by linarith) hεpos.le
        have : 0 ≤ χ₂ t * α₁ := mul_nonneg c1 hα₁.le
        linarith
    nlinarith
  · intro t ht
    simp only [hχ₁, hχ₂]
    rw [step_of_le h1 ht, step_of_le h2 (by linarith)]
    ring
  · intro t ht
    simp only [hχ₁, hχ₂]
    rw [step_of_ge h1 (by linarith), step_of_ge h2 ht]
    ring

variable {φ : ℝ → ℝ}

/-- A function that is an increasing affine function near `+∞` tends to `+∞`. -/
theorem tendsto_atTop_of_eq_affine {b α β : ℝ} (hα : 0 < α) (h : ∀ t, b ≤ t → φ t = α * t + β) :
    Tendsto φ atTop atTop := by
  have h1 : Tendsto (fun t : ℝ => α * t + β) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hα)
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop b] with t ht
  exact (h t ht).symm

/-- A function that is an increasing affine function near `-∞` tends to `-∞`. -/
theorem tendsto_atBot_of_eq_affine {a α β : ℝ} (hα : 0 < α) (h : ∀ t, t ≤ a → φ t = α * t + β) :
    Tendsto φ atBot atBot := by
  have h1 : Tendsto (fun t : ℝ => α * t + β) atBot atBot :=
    tendsto_atBot_add_const_right _ _ (tendsto_id.const_mul_atBot hα)
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot a] with t ht
  exact (h t ht).symm

/-- A smooth function on the line with positive derivative which tends to `±∞` at `±∞`, as a
homeomorphism of the line. -/
def homeomorph (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (htop : Tendsto φ atTop atTop) (hbot : Tendsto φ atBot atBot) : ℝ ≃ₜ ℝ :=
  ((strictMono_of_deriv_pos hd).orderIsoOfSurjective φ
    (hφ.continuous.surjective htop hbot)).toHomeomorph

/-- The homeomorphism `SmoothReparam.homeomorph φ` is the function `φ`. -/
theorem homeomorph_apply (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (htop : Tendsto φ atTop atTop) (hbot : Tendsto φ atBot atBot) (t : ℝ) :
    homeomorph φ hφ hd htop hbot t = φ t := rfl

/-- The inverse of `SmoothReparam.homeomorph φ` is smooth. -/
theorem contDiff_homeomorph_symm (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (htop : Tendsto φ atTop atTop) (hbot : Tendsto φ atBot atBot) :
    ContDiff ℝ ∞ (homeomorph φ hφ hd htop hbot).symm := by
  rw [contDiff_iff_contDiffAt]
  intro y
  set e := homeomorph φ hφ hd htop hbot with he
  have hdiff : DifferentiableAt ℝ φ (e.symm y) :=
    (hφ.differentiable (by simp)).differentiableAt
  exact e.toOpenPartialHomeomorph.contDiffAt_symm_deriv (f₀' := deriv φ (e.symm y))
    (hd _).ne' (Set.mem_univ y) hdiff.hasDerivAt hφ.contDiffAt

/-- A smooth function on the line with positive derivative which tends to `±∞` at `±∞`, as a
diffeomorphism of the line. -/
def diffeomorph (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (htop : Tendsto φ atTop atTop) (hbot : Tendsto φ atBot atBot) : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ where
  toEquiv := (homeomorph φ hφ hd htop hbot).toEquiv
  contMDiff_toFun := contMDiff_iff_contDiff.2 hφ
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_homeomorph_symm hφ hd htop hbot)

/-- The diffeomorphism `SmoothReparam.diffeomorph φ` is the function `φ`. -/
theorem diffeomorph_apply (hφ : ContDiff ℝ ∞ φ) (hd : ∀ t, 0 < deriv φ t)
    (htop : Tendsto φ atTop atTop) (hbot : Tendsto φ atBot atBot) (t : ℝ) :
    diffeomorph φ hφ hd htop hbot t = φ t := rfl

/-- Interpolation between two increasing affine functions by a diffeomorphism of the line: if
`a < b` and the value at `a` of `t ↦ α₀ * t + β₀` is below the value at `b` of `t ↦ α₁ * t + β₁`
(both slopes positive), some strictly increasing diffeomorphism of the line agrees with the first
on `(-∞, a]` and with the second on `[b, ∞)`; its inverse is the inverse affine map on the
corresponding half-lines. -/
theorem exists_diffeomorph_eq_affine {a b α₀ β₀ α₁ β₁ : ℝ} (hab : a < b) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (h : α₀ * a + β₀ < α₁ * b + β₁) :
    ∃ Φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ, StrictMono Φ ∧ (∀ t, 0 < deriv Φ t) ∧
      (∀ t, t ≤ a → Φ t = α₀ * t + β₀) ∧ (∀ t, b ≤ t → Φ t = α₁ * t + β₁) ∧
      (∀ s, s ≤ α₀ * a + β₀ → Φ.symm s = (s - β₀) / α₀) ∧
      ∀ s, α₁ * b + β₁ ≤ s → Φ.symm s = (s - β₁) / α₁ := by
  obtain ⟨φ, hφ, hd, h0, h1⟩ := exists_contDiff_deriv_pos_eq_affine hab hα₀ hα₁ h
  have htop := tendsto_atTop_of_eq_affine hα₁ h1
  have hbot := tendsto_atBot_of_eq_affine hα₀ h0
  refine ⟨diffeomorph φ hφ hd htop hbot, strictMono_of_deriv_pos hd, hd, h0, h1, ?_, ?_⟩
  · intro s hs
    have hle : (s - β₀) / α₀ ≤ a := by
      rw [div_le_iff₀ hα₀]; linarith
    refine (diffeomorph φ hφ hd htop hbot).toEquiv.symm_apply_eq.2 ?_
    change s = φ ((s - β₀) / α₀)
    rw [h0 _ hle]
    field_simp
    ring
  · intro s hs
    have hle : b ≤ (s - β₁) / α₁ := by
      rw [le_div_iff₀ hα₁]; linarith
    refine (diffeomorph φ hφ hd htop hbot).toEquiv.symm_apply_eq.2 ?_
    change s = φ ((s - β₁) / α₁)
    rw [h1 _ hle]
    field_simp
    ring

end SmoothReparam
