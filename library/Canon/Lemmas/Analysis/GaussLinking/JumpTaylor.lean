/-
Two families of curves at a transversal double point: the jump of the Gauss integral over a small
square of parameters.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpModel

/-!
# Families of curves at a transversal double point

Let `c₁ u`, `c₂ u` be two families of curves in `ℝ × ℝ × ℝ`, twice continuously differentiable in
`(u, s)`, with `c₁ 0 s₀ = c₂ 0 t₀`.  By Taylor's formula the difference
`c₁ u (s₀ + σ) - c₂ u (t₀ + τ)` agrees to second order at the origin with `u w + σ A - τ B`, where
`A`, `B` are the velocities of the two curves at the common point and `w` is the velocity of
separation (`GaussLinking.exists_family_bounds`).  If `A`, `B`, `w` are linearly independent, the
integral of the Gauss integrand over a small square of parameters around `(s₀, t₀)` jumps by
`4 π sign (det (A, B, w))` as `u` passes through `0`
(`GaussLinking.tendsto_integral_gaussIntegrand_family_box`).
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

/-! ### Taylor's formula to first and second order -/

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- A map that is continuously differentiable at a point is Lipschitz at that point. -/
theorem exists_norm_sub_le_of_contDiffAt {f : E → F} {x : E} (hf : ContDiffAt ℝ 1 f x) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ y, ‖y - x‖ ≤ δ → ‖f y - f x‖ ≤ K * ‖y - x‖ := by
  obtain ⟨K, t, ht, hL⟩ := hf.exists_lipschitzOnWith
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp ht
  refine ⟨K, ε / 2, K.coe_nonneg, by positivity, fun y hy => ?_⟩
  have hy' : y ∈ t := hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith)
  have hx' : x ∈ t := hball (Metric.mem_ball_self hε)
  have := hL.dist_le_mul y hy' x hx'
  simpa [dist_eq_norm] using this

/-- Taylor's formula to second order: a twice continuously differentiable map differs from its
affine approximation at `x` by at most a constant times the square of the distance to `x`. -/
theorem exists_norm_sub_fderiv_le_of_contDiff {f : E → F} (hf : ContDiff ℝ 2 f) (x : E) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧
      ∀ y, ‖y - x‖ ≤ δ → ‖f y - f x - fderiv ℝ f x (y - x)‖ ≤ K * ‖y - x‖ ^ 2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  obtain ⟨K, δ, hK0, hδ, hK⟩ := exists_norm_sub_le_of_contDiffAt (h1.contDiffAt (x := x))
  refine ⟨K, δ, hK0, hδ, fun y hy => ?_⟩
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  set g : E → F := fun z => f z - fderiv ℝ f x (z - x) with hg
  have hgd : ∀ z, HasFDerivAt g (fderiv ℝ f z - fderiv ℝ f x) z := by
    intro z
    exact (hfd z).hasFDerivAt.sub
      ((fderiv ℝ f x).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x))
  have hbound : ∀ z ∈ Metric.closedBall x ‖y - x‖, ‖fderiv ℝ g z‖ ≤ K * ‖y - x‖ := by
    intro z hz
    rw [(hgd z).fderiv]
    have hz' : ‖z - x‖ ≤ ‖y - x‖ := by simpa [dist_eq_norm] using hz
    calc ‖fderiv ℝ f z - fderiv ℝ f x‖ ≤ K * ‖z - x‖ := hK z (hz'.trans hy)
      _ ≤ K * ‖y - x‖ := mul_le_mul_of_nonneg_left hz' hK0
  have key := (convex_closedBall x ‖y - x‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hgd z).differentiableAt) hbound (Metric.mem_closedBall_self (norm_nonneg _))
    (by simp [dist_eq_norm] : y ∈ Metric.closedBall x ‖y - x‖)
  simp only [hg, sub_self, map_zero, sub_zero] at key
  calc ‖f y - f x - fderiv ℝ f x (y - x)‖ = ‖f y - fderiv ℝ f x (y - x) - f x‖ := by
        congr 1
        abel
    _ ≤ K * ‖y - x‖ * ‖y - x‖ := key
    _ = K * ‖y - x‖ ^ 2 := by ring

end Taylor

/-! ### Partial derivatives of a family of curves -/

/-- The velocity of a curve of a differentiable family is a partial derivative of the family. -/
theorem deriv_family_eq_fderiv {c : ℝ → ℝ → ℝ × ℝ × ℝ}
    (h : Differentiable ℝ (fun p : ℝ × ℝ => c p.1 p.2)) (u s : ℝ) :
    deriv (c u) s = fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) (u, s) (0, 1) := by
  have h1 : HasDerivAt (fun s : ℝ => ((u, s) : ℝ × ℝ)) (0, 1) s :=
    (hasDerivAt_const s u).prodMk (hasDerivAt_id s)
  exact ((h (u, s)).hasFDerivAt.comp_hasDerivAt s h1).deriv

/-- The velocity of a point of a differentiable family of curves is a partial derivative of the
family. -/
theorem deriv_family_param_eq_fderiv {c : ℝ → ℝ → ℝ × ℝ × ℝ}
    (h : Differentiable ℝ (fun p : ℝ × ℝ => c p.1 p.2)) (u s : ℝ) :
    deriv (fun v => c v s) u = fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) (u, s) (1, 0) := by
  have h1 : HasDerivAt (fun v : ℝ => ((v, s) : ℝ × ℝ)) (1, 0) u :=
    (hasDerivAt_id u).prodMk (hasDerivAt_const u s)
  exact ((h (u, s)).hasFDerivAt.comp_hasDerivAt u h1).deriv

/-- The velocities of the curves of a twice continuously differentiable family depend continuously
on both parameters. -/
theorem continuous_deriv_family {c : ℝ → ℝ → ℝ × ℝ × ℝ}
    (h : ContDiff ℝ 2 (fun p : ℝ × ℝ => c p.1 p.2)) :
    Continuous fun p : ℝ × ℝ => deriv (c p.1) p.2 := by
  have hd : Differentiable ℝ (fun p : ℝ × ℝ => c p.1 p.2) := h.differentiable (by norm_num)
  have e : (fun p : ℝ × ℝ => deriv (c p.1) p.2)
      = fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) p (0, 1) := by
    funext p
    exact deriv_family_eq_fderiv hd p.1 p.2
  rw [e]
  exact (h.continuous_fderiv (by norm_num)).clm_apply continuous_const

variable {c₁ c₂ : ℝ → ℝ → ℝ × ℝ × ℝ} {s₀ t₀ : ℝ}

/-- The velocity of a curve of a twice continuously differentiable family is Lipschitz at each
point in both parameters. -/
theorem exists_deriv_family_bound {c : ℝ → ℝ → ℝ × ℝ × ℝ}
    (h : ContDiff ℝ 2 (fun p : ℝ × ℝ => c p.1 p.2)) (s₀ : ℝ) :
    ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ ∀ u σ, |u| ≤ δ → |σ| ≤ δ →
      ‖deriv (c u) (s₀ + σ) - deriv (c 0) s₀‖ ≤ K * (|u| + |σ|) := by
  have hd : Differentiable ℝ (fun p : ℝ × ℝ => c p.1 p.2) := h.differentiable (by norm_num)
  have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ (fun p : ℝ × ℝ => c p.1 p.2) p (0, 1)) :=
    (h.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  obtain ⟨K, δ, hK0, hδ, hK⟩ :=
    exists_norm_sub_le_of_contDiffAt (h1.contDiffAt (x := ((0 : ℝ), s₀)))
  refine ⟨K, δ, hK0, hδ, fun u σ hu hσ => ?_⟩
  have e : ((u, s₀ + σ) : ℝ × ℝ) - (0, s₀) = (u, σ) := by simp
  have hn : ‖((u, σ) : ℝ × ℝ)‖ ≤ δ := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le hu hσ
  have hn' : ‖((u, σ) : ℝ × ℝ)‖ ≤ |u| + |σ| := by
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  have key := hK (u, s₀ + σ) (by rw [e]; exact hn)
  rw [e] at key
  rw [deriv_family_eq_fderiv hd, deriv_family_eq_fderiv hd]
  exact key.trans (mul_le_mul_of_nonneg_left hn' hK0)

/-- **Taylor's formula at a double point of two families of curves.**  If `c₁ 0 s₀ = c₂ 0 t₀`, the
difference `c₁ u (s₀ + σ) - c₂ u (t₀ + τ)` agrees to second order at the origin with
`u w + σ A - τ B`, where `A`, `B` are the velocities of the two curves at the common point and `w`
is the difference of the velocities of the two moving points; the velocities of the curves agree
to first order with `A` and `B`. -/
theorem exists_family_bounds (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2)) (h0 : c₁ 0 s₀ = c₂ 0 t₀) :
    ∃ K δ : ℝ, 0 < δ ∧
      (∀ u σ, |u| ≤ δ → |σ| ≤ δ →
        ‖deriv (c₁ u) (s₀ + σ) - deriv (c₁ 0) s₀‖ ≤ K * (|u| + |σ|)) ∧
      (∀ u τ, |u| ≤ δ → |τ| ≤ δ →
        ‖deriv (c₂ u) (t₀ + τ) - deriv (c₂ 0) t₀‖ ≤ K * (|u| + |τ|)) ∧
      ∀ u σ τ, |u| ≤ δ → |σ| ≤ δ → |τ| ≤ δ →
        ‖c₁ u (s₀ + σ) - c₂ u (t₀ + τ)
            - (u • (deriv (fun v => c₁ v s₀) 0 - deriv (fun v => c₂ v t₀) 0)
              + σ • deriv (c₁ 0) s₀ - τ • deriv (c₂ 0) t₀)‖ ≤ K * (|u| + |σ| + |τ|) ^ 2 := by
  have hd₁ : Differentiable ℝ (fun p : ℝ × ℝ => c₁ p.1 p.2) := h₁.differentiable (by norm_num)
  have hd₂ : Differentiable ℝ (fun p : ℝ × ℝ => c₂ p.1 p.2) := h₂.differentiable (by norm_num)
  obtain ⟨K₁, δ₁, hK₁, hδ₁, hb₁⟩ := exists_deriv_family_bound h₁ s₀
  obtain ⟨K₂, δ₂, hK₂, hδ₂, hb₂⟩ := exists_deriv_family_bound h₂ t₀
  -- the difference as a map of three variables
  set X : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun q => c₁ q.1 (s₀ + q.2.1) - c₂ q.1 (t₀ + q.2.2) with hX
  set L₁ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hL₁
  set L₂ : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) with hL₂
  have hφ₁ : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ × ℝ => ((q.1, s₀ + q.2.1) : ℝ × ℝ)) L₁ q :=
    fun q => HasFDerivAt.prodMk hasFDerivAt_fst
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_add s₀)
  have hφ₂ : ∀ q : ℝ × ℝ × ℝ, HasFDerivAt (fun q : ℝ × ℝ × ℝ => ((q.1, t₀ + q.2.2) : ℝ × ℝ)) L₂ q :=
    fun q => HasFDerivAt.prodMk hasFDerivAt_fst
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.const_add t₀)
  have hXc : ContDiff ℝ 2 X := by
    refine ContDiff.sub ?_ ?_
    · exact h₁.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_fst.comp contDiff_snd)))
    · exact h₂.comp (contDiff_fst.prodMk (contDiff_const.add (contDiff_snd.comp contDiff_snd)))
  have hXd : HasFDerivAt X
      ((fderiv ℝ (fun p : ℝ × ℝ => c₁ p.1 p.2) (0, s₀)).comp L₁
        - (fderiv ℝ (fun p : ℝ × ℝ => c₂ p.1 p.2) (0, t₀)).comp L₂) 0 := by
    have a1 : HasFDerivAt (fun p : ℝ × ℝ => c₁ p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => c₁ p.1 p.2) (0, s₀))
        ((fun q : ℝ × ℝ × ℝ => ((q.1, s₀ + q.2.1) : ℝ × ℝ)) 0) := by
      simpa using (hd₁ (0, s₀)).hasFDerivAt
    have a2 : HasFDerivAt (fun p : ℝ × ℝ => c₂ p.1 p.2)
        (fderiv ℝ (fun p : ℝ × ℝ => c₂ p.1 p.2) (0, t₀))
        ((fun q : ℝ × ℝ × ℝ => ((q.1, t₀ + q.2.2) : ℝ × ℝ)) 0) := by
      simpa using (hd₂ (0, t₀)).hasFDerivAt
    exact (a1.comp 0 (hφ₁ 0)).sub (a2.comp 0 (hφ₂ 0))
  obtain ⟨K₃, δ₃, hK₃, hδ₃, hb₃⟩ := exists_norm_sub_fderiv_le_of_contDiff hXc 0
  have hX0 : X 0 = 0 := by
    simp only [hX, Prod.fst_zero, Prod.snd_zero, add_zero]
    exact sub_eq_zero.mpr h0
  refine ⟨max K₁ (max K₂ K₃), min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), ?_, ?_, ?_⟩
  · intro u σ hu hσ
    refine (hb₁ u σ (hu.trans (min_le_left _ _)) (hσ.trans (min_le_left _ _))).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro u τ hu hτ
    refine (hb₂ u τ (hu.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans ?_
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
  · intro u σ τ hu hσ hτ
    have hδ' : min δ₁ (min δ₂ δ₃) ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
    have hn : ‖((u, σ, τ) : ℝ × ℝ × ℝ)‖ ≤ δ₃ := by
      simp only [Prod.norm_mk, Real.norm_eq_abs]
      exact max_le (hu.trans hδ') (max_le (hσ.trans hδ') (hτ.trans hδ'))
    have hn' : ‖((u, σ, τ) : ℝ × ℝ × ℝ)‖ ≤ |u| + |σ| + |τ| := by
      simp only [Prod.norm_mk, Real.norm_eq_abs]
      refine max_le ?_ (max_le ?_ ?_) <;> linarith [abs_nonneg u, abs_nonneg σ, abs_nonneg τ]
    have key := hb₃ (u, σ, τ) (by rw [sub_zero]; exact hn)
    rw [sub_zero, hX0, sub_zero, hXd.fderiv] at key
    have e1 : (u, σ) = u • ((1 : ℝ), (0 : ℝ)) + σ • ((0 : ℝ), (1 : ℝ)) := by simp
    have e2 : (u, τ) = u • ((1 : ℝ), (0 : ℝ)) + τ • ((0 : ℝ), (1 : ℝ)) := by simp
    have hval : ((fderiv ℝ (fun p : ℝ × ℝ => c₁ p.1 p.2) (0, s₀)).comp L₁
        - (fderiv ℝ (fun p : ℝ × ℝ => c₂ p.1 p.2) (0, t₀)).comp L₂) (u, σ, τ)
        = u • (deriv (fun v => c₁ v s₀) 0 - deriv (fun v => c₂ v t₀) 0)
          + σ • deriv (c₁ 0) s₀ - τ • deriv (c₂ 0) t₀ := by
      rw [deriv_family_param_eq_fderiv hd₁, deriv_family_param_eq_fderiv hd₂,
        deriv_family_eq_fderiv hd₁, deriv_family_eq_fderiv hd₂]
      simp only [sub_apply, ContinuousLinearMap.comp_apply, hL₁, hL₂,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
      rw [e1, e2, map_add, map_add, map_smul, map_smul, map_smul, map_smul, smul_sub]
      abel
    rw [hval] at key
    calc ‖c₁ u (s₀ + σ) - c₂ u (t₀ + τ)
            - (u • (deriv (fun v => c₁ v s₀) 0 - deriv (fun v => c₂ v t₀) 0)
              + σ • deriv (c₁ 0) s₀ - τ • deriv (c₂ 0) t₀)‖
        ≤ K₃ * ‖((u, σ, τ) : ℝ × ℝ × ℝ)‖ ^ 2 := key
      _ ≤ K₃ * (|u| + |σ| + |τ|) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn' 2) hK₃
      _ ≤ max K₁ (max K₂ K₃) * (|u| + |σ| + |τ|) ^ 2 :=
          mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

/-! ### The jump over a small square of parameters -/

/-- **The jump of the Gauss integral of two families of curves across a transversal double point,
on a small square of parameters.**  Let `c₁ u`, `c₂ u` be twice continuously differentiable
families of curves with `c₁ 0 s₀ = c₂ 0 t₀`, such that the velocities `A`, `B` of the two curves at
the common point and the velocity of separation `w` are linearly independent.  Then over every
small enough square `|s - s₀|, |t - t₀| ≤ δ'` the integral of the Gauss integrand of `(c₁ u, c₂ u)`
tends, as `u → 0` from the right, to its value at `u = 0` plus `2 π sign (det (A, B, w))`, and from
the left to the same value minus `2 π sign (det (A, B, w))`. -/
theorem tendsto_integral_gaussIntegrand_family_box
    (h₁ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₁ p.1 p.2))
    (h₂ : ContDiff ℝ 2 (fun p : ℝ × ℝ => c₂ p.1 p.2)) (h0 : c₁ 0 s₀ = c₂ 0 t₀)
    (hD : det3 (deriv (c₁ 0) s₀) (deriv (c₂ 0) t₀)
      (deriv (fun v => c₁ v s₀) 0 - deriv (fun v => c₂ v t₀) 0) ≠ 0) :
    ∃ η > 0, ∀ δ', 0 < δ' → δ' ≤ η →
      Tendsto (fun u : ℝ => ∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
          gaussIntegrand (deriv (c₁ u) (s₀ + p.1)) (deriv (c₂ u) (t₀ + p.2))
            (c₁ u (s₀ + p.1) - c₂ u (t₀ + p.2)))
        (𝓝[>] 0)
        (𝓝 ((∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
            gaussIntegrand (deriv (c₁ 0) (s₀ + p.1)) (deriv (c₂ 0) (t₀ + p.2))
              (c₁ 0 (s₀ + p.1) - c₂ 0 (t₀ + p.2)))
          + 2 * Real.pi * Real.sign (det3 (deriv (c₁ 0) s₀) (deriv (c₂ 0) t₀)
              (deriv (fun v => c₁ v s₀) 0 - deriv (fun v => c₂ v t₀) 0)))) ∧
      Tendsto (fun u : ℝ => ∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
          gaussIntegrand (deriv (c₁ u) (s₀ + p.1)) (deriv (c₂ u) (t₀ + p.2))
            (c₁ u (s₀ + p.1) - c₂ u (t₀ + p.2)))
        (𝓝[<] 0)
        (𝓝 ((∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
            gaussIntegrand (deriv (c₁ 0) (s₀ + p.1)) (deriv (c₂ 0) (t₀ + p.2))
              (c₁ 0 (s₀ + p.1) - c₂ 0 (t₀ + p.2)))
          - 2 * Real.pi * Real.sign (det3 (deriv (c₁ 0) s₀) (deriv (c₂ 0) t₀)
              (deriv (fun v => c₁ v s₀) 0 - deriv (fun v => c₂ v t₀) 0)))) := by
  obtain ⟨K, δ, hδ, hα, hβ, hr⟩ := exists_family_bounds h₁ h₂ h0
  have hαc : Continuous fun q : ℝ × ℝ => deriv (c₁ q.1) (s₀ + q.2) :=
    (continuous_deriv_family h₁).comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have hβc : Continuous fun q : ℝ × ℝ => deriv (c₂ q.1) (t₀ + q.2) :=
    (continuous_deriv_family h₂).comp (continuous_fst.prodMk (continuous_const.add continuous_snd))
  have hrc : Continuous fun q : ℝ × ℝ × ℝ => c₁ q.1 (s₀ + q.2.1) - c₂ q.1 (t₀ + q.2.2) := by
    refine Continuous.sub ?_ ?_
    · exact h₁.continuous.comp
        (continuous_fst.prodMk (continuous_const.add (continuous_fst.comp continuous_snd)))
    · exact h₂.continuous.comp
        (continuous_fst.prodMk (continuous_const.add (continuous_snd.comp continuous_snd)))
  obtain ⟨η, hη, -, hlim⟩ := tendsto_integral_gaussIntegrand_box
    (α := fun u σ => deriv (c₁ u) (s₀ + σ)) (β := fun u τ => deriv (c₂ u) (t₀ + τ))
    (r := fun u σ τ => c₁ u (s₀ + σ) - c₂ u (t₀ + τ)) hD hδ hαc hβc hrc hα hβ hr
  refine ⟨η, hη, fun δ' hδ' hδ'η => ?_⟩
  have := hlim δ' hδ' hδ'η
  simpa only [add_zero] using this

end GaussLinking
