/-
Primitives of nilpotent connections on half boxes at a singular level, in the square root of the
distance to the level.
-/
import Canon.Lemmas.Analysis.NilpotentPullback
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Primitives of nilpotent connections at a singular level

Let `θ` be a connection form in word coefficients on `F × ℝ`
(see `Canon.Lemmas.Analysis.NilpotentPoincare`), flat off a level `t = c` near which it is
singular, in such a way that on each side of the level its pullback to the coordinates `(z, u)`
with `t = c ± u ^ 2` extends continuously to `u = 0`.  This is what happens to the connection of a
Morse string link at a critical level, where the slopes of the strings blow up like the inverse
square root of the distance to the level.

* `NilpotentConnection.halfChart`, `NilpotentConnection.halfChartInv`: the chart
  `(z, u) ↦ (z, c + σ u ^ 2)` and its inverse.
* `NilpotentConnection.exists_primitive_halfBox`: a primitive on a half box
  `B × {t | 0 ≤ σ (t - c) < u₀ ^ 2}`, continuous up to the level `c`, whose restriction to the
  level solves the equation of the restriction of the extended form.
* `NilpotentConnection.exists_primitive_box`: if the extended forms of the two sides have the
  same restriction to the level, a primitive on a full box across the level.
* `NilpotentConnection.eqOn_box`, `NilpotentConnection.eq_leftMul_box`: two such primitives on a
  box differ by a constant left factor.
-/

namespace NilpotentConnection

open Set

variable {𝕜 F X : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The chart `(z, u) ↦ (z, c + σ u ^ 2)` of the half space on the side `σ` of the level `c`. -/
def halfChart (σ c : ℝ) (x : F × ℝ) : F × ℝ := (x.1, c + σ * x.2 ^ 2)

/-- The derivative of `halfChart σ c`. -/
noncomputable def halfChartDeriv (σ : ℝ) (x : F × ℝ) : F × ℝ →L[ℝ] F × ℝ :=
  (ContinuousLinearMap.fst ℝ F ℝ).prod ((2 * σ * x.2) • ContinuousLinearMap.snd ℝ F ℝ)

/-- The value of the derivative of the chart. -/
@[simp]
theorem halfChartDeriv_apply (σ : ℝ) (x a : F × ℝ) :
    halfChartDeriv σ x a = (a.1, 2 * σ * x.2 * a.2) :=
  rfl

/-- The derivative of the chart. -/
theorem hasFDerivAt_halfChart (σ c : ℝ) (x : F × ℝ) :
    HasFDerivAt (halfChart (F := F) σ c) (halfChartDeriv σ x) x := by
  have h2 : HasFDerivAt (fun y : F × ℝ => c + σ * y.2 ^ 2)
      ((2 * σ * x.2) • ContinuousLinearMap.snd ℝ F ℝ) x := by
    have h := (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).pow 2).const_mul σ).const_add c
    refine h.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp
    ring
  exact hasFDerivAt_fst.prodMk h2

/-- The second derivative of `halfChart σ c`. -/
noncomputable def halfChartDeriv₂ (σ : ℝ) : F × ℝ →L[ℝ] F × ℝ →L[ℝ] F × ℝ :=
  (ContinuousLinearMap.snd ℝ F ℝ).smulRight
    ((0 : F × ℝ →L[ℝ] F).prod ((2 * σ) • ContinuousLinearMap.snd ℝ F ℝ))

/-- The value of the second derivative of the chart. -/
theorem halfChartDeriv₂_apply (σ : ℝ) (a b : F × ℝ) :
    halfChartDeriv₂ σ a b = ((0 : F), a.2 * (2 * σ * b.2)) := by
  simp [halfChartDeriv₂]

/-- The second derivative of the chart is symmetric. -/
theorem halfChartDeriv₂_symm (σ : ℝ) (a b : F × ℝ) :
    halfChartDeriv₂ σ a b = halfChartDeriv₂ σ b a := by
  rw [halfChartDeriv₂_apply, halfChartDeriv₂_apply]
  congr 1
  ring

/-- The derivative of the derivative of the chart. -/
theorem hasFDerivAt_halfChartDeriv (σ : ℝ) (x : F × ℝ) :
    HasFDerivAt (halfChartDeriv (F := F) σ) (halfChartDeriv₂ σ) x := by
  have e : halfChartDeriv (F := F) σ = fun y : F × ℝ =>
      (ContinuousLinearMap.fst ℝ F ℝ).prod (0 : F × ℝ →L[ℝ] ℝ) +
        y.2 • (0 : F × ℝ →L[ℝ] F).prod ((2 * σ) • ContinuousLinearMap.snd ℝ F ℝ) := by
    funext y
    refine ContinuousLinearMap.ext fun a => ?_
    simp
    ring
  rw [e]
  exact (hasFDerivAt_snd.smul_const _).const_add _

/-- The inverse `(z, t) ↦ (z, √(σ (t - c)))` of the chart `halfChart σ c`, for `σ = ± 1`. -/
noncomputable def halfChartInv (σ c : ℝ) (x : F × ℝ) : F × ℝ := (x.1, Real.sqrt (σ * (x.2 - c)))

/-- The derivative of `halfChartInv σ c` off the level `c`. -/
noncomputable def halfChartInvDeriv (σ c : ℝ) (x : F × ℝ) : F × ℝ →L[ℝ] F × ℝ :=
  (ContinuousLinearMap.fst ℝ F ℝ).prod
    ((σ / (2 * Real.sqrt (σ * (x.2 - c)))) • ContinuousLinearMap.snd ℝ F ℝ)

omit [NormedSpace ℝ F] in
/-- The inverse chart is continuous, also at the level `c`. -/
theorem continuous_halfChartInv (σ c : ℝ) : Continuous (halfChartInv (F := F) σ c) := by
  unfold halfChartInv
  fun_prop

/-- The derivative of the inverse chart off the level `c`. -/
theorem hasFDerivAt_halfChartInv {σ c : ℝ} {x : F × ℝ} (hx : 0 < σ * (x.2 - c)) :
    HasFDerivAt (halfChartInv (F := F) σ c) (halfChartInvDeriv σ c x) x := by
  have h2 : HasFDerivAt (fun y : F × ℝ => Real.sqrt (σ * (y.2 - c)))
      ((σ / (2 * Real.sqrt (σ * (x.2 - c)))) • ContinuousLinearMap.snd ℝ F ℝ) x := by
    have h := (((hasFDerivAt_snd (𝕜 := ℝ) (p := x)).sub_const c).const_mul σ).sqrt hx.ne'
    refine h.congr_fderiv (ContinuousLinearMap.ext fun a => ?_)
    simp
    ring
  exact hasFDerivAt_fst.prodMk h2

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The chart undoes the inverse chart on the side `σ` of the level. -/
theorem halfChart_halfChartInv {σ c : ℝ} (hσ : σ * σ = 1) {x : F × ℝ}
    (hx : 0 ≤ σ * (x.2 - c)) : halfChart σ c (halfChartInv σ c x) = x := by
  refine Prod.ext rfl ?_
  simp only [halfChart, halfChartInv]
  rw [Real.sq_sqrt hx]
  linear_combination (x.2 - c) * hσ

/-- The derivatives of the chart and of the inverse chart are inverse to each other. -/
theorem halfChartDeriv_halfChartInvDeriv {σ c : ℝ} (hσ : σ * σ = 1) {x : F × ℝ}
    (hx : 0 < σ * (x.2 - c)) (a : F × ℝ) :
    halfChartDeriv σ (halfChartInv σ c x) (halfChartInvDeriv σ c x a) = a := by
  refine Prod.ext rfl ?_
  have h0 : Real.sqrt (σ * (x.2 - c)) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  simp only [halfChartDeriv_apply, halfChartInv, halfChartInvDeriv, ContinuousLinearMap.prod_apply,
    smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul]
  field_simp
  linear_combination a.2 * hσ

open Finset (range) in
/-- **Primitives on a half box at a singular level.**  Let `σ = ± 1`, and let the connection form
`θ` be differentiable and flat at the points `(z, c + σ u ^ 2)` with `z` in the convex open set
`B` and `0 < u < u₀`.  Assume that its pullback to the coordinates `(z, u)` extends to a form
`θ'` that is continuous on `B × [0, u₀)`, the level `u = 0` included.  Then there is a function
`G` on the half box `B × {t | 0 ≤ σ (t - c) < u₀ ^ 2}`, with continuous coefficients, equal to
`1` at `(z₀, c)`, that solves `dG = G θ` off the level `c`, and whose restriction to the level
`c` solves the equation of the restriction of `θ'` to the level `u = 0`. -/
theorem exists_primitive_halfBox {B : Set F} (hB : Convex ℝ B) (hBo : IsOpen B) {z₀ : F}
    (hz₀ : z₀ ∈ B) {u₀ σ c : ℝ} (hu₀ : 0 < u₀) (hσ : σ * σ = 1)
    {θ θ' : List X → F × ℝ → F × ℝ →L[ℝ] 𝕜}
    {dθ : List X → F × ℝ → F × ℝ →L[ℝ] F × ℝ →L[ℝ] 𝕜}
    (hθ : ∀ w, ∀ x ∈ B ×ˢ Ioo 0 u₀,
      HasFDerivAt (θ w) (dθ w (halfChart σ c x)) (halfChart σ c x))
    (hflat : ∀ w, ∀ x ∈ B ×ˢ Ioo 0 u₀, ∀ a b,
      dθ w (halfChart σ c x) a b - dθ w (halfChart σ c x) b a +
        ∑ i ∈ range (w.length + 1),
          (θ (w.take i) (halfChart σ c x) a * θ (w.drop i) (halfChart σ c x) b -
            θ (w.take i) (halfChart σ c x) b * θ (w.drop i) (halfChart σ c x) a) = 0)
    (hθ'0 : ∀ x ∈ B ×ˢ Ico 0 u₀, θ' [] x = 0)
    (hθ'c : ∀ w, ContinuousOn (θ' w) (B ×ˢ Ico 0 u₀))
    (hθ' : ∀ w, ∀ x ∈ B ×ˢ Ioo 0 u₀,
      θ' w x = pullback θ (halfChart σ c) (halfChartDeriv σ) w x) :
    ∃ G : List X → F × ℝ → 𝕜, (∀ x, G [] x = 1) ∧ (∀ w, w ≠ [] → G w (z₀, c) = 0) ∧
      (∀ w, ContinuousOn (G w) (B ×ˢ {t | 0 ≤ σ * (t - c) ∧ σ * (t - c) < u₀ ^ 2})) ∧
      IsPrimitiveOn θ G (B ×ˢ {t | 0 < σ * (t - c) ∧ σ * (t - c) < u₀ ^ 2}) ∧
      IsPrimitiveOn (fun w z => (θ' w (z, 0)).comp (ContinuousLinearMap.inl ℝ F ℝ))
        (fun w z => G w (z, c)) B := by
  have hs : Convex ℝ (B ×ˢ Ico (0 : ℝ) u₀) := hB.prod (convex_Ico 0 u₀)
  have hint : interior (B ×ˢ Ico (0 : ℝ) u₀) = B ×ˢ Ioo 0 u₀ := by
    rw [interior_prod_eq, hBo.interior_eq, interior_Ico]
  have hopen : IsOpen (B ×ˢ Ioo (0 : ℝ) u₀) := hBo.prod isOpen_Ioo
  have hne : (interior (B ×ˢ Ico (0 : ℝ) u₀)).Nonempty := by
    rw [hint]
    exact ⟨(z₀, u₀ / 2), hz₀, by constructor <;> linarith⟩
  have hx₀ : (z₀, (0 : ℝ)) ∈ B ×ˢ Ico (0 : ℝ) u₀ := ⟨hz₀, le_refl _, hu₀⟩
  have hD : ∀ w, ∀ x ∈ interior (B ×ˢ Ico (0 : ℝ) u₀), HasFDerivAt (θ' w)
      (pullbackDeriv (θ w (halfChart σ c x)) (dθ w (halfChart σ c x)) (halfChartDeriv σ x)
        (halfChartDeriv₂ σ)) x := by
    intro w x hx
    rw [hint] at hx
    refine (hasFDerivAt_pullback (hθ w x hx) (hasFDerivAt_halfChart σ c x)
      (hasFDerivAt_halfChartDeriv σ x)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy using hθ' w y hy
  have hF : ∀ w, ∀ x ∈ interior (B ×ˢ Ico (0 : ℝ) u₀), ∀ u v,
      pullbackDeriv (θ w (halfChart σ c x)) (dθ w (halfChart σ c x)) (halfChartDeriv σ x)
        (halfChartDeriv₂ σ) u v -
      pullbackDeriv (θ w (halfChart σ c x)) (dθ w (halfChart σ c x)) (halfChartDeriv σ x)
        (halfChartDeriv₂ σ) v u +
      ∑ i ∈ range (w.length + 1),
        (θ' (w.take i) x u * θ' (w.drop i) x v - θ' (w.take i) x v * θ' (w.drop i) x u) = 0 := by
    intro w x hx u v
    rw [hint] at hx
    have h := pullbackDeriv_flat (φ := halfChart σ c) (φ' := halfChartDeriv σ) (x := x)
      (dθ := fun w => dθ w (halfChart σ c x)) (halfChartDeriv₂_symm σ u v)
      (fun w => hflat w x hx _ _) w
    simpa only [← hθ' _ x hx] using h
  have hP := isPrimitiveOn_primitive hs hne hx₀ hθ'0 hθ'c hD hF
  refine ⟨fun w x => primitive θ' (z₀, 0) w (halfChartInv σ c x), fun x => primitive_nil _,
    fun w hw => ?_, fun w => ?_, ?_, ?_⟩
  · have : halfChartInv σ c (z₀, c) = (z₀, 0) := by simp [halfChartInv]
    change primitive θ' (z₀, 0) w (halfChartInv σ c (z₀, c)) = 0
    rw [this]
    exact primitive_self hw
  · refine (hP.continuousOn w).comp (continuous_halfChartInv σ c).continuousOn ?_
    rintro ⟨z, t⟩ ⟨hz, ht0, ht1⟩
    exact ⟨hz, Real.sqrt_nonneg _, (Real.sqrt_lt' hu₀).2 ht1⟩
  · have hmaps : MapsTo (halfChartInv σ c) (B ×ˢ {t | 0 < σ * (t - c) ∧ σ * (t - c) < u₀ ^ 2})
        (B ×ˢ Ioo (0 : ℝ) u₀) := by
      rintro ⟨z, t⟩ ⟨hz, ht0, ht1⟩
      exact ⟨hz, Real.sqrt_pos.2 ht0, (Real.sqrt_lt' hu₀).2 ht1⟩
    have h1 := hP.comp (φ := halfChartInv σ c) (φ' := halfChartInvDeriv σ c)
      (t := B ×ˢ {t | 0 < σ * (t - c) ∧ σ * (t - c) < u₀ ^ 2})
      (fun x hx => (hasFDerivAt_halfChartInv hx.2.1).hasFDerivWithinAt)
      (hmaps.mono_right (prod_mono_right Ioo_subset_Ico_self))
    refine IsPrimitiveOn.congr h1 (fun w x hx => ?_) fun w x hx => rfl
    refine ContinuousLinearMap.ext fun a => ?_
    rw [pullback_apply, hθ' w _ (hmaps hx), pullback_apply,
      halfChart_halfChartInv hσ hx.2.1.le, halfChartDeriv_halfChartInvDeriv hσ hx.2.1]
  · have h1 := hP.comp (φ := fun z : F => (z, (0 : ℝ)))
      (φ' := fun _ => ContinuousLinearMap.inl ℝ F ℝ) (t := B)
      (fun z _ => ((hasFDerivAt_id z).prodMk (hasFDerivAt_const (0 : ℝ) z)).hasFDerivWithinAt)
      (fun z hz => ⟨hz, le_refl _, hu₀⟩)
    refine IsPrimitiveOn.congr h1 (fun w z hz => rfl) fun w z hz => ?_
    simp [halfChartInv]

open Finset (range) in
/-- **Primitives on a box across a singular level.**  Let the connection form `θ` be
differentiable and flat at the points `(z, t)` of the box `B × (c - u₀ ^ 2, c + u₀ ^ 2)` off the
level `c`, and assume that on each side of the level its pullback to the coordinates `(z, u)`,
`t = c ∓ u ^ 2`, extends to a form that is continuous up to `u = 0`, the two extensions having
the same restriction to the level.  Then there is a function `G` on the box, with continuous
coefficients, equal to `1` at `(z₀, c)`, that solves `dG = G θ` off the level `c`, and whose
restriction to the level solves the equation of the common restriction of the extensions. -/
theorem exists_primitive_box {B : Set F} (hB : Convex ℝ B) (hBo : IsOpen B) {z₀ : F}
    (hz₀ : z₀ ∈ B) {u₀ c : ℝ} (hu₀ : 0 < u₀)
    {θ θm θp : List X → F × ℝ → F × ℝ →L[ℝ] 𝕜}
    {dθ : List X → F × ℝ → F × ℝ →L[ℝ] F × ℝ →L[ℝ] 𝕜}
    (hθ : ∀ w, ∀ x ∈ B ×ˢ (Ioo (c - u₀ ^ 2) (c + u₀ ^ 2) \ {c}), HasFDerivAt (θ w) (dθ w x) x)
    (hflat : ∀ w, ∀ x ∈ B ×ˢ (Ioo (c - u₀ ^ 2) (c + u₀ ^ 2) \ {c}), ∀ a b,
      dθ w x a b - dθ w x b a + ∑ i ∈ range (w.length + 1),
        (θ (w.take i) x a * θ (w.drop i) x b - θ (w.take i) x b * θ (w.drop i) x a) = 0)
    (hm0 : ∀ x ∈ B ×ˢ Ico 0 u₀, θm [] x = 0)
    (hmc : ∀ w, ContinuousOn (θm w) (B ×ˢ Ico 0 u₀))
    (hm : ∀ w, ∀ x ∈ B ×ˢ Ioo 0 u₀,
      θm w x = pullback θ (halfChart (-1) c) (halfChartDeriv (-1)) w x)
    (hp0 : ∀ x ∈ B ×ˢ Ico 0 u₀, θp [] x = 0)
    (hpc : ∀ w, ContinuousOn (θp w) (B ×ˢ Ico 0 u₀))
    (hp : ∀ w, ∀ x ∈ B ×ˢ Ioo 0 u₀, θp w x = pullback θ (halfChart 1 c) (halfChartDeriv 1) w x)
    (hslice : ∀ w, ∀ z ∈ B, (θm w (z, 0)).comp (ContinuousLinearMap.inl ℝ F ℝ) =
      (θp w (z, 0)).comp (ContinuousLinearMap.inl ℝ F ℝ)) :
    ∃ G : List X → F × ℝ → 𝕜, (∀ x, G [] x = 1) ∧ (∀ w, w ≠ [] → G w (z₀, c) = 0) ∧
      (∀ w, ContinuousOn (G w) (B ×ˢ Ioo (c - u₀ ^ 2) (c + u₀ ^ 2))) ∧
      IsPrimitiveOn θ G (B ×ˢ (Ioo (c - u₀ ^ 2) (c + u₀ ^ 2) \ {c})) ∧
      IsPrimitiveOn (fun w z => (θm w (z, 0)).comp (ContinuousLinearMap.inl ℝ F ℝ))
        (fun w z => G w (z, c)) B := by
  have hmemm : ∀ x ∈ B ×ˢ Ioo (0 : ℝ) u₀,
      halfChart (-1) c x ∈ B ×ˢ (Ioo (c - u₀ ^ 2) (c + u₀ ^ 2) \ {c}) := by
    rintro ⟨z, u⟩ ⟨hz, h0, h1⟩
    have h2 : u ^ 2 < u₀ ^ 2 := by nlinarith
    have h3 : 0 < u ^ 2 := by positivity
    refine ⟨hz, ⟨?_, ?_⟩, ?_⟩
    · change c - u₀ ^ 2 < c + -1 * u ^ 2
      linarith
    · change c + -1 * u ^ 2 < c + u₀ ^ 2
      nlinarith
    · change c + -1 * u ^ 2 ≠ c
      intro h
      linarith
  have hmemp : ∀ x ∈ B ×ˢ Ioo (0 : ℝ) u₀,
      halfChart 1 c x ∈ B ×ˢ (Ioo (c - u₀ ^ 2) (c + u₀ ^ 2) \ {c}) := by
    rintro ⟨z, u⟩ ⟨hz, h0, h1⟩
    have h2 : u ^ 2 < u₀ ^ 2 := by nlinarith
    have h3 : 0 < u ^ 2 := by positivity
    refine ⟨hz, ⟨?_, ?_⟩, ?_⟩
    · change c - u₀ ^ 2 < c + 1 * u ^ 2
      nlinarith
    · change c + 1 * u ^ 2 < c + u₀ ^ 2
      linarith
    · change c + 1 * u ^ 2 ≠ c
      intro h
      linarith
  obtain ⟨Gm, hGm0, hGmz, hGmc, hGmP, hGmS⟩ := exists_primitive_halfBox hB hBo hz₀ hu₀
    (σ := -1) (c := c) (by norm_num) (fun w x hx => hθ w _ (hmemm x hx))
    (fun w x hx a b => hflat w _ (hmemm x hx) a b) hm0 hmc hm
  obtain ⟨Gp, hGp0, hGpz, hGpc, hGpP, hGpS⟩ := exists_primitive_halfBox hB hBo hz₀ hu₀
    (σ := 1) (c := c) (by norm_num) (fun w x hx => hθ w _ (hmemp x hx))
    (fun w x hx a b => hflat w _ (hmemp x hx) a b) hp0 hpc hp
  -- the two primitives agree on the level `c`
  have hsl : ∀ w, ∀ z ∈ B, Gm w (z, c) = Gp w (z, c) := by
    intro w
    refine IsPrimitiveOn.eqOn hGmS (hGpS.congr (fun w z hz => hslice w z hz) fun _ _ _ => rfl)
      hB (fun z hz => ?_) hz₀ (fun v => ?_) w
    · rw [hm0 (z, 0) ⟨hz, le_refl _, hu₀⟩, ContinuousLinearMap.zero_comp]
    · rcases eq_or_ne v [] with rfl | hv
      · rw [hGm0, hGp0]
      · rw [hGmz v hv, hGpz v hv]
  have hlow : ∀ t : ℝ, (0 ≤ -1 * (t - c) ∧ -1 * (t - c) < u₀ ^ 2) ↔ t ∈ Ioc (c - u₀ ^ 2) c := by
    intro t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hupp : ∀ t : ℝ, (0 ≤ 1 * (t - c) ∧ 1 * (t - c) < u₀ ^ 2) ↔ t ∈ Ico c (c + u₀ ^ 2) := by
    intro t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hlow' : ∀ t : ℝ, (0 < -1 * (t - c) ∧ -1 * (t - c) < u₀ ^ 2) ↔ t ∈ Ioo (c - u₀ ^ 2) c := by
    intro t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hupp' : ∀ t : ℝ, (0 < 1 * (t - c) ∧ 1 * (t - c) < u₀ ^ 2) ↔ t ∈ Ioo c (c + u₀ ^ 2) := by
    intro t
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
  have hu2 : 0 < u₀ ^ 2 := by positivity
  refine ⟨fun w x => if x.2 ≤ c then Gm w x else Gp w x, fun x => ?_, fun w hw => ?_,
    fun w => ?_, ?_, ?_⟩
  · change (if x.2 ≤ c then Gm [] x else Gp [] x) = 1
    split_ifs
    · exact hGm0 x
    · exact hGp0 x
  · change (if c ≤ c then Gm w (z₀, c) else Gp w (z₀, c)) = 0
    rw [if_pos le_rfl]
    exact hGmz w hw
  · refine ContinuousOn.if (p := fun x : F × ℝ => x.2 ≤ c) ?_ ?_ ?_
    · rintro ⟨z, t⟩ ⟨⟨hz, -⟩, hfr⟩
      have ht : t = c := frontier_le_subset_eq continuous_snd continuous_const hfr
      subst ht
      exact hsl w z hz
    · refine (hGmc w).mono ?_
      rintro ⟨z, t⟩ ⟨⟨hz, ht⟩, hcl⟩
      rw [(isClosed_le continuous_snd continuous_const).closure_eq] at hcl
      exact ⟨hz, (hlow t).2 ⟨ht.1, hcl⟩⟩
    · refine (hGpc w).mono ?_
      rintro ⟨z, t⟩ ⟨⟨hz, ht⟩, hcl⟩
      have hcl' : c ≤ t := by
        have h1 : {x : F × ℝ | ¬ x.2 ≤ c} = {x : F × ℝ | c < x.2} := by
          ext x
          simp
        rw [h1] at hcl
        exact closure_lt_subset_le continuous_const continuous_snd hcl
      exact ⟨hz, (hupp t).2 ⟨hcl', ht.2⟩⟩
  · rintro w ⟨z, t⟩ ⟨hz, ht, htc⟩
    rcases lt_or_gt_of_ne htc with hlt | hgt
    · have hopen : IsOpen (B ×ˢ Ioo (c - u₀ ^ 2) c) := hBo.prod isOpen_Ioo
      have hx : (z, t) ∈ B ×ˢ Ioo (c - u₀ ^ 2) c := ⟨hz, ht.1, hlt⟩
      have h1 := (hGmP w (z, t) ⟨hz, (hlow' t).2 ⟨ht.1, hlt⟩⟩).hasFDerivAt (by
        refine Filter.mem_of_superset (hopen.mem_nhds hx) ?_
        rintro ⟨z', t'⟩ ⟨hz', ht'⟩
        exact ⟨hz', (hlow' t').2 ht'⟩)
      have h2 : (fun x : F × ℝ => if x.2 ≤ c then Gm w x else Gp w x) =ᶠ[nhds (z, t)] Gm w := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        rw [if_pos hy.2.2.le]
      refine (h1.congr_of_eventuallyEq h2).hasFDerivWithinAt.congr_fderiv ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (if t ≤ c then Gm (w.take i) (z, t) else Gp (w.take i) (z, t)) • _
      rw [if_pos hlt.le]
    · have hopen : IsOpen (B ×ˢ Ioo c (c + u₀ ^ 2)) := hBo.prod isOpen_Ioo
      have hx : (z, t) ∈ B ×ˢ Ioo c (c + u₀ ^ 2) := ⟨hz, hgt, ht.2⟩
      have h1 := (hGpP w (z, t) ⟨hz, (hupp' t).2 ⟨hgt, ht.2⟩⟩).hasFDerivAt (by
        refine Filter.mem_of_superset (hopen.mem_nhds hx) ?_
        rintro ⟨z', t'⟩ ⟨hz', ht'⟩
        exact ⟨hz', (hupp' t').2 ht'⟩)
      have h2 : (fun x : F × ℝ => if x.2 ≤ c then Gm w x else Gp w x) =ᶠ[nhds (z, t)] Gp w := by
        filter_upwards [hopen.mem_nhds hx] with y hy
        rw [if_neg (not_le.2 hy.2.1)]
      refine (h1.congr_of_eventuallyEq h2).hasFDerivWithinAt.congr_fderiv ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = (if t ≤ c then Gm (w.take i) (z, t) else Gp (w.take i) (z, t)) • _
      rw [if_neg (not_le.2 hgt)]
  · refine hGmS.congr (fun _ _ _ => rfl) fun w z hz => ?_
    change (if c ≤ c then Gm w (z, c) else Gp w (z, c)) = Gm w (z, c)
    rw [if_pos le_rfl]

section Uniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {θ : List X → E → E →L[ℝ] 𝕜}
  {G G' : List X → E → 𝕜}

/-- Two primitives on a convex set `S`, with coefficients continuous on a larger set `U`, that
agree at one point of `U` in the closure of `S`, agree at all these points. -/
theorem IsPrimitiveOn.eqOn_inter_closure {S U : Set E} (hG : IsPrimitiveOn θ G S)
    (hG' : IsPrimitiveOn θ G' S) (hSU : S ⊆ U) (hS : Convex ℝ S) (hθ0 : ∀ x ∈ S, θ [] x = 0)
    (hGc : ∀ w, ContinuousOn (G w) U) (hG'c : ∀ w, ContinuousOn (G' w) U) {x₁ : E}
    (hx₁ : x₁ ∈ U ∩ closure S) (h : ∀ w, G w x₁ = G' w x₁) (w : List X) :
    EqOn (G w) (G' w) (U ∩ closure S) := by
  have hS' : EqOn (G w) (G' w) S := hG.eqOn_of_mem_closure hG' hS hθ0 hx₁.2
    (fun v => (hGc v x₁ hx₁.1).mono hSU) (fun v => (hG'c v x₁ hx₁.1).mono hSU) h w
  intro y hy
  have hne : (nhdsWithin y S).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hy.2
  have h1 : Filter.Tendsto (G w) (nhdsWithin y S) (nhds (G w y)) := (hGc w y hy.1).mono hSU
  have h2 : Filter.Tendsto (G w) (nhdsWithin y S) (nhds (G' w y)) :=
    ((hG'c w y hy.1).mono hSU).congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
      (hS' hx).symm)
  exact tendsto_nhds_unique h1 h2

end Uniqueness

/-- **Uniqueness across a singular level.**  Two functions on a box `B × J` with continuous
coefficients that solve `dG = G θ` off the level `c`, and agree at one point of the box, agree
on the box. -/
theorem eqOn_box {B : Set F} (hB : Convex ℝ B) {J : Set ℝ} (hJ : J.OrdConnected) {c : ℝ}
    (hc : c ∈ J) (hJ' : ∃ t ∈ J, t ≠ c) {θ : List X → F × ℝ → F × ℝ →L[ℝ] 𝕜}
    {G G' : List X → F × ℝ → 𝕜} (hθ0 : ∀ x ∈ B ×ˢ (J \ {c}), θ [] x = 0)
    (hG : IsPrimitiveOn θ G (B ×ˢ (J \ {c}))) (hG' : IsPrimitiveOn θ G' (B ×ˢ (J \ {c})))
    (hGc : ∀ w, ContinuousOn (G w) (B ×ˢ J)) (hG'c : ∀ w, ContinuousOn (G' w) (B ×ˢ J))
    {x₁ : F × ℝ} (hx₁ : x₁ ∈ B ×ˢ J) (h : ∀ w, G w x₁ = G' w x₁) (w : List X) :
    EqOn (G w) (G' w) (B ×ˢ J) := by
  have hsubm : B ×ˢ (J ∩ Iio c) ⊆ B ×ˢ (J \ {c}) :=
    prod_mono_right fun t ht => ⟨ht.1, ne_of_lt ht.2⟩
  have hsubp : B ×ˢ (J ∩ Ioi c) ⊆ B ×ˢ (J \ {c}) :=
    prod_mono_right fun t ht => ⟨ht.1, ne_of_gt ht.2⟩
  have hcm : Convex ℝ (B ×ˢ (J ∩ Iio c)) := hB.prod (hJ.convex.inter (convex_Iio c))
  have hcp : Convex ℝ (B ×ˢ (J ∩ Ioi c)) := hB.prod (hJ.convex.inter (convex_Ioi c))
  have hUm : B ×ˢ (J ∩ Iio c) ⊆ B ×ˢ J := prod_mono_right inter_subset_left
  have hUp : B ×ˢ (J ∩ Ioi c) ⊆ B ×ˢ J := prod_mono_right inter_subset_left
  -- the points of the level are limits of points of a nonempty side
  have hclm : ∀ t ∈ J, t < c → ∀ y ∈ B, (y, c) ∈ closure (B ×ˢ (J ∩ Iio c)) := by
    intro t ht htc y hy
    rw [closure_prod_eq]
    refine ⟨subset_closure hy, closure_mono (?_ : Ico t c ⊆ J ∩ Iio c) ?_⟩
    · exact fun s hs => ⟨hJ.out ht hc ⟨hs.1, hs.2.le⟩, hs.2⟩
    · rw [closure_Ico htc.ne]
      exact ⟨htc.le, le_rfl⟩
  have hclp : ∀ t ∈ J, c < t → ∀ y ∈ B, (y, c) ∈ closure (B ×ˢ (J ∩ Ioi c)) := by
    intro t ht htc y hy
    rw [closure_prod_eq]
    refine ⟨subset_closure hy, closure_mono (?_ : Ioc c t ⊆ J ∩ Ioi c) ?_⟩
    · exact fun s hs => ⟨hJ.out hc ht ⟨hs.1.le, hs.2⟩, hs.1⟩
    · rw [closure_Ioc htc.ne]
      exact ⟨le_rfl, htc.le⟩
  have Lm := fun {x₂ : F × ℝ} (hx₂ : x₂ ∈ (B ×ˢ J) ∩ closure (B ×ˢ (J ∩ Iio c)))
      (h2 : ∀ w, G w x₂ = G' w x₂) (w : List X) =>
    (hG.mono hsubm).eqOn_inter_closure (hG'.mono hsubm) hUm hcm
      (fun x hx => hθ0 x (hsubm hx)) hGc hG'c hx₂ h2 w
  have Lp := fun {x₂ : F × ℝ} (hx₂ : x₂ ∈ (B ×ˢ J) ∩ closure (B ×ˢ (J ∩ Ioi c)))
      (h2 : ∀ w, G w x₂ = G' w x₂) (w : List X) =>
    (hG.mono hsubp).eqOn_inter_closure (hG'.mono hsubp) hUp hcp
      (fun x hx => hθ0 x (hsubp hx)) hGc hG'c hx₂ h2 w
  -- agreement at the point of the level below or above `x₁`
  have hy₁ : (x₁.1, c) ∈ B ×ˢ J := ⟨hx₁.1, hc⟩
  have h1 : ∀ w, G w (x₁.1, c) = G' w (x₁.1, c) := by
    intro v
    rcases lt_trichotomy x₁.2 c with hlt | heq | hgt
    · exact Lm ⟨hx₁, subset_closure ⟨hx₁.1, hx₁.2, hlt⟩⟩ h v
        ⟨hy₁, hclm x₁.2 hx₁.2 hlt x₁.1 hx₁.1⟩
    · have : (x₁.1, c) = x₁ := Prod.ext rfl heq.symm
      rw [this]
      exact h v
    · exact Lp ⟨hx₁, subset_closure ⟨hx₁.1, hx₁.2, hgt⟩⟩ h v
        ⟨hy₁, hclp x₁.2 hx₁.2 hgt x₁.1 hx₁.1⟩
  rintro ⟨y, t⟩ ⟨hy, ht⟩
  rcases lt_trichotomy t c with hlt | heq | hgt
  · exact Lm ⟨hy₁, hclm t ht hlt x₁.1 hx₁.1⟩ h1 w
      ⟨⟨hy, ht⟩, subset_closure ⟨hy, ht, hlt⟩⟩
  · subst heq
    obtain ⟨t', ht', hne⟩ := hJ'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Lm ⟨hy₁, hclm t' ht' hlt x₁.1 hx₁.1⟩ h1 w ⟨⟨hy, ht⟩, hclm t' ht' hlt y hy⟩
    · exact Lp ⟨hy₁, hclp t' ht' hgt x₁.1 hx₁.1⟩ h1 w ⟨⟨hy, ht⟩, hclp t' ht' hgt y hy⟩
  · exact Lp ⟨hy₁, hclp t ht hgt x₁.1 hx₁.1⟩ h1 w
      ⟨⟨hy, ht⟩, subset_closure ⟨hy, ht, hgt⟩⟩

open Finset (range) in
/-- Two functions on a box with continuous coefficients that solve `dG = G θ` off the level `c`
differ by a constant left factor: if `G' = c * G` at one point of the box, in word coefficients,
then `G' = c * G` on the box. -/
theorem eq_leftMul_box {B : Set F} (hB : Convex ℝ B) {J : Set ℝ} (hJ : J.OrdConnected) {c : ℝ}
    (hc : c ∈ J) (hJ' : ∃ t ∈ J, t ≠ c) {θ : List X → F × ℝ → F × ℝ →L[ℝ] 𝕜}
    {G G' : List X → F × ℝ → 𝕜} (hθ0 : ∀ x ∈ B ×ˢ (J \ {c}), θ [] x = 0)
    (hG : IsPrimitiveOn θ G (B ×ˢ (J \ {c}))) (hG' : IsPrimitiveOn θ G' (B ×ˢ (J \ {c})))
    (hGc : ∀ w, ContinuousOn (G w) (B ×ˢ J)) (hG'c : ∀ w, ContinuousOn (G' w) (B ×ˢ J))
    {x₁ : F × ℝ} (hx₁ : x₁ ∈ B ×ˢ J) (a : List X → 𝕜)
    (h : ∀ w, G' w x₁ = ∑ i ∈ range (w.length + 1), a (w.take i) * G (w.drop i) x₁)
    (w : List X) {x : F × ℝ} (hx : x ∈ B ×ˢ J) :
    G' w x = ∑ i ∈ range (w.length + 1), a (w.take i) * G (w.drop i) x :=
  eqOn_box hB hJ hc hJ' hθ0 hG' (hG.leftMul a) hG'c
    (fun _ => continuousOn_finsetSum _ fun _ _ => continuousOn_const.mul (hGc _)) hx₁ h w hx

end NilpotentConnection
