/-
Flow lines of a gradient-like field in a Morse chart of a two-dimensional bordism.
-/
import Canon.Lemmas.Bordism.GradientField

/-!
# Flow lines in a Morse chart

Let `χ` be a Morse chart of the function `f` and the gradient-like field `X` around the critical
point `p` of a two-dimensional bordism `W` (`BordismB.IsMorseChart W f X χ p r ε₁ ε₂`).  In the
chart the flow lines of `X` solve the differential equation of the field
`BordismB.stdField ε₁ ε₂`; the quadratic form `ε₁ x² + ε₂ y²` increases at unit speed along them,
and at a saddle the product `x y` of the coordinates is constant.  This controls the flow lines
in the slab `BordismB.chartSlab f χ p η ζ` of the chart.

## Main results

* `BordismB.IsMorseChart.mem_criticalSet_iff`: the centre is the only critical point in the
  domain of a Morse chart.
* `BordismB.IsMorseChart.hasDerivWithinAt_comp`: a curve whose velocity is `X`, read in the chart,
  has velocity `BordismB.stdField ε₁ ε₂`.
* `BordismB.IsGradientLike.apply_eq_add_of_isMIntegralCurveOn`: the function increases at unit
  speed along the integral curves of a gradient-like field.
* `BordismB.IsMorseChart.mem_chartSlab_of_flowsTo`, `BordismB.IsMorseChart.mem_chartSlab_of_flowsTo'`:
  a flow line that meets the slab stays in it while the function is between `f p - η` and
  `f p + η`, provided the closed cross `|ε₁ x² + ε₂ y²| ≤ η`, `|x y| ≤ ζ` lies in the disc of
  the chart.
* `BordismB.IsMorseChart.flowsTo_symm_comp`: two Morse charts with the same radius and signs carry
  the flow lines in the slab of the first to flow lines of the second.
* `BordismB.IsMorseChart.isLocalMin_iff`: the signs of a Morse chart at a local minimum and at a
  local maximum.
* `BordismB.IsMorseChart.exists_restrict`: a Morse chart can be shrunk to a smaller disc.
* `BordismB.IsMorseChart.flowsTo_axis`: when the first sign is `-1`, the two halves of the first
  axis of the chart are flow lines, run towards the critical point.
-/

open scoped Manifold Topology
open Set

namespace BordismB

variable {M N M' N' : ClosedOrientedManifold 1} {W : BordismB M N} {f : W.carrier → ℝ}
  {X : (x : W.carrier) → TangentSpace (𝓡∂ 2) x} {χ : OpenPartialHomeomorph W.carrier ℂ}
  {p : W.carrier} {r ε₁ ε₂ η ζ : ℝ}

/-- The real part of the standard field of a quadratic form. -/
theorem stdField_re (ε₁ ε₂ : ℝ) (z : ℂ) :
    (stdField ε₁ ε₂ z).re = ε₁ * z.re / (2 * ‖z‖ ^ 2) := by
  rw [stdField, Complex.smul_re]
  simp
  ring

/-- The imaginary part of the standard field of a quadratic form. -/
theorem stdField_im (ε₁ ε₂ : ℝ) (z : ℂ) :
    (stdField ε₁ ε₂ z).im = ε₂ * z.im / (2 * ‖z‖ ^ 2) := by
  rw [stdField, Complex.smul_im]
  simp
  ring

/-- The standard field of a quadratic form with first sign `-1` at a point of the real axis. -/
theorem stdField_neg_one_ofReal (ε₂ : ℝ) {x : ℝ} (hx : x ≠ 0) :
    stdField (-1) ε₂ (x : ℂ) = ((-1 / (2 * x) : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [stdField_re, Complex.ofReal_re, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
      sq_abs]
    field_simp
  · rw [stdField_im, Complex.ofReal_im, Complex.ofReal_im, mul_zero, zero_div]

/-- The derivative of a quadratic form `c + ε₁ x² + ε₂ y²` on the plane. -/
theorem hasFDerivAt_quadraticForm (c ε₁ ε₂ : ℝ) (z : ℂ) :
    HasFDerivAt (fun w : ℂ => c + ε₁ * w.re ^ 2 + ε₂ * w.im ^ 2)
      ((2 * ε₁ * z.re) • Complex.reCLM + (2 * ε₂ * z.im) • Complex.imCLM) z := by
  have hre : HasFDerivAt (fun w : ℂ => w.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have him : HasFDerivAt (fun w : ℂ => w.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have := (((hre.pow 2).const_mul ε₁).const_add c).add ((him.pow 2).const_mul ε₂)
  refine this.congr_fderiv ?_
  ext w
  simp
  ring

namespace IsMorseChart

/-- In a Morse chart the function is the quadratic form of the coordinates, up to its critical
value. -/
theorem apply_eq_add (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {x : W.carrier} (hx : x ∈ χ.source) :
    f x = f p + ε₁ * (χ x).re ^ 2 + ε₂ * (χ x).im ^ 2 := by
  have := hχ.apply_symm (χ x) (χ.map_source hx)
  rwa [χ.left_inv hx] at this

/-- A Morse chart and its inverse are differentiable. -/
theorem mdifferentiable (hχ : IsMorseChart W f X χ p r ε₁ ε₂) :
    χ.MDifferentiable (𝓡∂ 2) 𝓘(ℝ, ℂ) :=
  ⟨hχ.contMDiffOn.mdifferentiableOn (by simp), hχ.contMDiffOn_symm.mdifferentiableOn (by simp)⟩

/-- The derivative of the function read in a Morse chart. -/
theorem hasFDerivAt_comp_symm (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {w : ℂ}
    (hw : w ∈ χ.target) :
    HasFDerivAt (fun z => f (χ.symm z))
      ((2 * ε₁ * w.re) • Complex.reCLM + (2 * ε₂ * w.im) • Complex.imCLM) w :=
  (hasFDerivAt_quadraticForm (f p) ε₁ ε₂ w).congr_of_eventuallyEq <| by
    filter_upwards [χ.open_target.mem_nhds hw] with z hz using hχ.apply_symm z hz

/-- The centre of a Morse chart is a critical point. -/
theorem mem_criticalSet (hχ : IsMorseChart W f X χ p r ε₁ ε₂) : p ∈ criticalSet W f := by
  have hg : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w : ℂ => f p + ε₁ * w.re ^ 2 + ε₂ * w.im ^ 2)
      (χ p) (0 : ℂ →L[ℝ] ℝ) := by
    have := hasFDerivAt_quadraticForm (f p) ε₁ ε₂ (χ p)
    rw [hχ.apply_eq] at this ⊢
    simpa using this.hasMFDerivAt
  have hχp : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) χ p (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ p) :=
    ((hχ.mdifferentiable.1 p hχ.mem_source).mdifferentiableAt
      (χ.open_source.mem_nhds hχ.mem_source)).hasMFDerivAt
  have hcomp := HasMFDerivAt.comp p hg hχp
  have hf : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f p
      ((0 : ℂ →L[ℝ] ℝ).comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ p)) :=
    hcomp.congr_of_eventuallyEq <| by
      filter_upwards [χ.open_source.mem_nhds hχ.mem_source] with x hx using hχ.apply_eq_add hx
  exact ⟨hf.mdifferentiableAt, by rw [hf.mfderiv]; exact ContinuousLinearMap.zero_comp _⟩

/-- A point of a Morse chart other than the centre is not a critical point. -/
theorem symm_notMem_criticalSet (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {w : ℂ}
    (hw : w ∈ χ.target) (h0 : w ≠ 0) : χ.symm w ∉ criticalSet W f := by
  rintro ⟨hd, h0'⟩
  have hsymm : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm w (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm w) :=
    ((hχ.mdifferentiable.2 w hw).mdifferentiableAt (χ.open_target.mem_nhds hw)).hasMFDerivAt
  have hcomp := HasMFDerivAt.comp w hd.hasMFDerivAt hsymm
  rw [h0', ContinuousLinearMap.zero_comp] at hcomp
  have h1 : HasFDerivAt (fun z => f (χ.symm z)) (0 : ℂ →L[ℝ] ℝ) w := hcomp.hasFDerivAt
  have h2 := (hχ.hasFDerivAt_comp_symm hw).unique h1
  have hre : 2 * ε₁ * w.re = 0 := by simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L 1) h2
  have him : 2 * ε₂ * w.im = 0 := by
    simpa using congrArg (fun L : ℂ →L[ℝ] ℝ => L Complex.I) h2
  have hε₁ : ε₁ ≠ 0 := by rcases hχ.sign₁ with h | h <;> rw [h] <;> norm_num
  have hε₂ : ε₂ ≠ 0 := by rcases hχ.sign₂ with h | h <;> rw [h] <;> norm_num
  refine h0 (Complex.ext ?_ ?_)
  · simpa [hε₁] using hre
  · simpa [hε₂] using him

/-- The centre is the only point of the domain of a Morse chart sent to the origin. -/
theorem eq_of_apply_eq_zero (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {x : W.carrier}
    (hx : x ∈ χ.source) (h0 : χ x = 0) : x = p := by
  rw [← χ.left_inv hx, h0, ← hχ.apply_eq, χ.left_inv hχ.mem_source]

/-- The centre is the only critical point in the domain of a Morse chart. -/
theorem mem_criticalSet_iff (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {x : W.carrier}
    (hx : x ∈ χ.source) : x ∈ criticalSet W f ↔ x = p := by
  refine ⟨fun hc => ?_, fun h => h ▸ hχ.mem_criticalSet⟩
  by_contra hne
  have := hχ.symm_notMem_criticalSet (χ.map_source hx) fun h0 =>
    hne (hχ.eq_of_apply_eq_zero hx h0)
  rw [χ.left_inv hx] at this
  exact this hc

/-- A point of the domain of a Morse chart which is not critical is not sent to the origin. -/
theorem apply_ne_zero (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {x : W.carrier}
    (hx : x ∈ χ.source) (hc : x ∉ criticalSet W f) : χ x ≠ 0 := fun h0 =>
  hc ((hχ.mem_criticalSet_iff hx).2 (hχ.eq_of_apply_eq_zero hx h0))

/-- A Morse chart carries the field to the standard field of the quadratic form. -/
theorem mfderiv_apply_field (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {x : W.carrier}
    (hx : x ∈ χ.source) (h0 : χ x ≠ 0) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ x (X x) = stdField ε₁ ε₂ (χ x) := by
  have key : ∀ w ∈ χ.target, w ≠ 0 →
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ (χ.symm w) (X (χ.symm w)) = stdField ε₁ ε₂ w := by
    intro w hw hw0
    rw [hχ.field_eq w hw hw0]
    exact DFunLike.congr_fun (hχ.mdifferentiable.comp_symm_deriv hw) _
  have := key (χ x) (χ.map_source hx) h0
  rwa [χ.left_inv hx] at this

/-- In a Morse chart, a curve whose velocity is the field solves the differential equation of
the standard field of the quadratic form. -/
theorem hasDerivWithinAt_comp (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {γ : ℝ → W.carrier}
    {s : Set ℝ} {t : ℝ}
    (hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s t ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ t))))
    (hx : γ t ∈ χ.source) (h0 : χ (γ t) ≠ 0) :
    HasDerivWithinAt (fun u => χ (γ u)) (stdField ε₁ ε₂ (χ (γ t))) s t := by
  have hχt : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) χ (γ t) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ (γ t)) :=
    ((hχ.mdifferentiable.1 _ hx).mdifferentiableAt (χ.open_source.mem_nhds hx)).hasMFDerivAt
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 ?_
  refine (hχt.comp_hasMFDerivWithinAt t hγ).congr_mfderiv (ContinuousLinearMap.ext ?_)
  intro (c : ℝ)
  show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) χ (γ t) (c • X (γ t)) = c • stdField ε₁ ε₂ (χ (γ t))
  rw [map_smul, hχ.mfderiv_apply_field hx h0]
  rfl

/-- The inverse of a Morse chart carries a curve in the disc which solves the differential
equation of the standard field of the quadratic form to a curve whose velocity is the field. -/
theorem hasMFDerivWithinAt_symm_comp (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    {q : ℝ → ℂ} {s : Set ℝ} {t : ℝ} (hq : HasDerivWithinAt q (stdField ε₁ ε₂ (q t)) s t)
    (ht : q t ∈ χ.target) (h0 : q t ≠ 0) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => χ.symm (q u)) s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (χ.symm (q t)))) := by
  have hsymm : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm (q t)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm (q t)) :=
    ((hχ.mdifferentiable.2 _ ht).mdifferentiableAt (χ.open_target.mem_nhds ht)).hasMFDerivAt
  have hq' : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) q s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (stdField ε₁ ε₂ (q t))) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hq.hasFDerivWithinAt
  refine (hsymm.comp_hasMFDerivWithinAt t hq').congr_mfderiv (ContinuousLinearMap.ext ?_)
  intro (c : ℝ)
  show mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm (q t) (c • stdField ε₁ ε₂ (q t)) =
    c • X (χ.symm (q t))
  rw [hχ.field_eq _ ht h0]
  exact (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ.symm (q t)).map_smul c _

end IsMorseChart

/-- Along an integral curve of a gradient-like field that avoids the critical points the
function increases at unit speed. -/
theorem IsGradientLike.apply_eq_add_of_isMIntegralCurveOn (hX : IsGradientLike W f X) {τ : ℝ}
    {γ : ℝ → W.carrier} (hγ : IsMIntegralCurveOn γ X (Icc 0 τ))
    (hcrit : ∀ s ∈ Icc 0 τ, γ s ∉ criticalSet W f) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    f (γ s) = f (γ 0) + s := by
  have hder : ∀ t ∈ Icc 0 τ, HasDerivWithinAt (fun u => f (γ u) - u) 0 (Icc 0 τ) t := by
    intro t ht
    have h1 : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ t) (X (γ t)) = 1 := hX.mfderiv_apply _ (hcrit t ht)
    have hd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ t) := by
      by_contra hd
      rw [mfderiv_zero_of_not_mdifferentiableAt hd] at h1
      exact zero_ne_one (α := ℝ) h1
    have h3 : HasDerivWithinAt (fun u => f (γ u)) 1 (Icc 0 τ) t := by
      rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
      refine hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 ?_
      refine (hd.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)).congr_mfderiv
        (ContinuousLinearMap.ext ?_)
      intro (c : ℝ)
      show mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (γ t) (c • X (γ t)) = c • (1 : ℝ)
      rw [map_smul, h1]
      rfl
    have h4 : HasDerivWithinAt (fun u => f (γ u) - u) (1 - 1) (Icc 0 τ) t :=
      h3.sub (hasDerivWithinAt_id t _)
    rwa [sub_self] at h4
  have h0 : (0 : ℝ) ∈ Icc 0 τ := ⟨le_rfl, hs.1.trans hs.2⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℝ)) (C := 0)
    hder (by simp) (convex_Icc 0 τ) h0 hs
  simp only [zero_mul, norm_le_zero_iff, sub_zero] at this
  linarith

/-- An integral curve of the field which avoids the critical points, stays between the levels
`f p - η` and `f p + η` and meets the slab of a Morse chart lies in the slab. -/
theorem IsMorseChart.forall_mem_chartSlab (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hdef : ε₁ = ε₂ → η < 2 * ζ) {τ : ℝ} {γ : ℝ → W.carrier}
    (hγ : IsMIntegralCurveOn γ X (Icc 0 τ)) (hcrit : ∀ s ∈ Icc 0 τ, γ s ∉ criticalSet W f)
    (hlevel : ∀ s ∈ Icc 0 τ, |f (γ s) - f p| ≤ η) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc 0 τ)
    (h₀ : γ s₀ ∈ chartSlab f χ p η ζ) {s : ℝ} (hs : s ∈ Icc 0 τ) :
    γ s ∈ chartSlab f χ p η ζ := by
  have hcont : ContinuousOn γ (Icc 0 τ) := fun t ht => (hγ t ht).continuousWithinAt
  -- the level of a point of the chart is the quadratic form of its coordinates
  have hform : ∀ t ∈ Icc 0 τ, γ t ∈ χ.source →
      |ε₁ * (χ (γ t)).re ^ 2 + ε₂ * (χ (γ t)).im ^ 2| ≤ η := by
    intro t ht hsrc
    have h1 := hlevel t ht
    rwa [hχ.apply_eq_add hsrc, show f p + ε₁ * (χ (γ t)).re ^ 2 + ε₂ * (χ (γ t)).im ^ 2 - f p =
      ε₁ * (χ (γ t)).re ^ 2 + ε₂ * (χ (γ t)).im ^ 2 by ring] at h1
  -- a bound on the product of the coordinates that propagates along the curve
  obtain ⟨c, hcζ, hc₀, hprop⟩ : ∃ c : ℝ, c < ζ ∧ |(χ (γ s₀)).re * (χ (γ s₀)).im| ≤ c ∧
      ∀ t ∈ Icc 0 τ, ∀ u ∈ Icc 0 τ, (∀ v ∈ uIcc t u, γ v ∈ χ.source) →
        |(χ (γ t)).re * (χ (γ t)).im| ≤ c → |(χ (γ u)).re * (χ (γ u)).im| ≤ c := by
    by_cases hε : ε₁ = ε₂
    · -- the definite case: the product is at most half the quadratic form
      have hbound : ∀ t ∈ Icc 0 τ, γ t ∈ χ.source →
          |(χ (γ t)).re * (χ (γ t)).im| ≤ η / 2 := by
        intro t ht hsrc
        have h1 := hform t ht hsrc
        rw [← hε, ← mul_add, abs_mul] at h1
        have h2 : |ε₁| = 1 := by rcases hχ.sign₁ with h | h <;> rw [h] <;> simp
        rw [h2, one_mul, abs_of_nonneg (by positivity)] at h1
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg ((χ (γ t)).re + (χ (γ t)).im),
          sq_nonneg ((χ (γ t)).re - (χ (γ t)).im)]
      exact ⟨η / 2, by linarith [hdef hε], hbound s₀ hs₀ h₀.1,
        fun t _ u hu hsrc _ => hbound u hu (hsrc u right_mem_uIcc)⟩
    · -- the saddle case: the product is constant along the curve
      have h1 : ε₁ = -1 := by
        rcases hχ.sign₁ with h | h
        · rcases hχ.sign₂ with h' | h'
          · exact absurd (h.trans h'.symm) hε
          · have := hχ.le
            rw [h, h'] at this
            norm_num at this
        · exact h
      have h2 : ε₂ = 1 := by
        rcases hχ.sign₂ with h | h
        · exact h
        · exact absurd (h1.trans h.symm) hε
      refine ⟨|(χ (γ s₀)).re * (χ (γ s₀)).im|, h₀.2.2, le_rfl, fun t ht u hu hsrc hle => ?_⟩
      have hsub : uIcc t u ⊆ Icc 0 τ := uIcc_subset_Icc ht hu
      have hder : ∀ v ∈ uIcc t u,
          HasDerivWithinAt (fun v => (χ (γ v)).re * (χ (γ v)).im) 0 (uIcc t u) v := by
        intro v hv
        have hq := (hχ.hasDerivWithinAt_comp (hγ v (hsub hv)) (hsrc v hv)
          (hχ.apply_ne_zero (hsrc v hv) (hcrit v (hsub hv)))).mono hsub
        have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt v hq)
        have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt v hq)
        have hmul := hre.mul him
        refine hmul.congr_deriv ?_
        simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, stdField_re,
          stdField_im, h1, h2]
        ring
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := fun _ => (0 : ℝ))
        (C := 0) hder (by simp) (convex_uIcc t u) left_mem_uIcc right_mem_uIcc
      simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
      rw [this]
      exact hle
  -- the closed cross is a compact subset of the image of the chart
  set K : Set ℂ := {w | |ε₁ * w.re ^ 2 + ε₂ * w.im ^ 2| ≤ η ∧ |w.re * w.im| ≤ c}
  have hKcl : IsClosed K := by
    have h1 : Continuous fun w : ℂ => |ε₁ * w.re ^ 2 + ε₂ * w.im ^ 2| := by fun_prop
    have h2 : Continuous fun w : ℂ => |w.re * w.im| := by fun_prop
    exact (isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const)
  have hKsub : K ⊆ χ.target := fun w hw => by
    rw [hχ.target_eq, mem_ball_zero_iff]
    exact hH w hw.1 (hw.2.trans hcζ.le)
  have hKcpt : IsCompact K := Metric.isCompact_of_isClosed_isBounded hKcl
    (Metric.isBounded_ball.subset (hχ.target_eq ▸ hKsub))
  have hCcl : IsClosed (χ.symm '' K) :=
    (hKcpt.image_of_continuousOn (χ.continuousOn_symm.mono hKsub)).isClosed
  have hchar : ∀ t ∈ Icc 0 τ, (γ t ∈ χ.symm '' K ↔
      γ t ∈ χ.source ∧ |(χ (γ t)).re * (χ (γ t)).im| ≤ c) := by
    intro t ht
    constructor
    · rintro ⟨w, hw, hwt⟩
      have hsrc : γ t ∈ χ.source := hwt ▸ χ.map_target (hKsub hw)
      refine ⟨hsrc, ?_⟩
      rw [← hwt, χ.right_inv (hKsub hw)]
      exact hw.2
    · rintro ⟨hsrc, hle⟩
      exact ⟨χ (γ t), ⟨hform t ht hsrc, hle⟩, χ.left_inv hsrc⟩
  -- the times at which the curve is in the compact piece form an open and closed set
  have : PreconnectedSpace (Icc (0 : ℝ) τ) := Subtype.preconnectedSpace isPreconnected_Icc
  let S : Set (Icc (0 : ℝ) τ) := {t | γ t ∈ χ.symm '' K}
  have hScl : IsClosed S := hCcl.preimage (continuousOn_iff_continuous_domRestrict.1 hcont)
  have hSop : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro t ht
    have htc := (hchar t t.2).1 ht
    have hmem : γ ⁻¹' χ.source ∈ 𝓝[Icc 0 τ] (t : ℝ) :=
      (hcont t t.2).preimage_mem_nhdsWithin (χ.open_source.mem_nhds htc.1)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hmem
    refine ⟨δ, hδ, fun u hu => ?_⟩
    have hseg : ∀ v ∈ uIcc (t : ℝ) u, γ v ∈ χ.source := by
      intro v hv
      refine hball ⟨?_, uIcc_subset_Icc t.2 u.2 hv⟩
      rw [Metric.mem_ball, Real.dist_eq]
      have h1 : |(u : ℝ) - t| < δ := by
        have := Metric.mem_ball.1 hu
        rwa [Subtype.dist_eq, Real.dist_eq] at this
      exact (abs_sub_left_of_mem_uIcc hv).trans_lt h1
    exact (hchar u u.2).2 ⟨hseg u right_mem_uIcc, hprop t t.2 u u.2 hseg htc.2⟩
  have hSne : S.Nonempty := ⟨⟨s₀, hs₀⟩, (hchar s₀ hs₀).2 ⟨h₀.1, hc₀⟩⟩
  have hS : S = univ := IsClopen.eq_univ ⟨hScl, hSop⟩ hSne
  have hsS : (⟨s, hs⟩ : Icc (0 : ℝ) τ) ∈ S := hS ▸ mem_univ _
  have hsc := (hchar s hs).1 hsS
  exact ⟨hsc.1, hlevel s hs, hsc.2.trans_lt hcζ⟩

/-- X1: a flow line that starts in the slab stays in it as long as the function is at most
`f p + η`. -/
theorem IsMorseChart.mem_chartSlab_of_flowsTo (hX : IsGradientLike W f X)
    (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hdef : ε₁ = ε₂ → η < 2 * ζ) {τ : ℝ} {z z' : W.carrier} (hf : FlowsTo W f X τ z z')
    (hz : z ∈ chartSlab f χ p η ζ) (hz' : f z' ≤ f p + η) : z' ∈ chartSlab f χ p η ζ := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, hcrit⟩ := hf
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ
  have hτ' : τ ∈ Icc 0 τ := right_mem_Icc.2 hτ
  have hlevel : ∀ s ∈ Icc 0 τ, |f (γ s) - f p| ≤ η := by
    intro s hs
    have h1 := hX.apply_eq_add_of_isMIntegralCurveOn hγ hcrit hs
    have h2 := hX.apply_eq_add_of_isMIntegralCurveOn hγ hcrit hτ'
    have h3 := abs_le.1 hz.2.1
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  exact hχ.forall_mem_chartSlab hH hdef hγ hcrit hlevel h0 hz hτ'

/-- X2: a flow line that ends in the slab has been in it as long as the function was at least
`f p - η`. -/
theorem IsMorseChart.mem_chartSlab_of_flowsTo' (hX : IsGradientLike W f X)
    (hχ : IsMorseChart W f X χ p r ε₁ ε₂)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hdef : ε₁ = ε₂ → η < 2 * ζ) {τ : ℝ} {z z' : W.carrier} (hf : FlowsTo W f X τ z z')
    (hz' : z' ∈ chartSlab f χ p η ζ) (hz : f p - η ≤ f z) : z ∈ chartSlab f χ p η ζ := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, hcrit⟩ := hf
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ
  have hτ' : τ ∈ Icc 0 τ := right_mem_Icc.2 hτ
  have hlevel : ∀ s ∈ Icc 0 τ, |f (γ s) - f p| ≤ η := by
    intro s hs
    have h1 := hX.apply_eq_add_of_isMIntegralCurveOn hγ hcrit hs
    have h2 := hX.apply_eq_add_of_isMIntegralCurveOn hγ hcrit hτ'
    have h3 := abs_le.1 hz'.2.1
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  exact hχ.forall_mem_chartSlab hH hdef hγ hcrit hlevel hτ' hz' h0

/-- X3: two Morse charts with the same radius and signs carry the flow lines inside the slab of
the first to flow lines of the second. -/
theorem IsMorseChart.flowsTo_symm_comp {W' : BordismB M' N'} {f' : W'.carrier → ℝ}
    {X' : (x : W'.carrier) → TangentSpace (𝓡∂ 2) x} {χ' : OpenPartialHomeomorph W'.carrier ℂ}
    {p' : W'.carrier} (hX : IsGradientLike W f X)
    (hχ : IsMorseChart W f X χ p r ε₁ ε₂) (hχ' : IsMorseChart W' f' X' χ' p' r ε₁ ε₂)
    (hH : ∀ z : ℂ, |ε₁ * z.re ^ 2 + ε₂ * z.im ^ 2| ≤ η → |z.re * z.im| ≤ ζ → ‖z‖ < r)
    (hdef : ε₁ = ε₂ → η < 2 * ζ) {τ : ℝ} {z z' : W.carrier} (hf : FlowsTo W f X τ z z')
    (hz : z ∈ chartSlab f χ p η ζ) (hz' : z' ∈ chartSlab f χ p η ζ) :
    FlowsTo W' f' X' τ (χ'.symm (χ z)) (χ'.symm (χ z')) := by
  obtain ⟨hτ, γ, rfl, rfl, hγ, hcrit⟩ := hf
  have h0 : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ
  have hτ' : τ ∈ Icc 0 τ := right_mem_Icc.2 hτ
  have hlevel : ∀ s ∈ Icc 0 τ, |f (γ s) - f p| ≤ η := by
    intro s hs
    have h1 := hX.apply_eq_add_of_isMIntegralCurveOn hγ hcrit hs
    have h2 := hX.apply_eq_add_of_isMIntegralCurveOn hγ hcrit hτ'
    have h3 := abs_le.1 hz.2.1
    have h4 := abs_le.1 hz'.2.1
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  have hsrc : ∀ s ∈ Icc 0 τ, γ s ∈ χ.source := fun s hs =>
    (hχ.forall_mem_chartSlab hH hdef hγ hcrit hlevel h0 hz hs).1
  have htar : ∀ s ∈ Icc 0 τ, χ (γ s) ∈ χ'.target := fun s hs => by
    rw [hχ'.target_eq, ← hχ.target_eq]
    exact χ.map_source (hsrc s hs)
  have hne : ∀ s ∈ Icc 0 τ, χ (γ s) ≠ 0 := fun s hs =>
    hχ.apply_ne_zero (hsrc s hs) (hcrit s hs)
  refine ⟨hτ, fun s => χ'.symm (χ (γ s)), rfl, rfl, fun t ht => ?_, fun s hs =>
    hχ'.symm_notMem_criticalSet (htar s hs) (hne s hs)⟩
  exact hχ'.hasMFDerivWithinAt_symm_comp (hχ.hasDerivWithinAt_comp (hγ t ht) (hsrc t ht) (hne t ht))
    (htar t ht) (hne t ht)

/-- X4: the type of the critical point in a Morse chart: both signs are `1` exactly at a local
minimum, both are `-1` exactly at a local maximum. -/
theorem IsMorseChart.isLocalMin_iff (hχ : IsMorseChart W f X χ p r ε₁ ε₂) :
    (IsLocalMin f p ↔ ε₁ = 1) ∧ (IsLocalMax f p ↔ ε₂ = -1) := by
  have hsrc : χ.source ∈ 𝓝 p := χ.open_source.mem_nhds hχ.mem_source
  have h0 : (0 : ℂ) ∈ χ.target := hχ.apply_eq ▸ χ.map_source hχ.mem_source
  have hp : χ.symm 0 = p := by rw [← hχ.apply_eq, χ.left_inv hχ.mem_source]
  -- the two coordinate axes through the critical point
  have haxis : ∀ e : ℂ, ∀ P : W.carrier → Prop, (∀ᶠ x in 𝓝 p, P x) →
      ∃ t : ℝ, t ≠ 0 ∧ (t : ℂ) * e ∈ χ.target ∧ P (χ.symm ((t : ℂ) * e)) := by
    intro e P hP
    have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * e) 0 := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) * e ∈ χ.target :=
      hc.preimage_mem_nhds (by simpa using χ.open_target.mem_nhds h0)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, P (χ.symm ((t : ℂ) * e)) := by
      have hc' : ContinuousAt (fun t : ℝ => χ.symm ((t : ℂ) * e)) 0 := by
        refine ContinuousAt.comp (g := χ.symm) ?_ hc
        simpa using χ.continuousAt_symm h0
      refine hc'.eventually ?_
      simpa [hp] using hP
    obtain ⟨t, ⟨h1t, h2t⟩, h3t⟩ :=
      ((h1.and h2).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists
        (f := 𝓝[≠] (0 : ℝ))
    exact ⟨t, h3t, h1t, h2t⟩
  constructor
  · constructor
    · intro hmin
      rcases hχ.sign₁ with h | h
      · exact h
      · exfalso
        obtain ⟨t, ht, htar, hle⟩ := haxis 1 _ hmin
        have e1 : ((t : ℂ) * 1).re = t := by simp
        have e2 : ((t : ℂ) * 1).im = 0 := by simp
        rw [hχ.apply_symm _ htar, h, e1, e2] at hle
        have : 0 < t ^ 2 := by positivity
        linarith
    · intro h1
      have h2 : ε₂ = 1 := by
        rcases hχ.sign₂ with h | h
        · exact h
        · have := hχ.le
          rw [h1, h] at this
          norm_num at this
      filter_upwards [hsrc] with x hx
      rw [hχ.apply_eq_add hx, h1, h2]
      nlinarith [sq_nonneg (χ x).re, sq_nonneg (χ x).im]
  · constructor
    · intro hmax
      rcases hχ.sign₂ with h | h
      · exfalso
        obtain ⟨t, ht, htar, hle⟩ := haxis Complex.I _ hmax
        have e1 : ((t : ℂ) * Complex.I).re = 0 := by simp
        have e2 : ((t : ℂ) * Complex.I).im = t := by simp
        rw [hχ.apply_symm _ htar, h, e1, e2] at hle
        have : 0 < t ^ 2 := by positivity
        linarith
      · exact h
    · intro h2
      have h1 : ε₁ = -1 := by
        rcases hχ.sign₁ with h | h
        · have := hχ.le
          rw [h2, h] at this
          norm_num at this
        · exact h
      filter_upwards [hsrc] with x hx
      rw [hχ.apply_eq_add hx, h1, h2]
      nlinarith [sq_nonneg (χ x).re, sq_nonneg (χ x).im]

/-- X5: a Morse chart can be shrunk. -/
theorem IsMorseChart.exists_restrict (hχ : IsMorseChart W f X χ p r ε₁ ε₂) {r' : ℝ}
    (hr : 0 < r') (hle : r' ≤ r) :
    ∃ χ' : OpenPartialHomeomorph W.carrier ℂ, IsMorseChart W f X χ' p r' ε₁ ε₂ ∧
      χ'.source ⊆ χ.source ∧ (∀ x ∈ χ'.source, χ' x = χ x) ∧
      ∀ q ∈ Metric.ball (0 : ℂ) r', χ'.symm q = χ.symm q :=
  ⟨BordismB.restrBall χ r', hχ.restrBall hr hle, fun _ hx => (mem_restrBall_source.1 hx).1,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- X6: the first axis of a Morse chart whose first sign is `-1` is a flow line, run towards the
critical point. -/
theorem IsMorseChart.flowsTo_axis (hχ : IsMorseChart W f X χ p r (-1) ε₂) {η η₀ s : ℝ}
    (hη : 0 < η) (hle : η ≤ η₀) (hr : η₀ < r ^ 2) (hs : s = 1 ∨ s = -1) :
    FlowsTo W f X (η₀ - η) (χ.symm ((s * Real.sqrt η₀ : ℝ) : ℂ))
      (χ.symm ((s * Real.sqrt η : ℝ) : ℂ)) := by
  have hs0 : s ≠ 0 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hs1 : |s| = 1 := by rcases hs with h | h <;> rw [h] <;> simp
  have hss : s * s = 1 := by rcases hs with h | h <;> rw [h] <;> norm_num
  have hpos : ∀ u ∈ Icc 0 (η₀ - η), 0 < Real.sqrt (η₀ - u) := fun u hu =>
    Real.sqrt_pos.2 (by linarith [hu.2])
  have hq0 : ∀ u ∈ Icc 0 (η₀ - η), ((s * Real.sqrt (η₀ - u) : ℝ) : ℂ) ≠ 0 := fun u hu =>
    Complex.ofReal_ne_zero.2 (mul_ne_zero hs0 (hpos u hu).ne')
  have hqt : ∀ u ∈ Icc 0 (η₀ - η), ((s * Real.sqrt (η₀ - u) : ℝ) : ℂ) ∈ χ.target := by
    intro u hu
    rw [hχ.target_eq, mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, hs1,
      one_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_lt' hχ.pos]
    linarith [hu.1]
  have hqd : ∀ u ∈ Icc 0 (η₀ - η),
      HasDerivAt (fun u : ℝ => ((s * Real.sqrt (η₀ - u) : ℝ) : ℂ))
        (stdField (-1) ε₂ ((s * Real.sqrt (η₀ - u) : ℝ) : ℂ)) u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => η₀ - u) (-1) u := by
      simpa using (hasDerivAt_id u).const_sub η₀
    have h2 := ((h1.sqrt (Real.sqrt_pos.1 (hpos u hu)).ne').const_mul s).ofReal_comp
    refine h2.congr_deriv ?_
    rw [stdField_neg_one_ofReal ε₂ (mul_ne_zero hs0 (hpos u hu).ne')]
    congr 1
    have := (hpos u hu).ne'
    field_simp
    linear_combination (-1 : ℝ) * hss
  refine ⟨sub_nonneg.2 hle, fun u => χ.symm ((s * Real.sqrt (η₀ - u) : ℝ) : ℂ), ?_, ?_,
    fun u hu => hχ.hasMFDerivWithinAt_symm_comp (hqd u hu).hasDerivWithinAt (hqt u hu) (hq0 u hu),
    fun u hu => hχ.symm_notMem_criticalSet (hqt u hu) (hq0 u hu)⟩
  · simp only [sub_zero]
  · simp only [sub_sub_cancel]

end BordismB
