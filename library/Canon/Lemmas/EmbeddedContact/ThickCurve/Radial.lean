/-
Stokes' theorem for thick holomorphic curves and radial functions.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Fibre
import Canon.Lemmas.EmbeddedContact.ThickCurve.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The mass of a closed two-form in balls

The integral of a closed two-form on `ℂ × ℂ` against the standard symplectic form and a radial
function is zero up to a term with the derivative of the function. For a suitable function this
bounds the mass in a small ball by that in a large ball, if the form is nearly positive on the
complex lines through the centre.

## Main results

* `EmbeddedContact.integral_radial`: Stokes' theorem.
* `EmbeddedContact.exists_integral_norm_div_le`: the masses in two balls.
-/

open Complex MeasureTheory Metric Set
open scoped ContDiff

namespace EmbeddedContact

variable {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {V : Set (ℂ × ℂ)} {g : ℂ × ℂ → ℝ}

/-- Integration by parts with a function that is only defined near the support. -/
theorem integral_mul_fderiv_add (hV : IsOpen V) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hgV : tsupport g ⊆ V) {w : ℂ × ℂ → ℝ} (hw : ContDiffOn ℝ 1 w V) (v : ℂ × ℂ) :
    Integrable (fun x => g x * fderiv ℝ w x v + fderiv ℝ g x v * w x) ∧
      ∫ x, (g x * fderiv ℝ w x v + fderiv ℝ g x v * w x) = 0 := by
  have h₁ : ContinuousOn w V := hw.continuousOn
  have h₂ : ContinuousOn (fun x => fderiv ℝ w x v) V :=
    (hw.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  have h₃ : Continuous fun x => fderiv ℝ g x v :=
    (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi {φ ψ : ℂ × ℂ → ℝ} (hφ : Continuous φ) (hφg : tsupport φ ⊆ tsupport g)
      (hψ : ContinuousOn ψ V) : Integrable fun x => φ x * ψ x := by
    refine Continuous.integrable_of_hasCompactSupport (continuous_of_tsupport fun x hx => ?_)
      (HasCompactSupport.mul_right (hc.mono' ((subset_tsupport _).trans hφg)))
    have hxV : x ∈ V := hgV (hφg (tsupport_mul_subset_left hx))
    exact hφ.continuousAt.mul (hψ.continuousAt (hV.mem_nhds hxV))
  have i₁ := hi hg.continuous subset_rfl h₂
  have i₂ := hi h₃ (tsupport_fderiv_apply_subset ℝ v) h₁
  have : (volume : Measure (ℂ × ℂ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  refine ⟨i₁.add i₂, ?_⟩
  rw [integral_add i₁ i₂, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i₂ i₁
    (hi hg.continuous subset_rfl h₁) (fun x _ => hg.differentiable one_ne_zero x) fun x hx =>
      (hw.contDiffAt (hV.mem_nhds (hgV hx))).differentiableAt one_ne_zero, neg_add_cancel]

/-- A two-form on a vector and its product with `i`. -/
theorem apply_I_smul (T : (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (x : ℂ × ℂ) : T ![x, I • x] =
    euclid x x * (T ![(1, 0), (I, 0)] + T ![(0, 1), (0, I)]) -
      ((x.1.re ^ 2 + x.1.im ^ 2) * T ![(0, 1), (0, I)] +
        (x.2.re ^ 2 + x.2.im ^ 2) * T ![(1, 0), (I, 0)] +
        (x.1.re * x.2.re + x.1.im * x.2.im) * (T ![(I, 0), (0, 1)] - T ![(1, 0), (0, I)]) +
        (x.1.re * x.2.im - x.1.im * x.2.re) * (T ![(I, 0), (0, I)] + T ![(1, 0), (0, 1)])) := by
  obtain ⟨⟨a, b⟩, c, d⟩ := x
  have hx : ((⟨a, b⟩, ⟨c, d⟩) : ℂ × ℂ) = a • (1, 0) + b • (I, 0) + (c • (0, 1) + d • (0, I)) := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  have hI : I • ((⟨a, b⟩, ⟨c, d⟩) : ℂ × ℂ) =
      -b • (1, 0) + a • (I, 0) + (-d • (0, 1) + c • (0, I)) := by
    refine Prod.ext (Complex.ext ?_ ?_) (Complex.ext ?_ ?_) <;> simp
  rw [euclid_apply]
  conv_lhs => rw [hI, hx]
  simp only [← twoForm_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
    smul_eq_mul, twoForm_self, twoForm_swap T (1, 0) (I, 0), twoForm_swap T (1, 0) (0, 1),
    twoForm_swap T (1, 0) (0, I), twoForm_swap T (I, 0) (0, 1), twoForm_swap T (I, 0) (0, I),
    twoForm_swap T (0, 1) (0, I)]
  ring

/-- The derivative of a linear function times a component of a two-form. -/
theorem hasFDerivAt_mul_apply {x : ℂ × ℂ} (h : DifferentiableAt ℝ τ x) (A : ℂ × ℂ →L[ℝ] ℝ)
    (v w : ℂ × ℂ) : HasFDerivAt (fun y => A y * τ y ![v, w])
      (A x • ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![v, w]) ∘L fderiv ℝ τ x) +
        τ x ![v, w] • A) x :=
  A.hasFDerivAt.mul ((ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![v, w]).hasFDerivAt.comp x
    h.hasFDerivAt)

/-- **Stokes' theorem** for a closed two-form, the standard symplectic form and a radial
function. -/
theorem integral_radial (hV : IsOpen V) (hτ : ContDiffOn ℝ 1 τ V)
    (hd : ∀ x ∈ V, extDeriv τ x = 0) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (hgV : tsupport g ⊆ V) {a : ℂ × ℂ → ℝ} (ha : ∀ x v, fderiv ℝ g x v = 2 * a x * euclid x v) :
    Integrable (fun x => (g x + a x * euclid x x) *
        (τ x ![(1, 0), (I, 0)] + τ x ![(0, 1), (0, I)]) - a x * τ x ![x, I • x]) ∧
      ∫ x, ((g x + a x * euclid x x) * (τ x ![(1, 0), (I, 0)] + τ x ![(0, 1), (0, I)]) -
        a x * τ x ![x, I • x]) = 0 := by
  have ht (v w : ℂ × ℂ) : ContDiffOn ℝ 1 (fun x => τ x ![v, w]) V :=
    (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![v, w]).contDiff.comp_contDiffOn hτ
  have hl (L : ℂ × ℂ →L[ℝ] ℝ) : ContDiffOn ℝ 1 (fun x => L x) V := L.contDiff.contDiffOn
  let X₁ : ℂ × ℂ →L[ℝ] ℝ := reCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ
  let X₂ : ℂ × ℂ →L[ℝ] ℝ := imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ
  let X₃ : ℂ × ℂ →L[ℝ] ℝ := reCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ
  let X₄ : ℂ × ℂ →L[ℝ] ℝ := imCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ
  -- the vector field
  let W₁ : ℂ × ℂ → ℝ := fun x => X₁ x * τ x ![(0, 1), (0, I)] + X₄ x * τ x ![(I, 0), (0, I)] +
    X₃ x * τ x ![(I, 0), (0, 1)]
  let W₂ : ℂ × ℂ → ℝ := fun x => X₂ x * τ x ![(0, 1), (0, I)] - X₄ x * τ x ![(1, 0), (0, I)] -
    X₃ x * τ x ![(1, 0), (0, 1)]
  let W₃ : ℂ × ℂ → ℝ := fun x => X₃ x * τ x ![(1, 0), (I, 0)] - X₂ x * τ x ![(I, 0), (0, I)] -
    X₁ x * τ x ![(1, 0), (0, I)]
  let W₄ : ℂ × ℂ → ℝ := fun x => X₄ x * τ x ![(1, 0), (I, 0)] + X₂ x * τ x ![(I, 0), (0, 1)] +
    X₁ x * τ x ![(1, 0), (0, 1)]
  have w₁ := integral_mul_fderiv_add hV hg hc hgV (w := W₁)
    ((((hl X₁).mul (ht _ _)).add ((hl X₄).mul (ht _ _))).add ((hl X₃).mul (ht _ _))) (1, 0)
  have w₂ := integral_mul_fderiv_add hV hg hc hgV (w := W₂)
    ((((hl X₂).mul (ht _ _)).sub ((hl X₄).mul (ht _ _))).sub ((hl X₃).mul (ht _ _))) (I, 0)
  have w₃ := integral_mul_fderiv_add hV hg hc hgV (w := W₃)
    ((((hl X₃).mul (ht _ _)).sub ((hl X₂).mul (ht _ _))).sub ((hl X₁).mul (ht _ _))) (0, 1)
  have w₄ := integral_mul_fderiv_add hV hg hc hgV (w := W₄)
    ((((hl X₄).mul (ht _ _)).add ((hl X₂).mul (ht _ _))).add ((hl X₁).mul (ht _ _))) (0, I)
  set f : ℂ × ℂ → ℝ := fun x => (g x + a x * euclid x x) *
    (τ x ![(1, 0), (I, 0)] + τ x ![(0, 1), (0, I)]) - a x * τ x ![x, I • x] with hf
  have key : f = fun x => 2⁻¹ * ((g x * fderiv ℝ W₁ x (1, 0) + fderiv ℝ g x (1, 0) * W₁ x) +
      (g x * fderiv ℝ W₂ x (I, 0) + fderiv ℝ g x (I, 0) * W₂ x) +
      (g x * fderiv ℝ W₃ x (0, 1) + fderiv ℝ g x (0, 1) * W₃ x) +
      (g x * fderiv ℝ W₄ x (0, I) + fderiv ℝ g x (0, I) * W₄ x)) := by
    funext x
    by_cases hx : x ∈ V
    · have hτx : DifferentiableAt ℝ τ x :=
        (hτ.contDiffAt (hV.mem_nhds hx)).differentiableAt one_ne_zero
      have hX := hasFDerivAt_mul_apply hτx
      have d₁ : fderiv ℝ W₁ x = _ :=
        (((hX X₁ (0, 1) (0, I)).add (hX X₄ (I, 0) (0, I))).add (hX X₃ (I, 0) (0, 1))).fderiv
      have d₂ : fderiv ℝ W₂ x = _ :=
        (((hX X₂ (0, 1) (0, I)).sub (hX X₄ (1, 0) (0, I))).sub (hX X₃ (1, 0) (0, 1))).fderiv
      have d₃ : fderiv ℝ W₃ x = _ :=
        (((hX X₃ (1, 0) (I, 0)).sub (hX X₂ (I, 0) (0, I))).sub (hX X₁ (1, 0) (0, I))).fderiv
      have d₄ : fderiv ℝ W₄ x = _ :=
        (((hX X₄ (1, 0) (I, 0)).add (hX X₂ (I, 0) (0, 1))).add (hX X₁ (1, 0) (0, 1))).fderiv
      have c₁ := fderiv_apply_of_extDeriv (hd x hx) (1, 0) (0, 1) (0, I)
      have c₂ := fderiv_apply_of_extDeriv (hd x hx) (1, 0) (I, 0) (0, I)
      have c₃ := fderiv_apply_of_extDeriv (hd x hx) (1, 0) (I, 0) (0, 1)
      have c₄ := fderiv_apply_of_extDeriv (hd x hx) (I, 0) (0, 1) (0, I)
      rw [d₁, d₂, d₃, d₄]
      simp only [hf, apply_I_smul, ha, euclid_apply]
      simp [X₁, X₂, X₃, X₄, W₁, W₂, W₃, W₄, c₁, c₂, c₃, c₄]
      ring
    · have h₀ : x ∉ tsupport g := fun h => hx (hgV h)
      have h₁ : fderiv ℝ g x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
        h₀ (tsupport_fderiv_subset ℝ h)
      have h₂ : a x * euclid x x = 0 := by
        have := ha x x
        simp only [h₁, zero_apply] at this
        linarith
      have h₃ : a x * τ x ![x, I • x] = 0 := by
        rcases mul_eq_zero.1 h₂ with h | h
        · rw [h, zero_mul]
        · have hx0 : x = 0 := by
            have := sq_norm_le_euclid x
            rw [h] at this
            exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _)))
          rw [hx0, smul_zero, ← twoForm_apply, map_zero, mul_zero]
      simp [hf, image_eq_zero_of_notMem_tsupport h₀, h₁, h₂, h₃]
  rw [key]
  refine ⟨(((w₁.1.add w₂.1).add w₃.1).add w₄.1).const_mul _, ?_⟩
  rw [integral_const_mul]
  have hs := (integral_add ((w₁.1.add w₂.1).add w₃.1) w₄.1).trans (congrArg₂ _ ((integral_add
    (w₁.1.add w₂.1) w₃.1).trans (congrArg₂ _ (integral_add w₁.1 w₂.1) rfl)) rfl)
  rw [w₁.2, w₂.2, w₃.2, w₄.2] at hs
  refine (congrArg _ hs).trans ?_
  norm_num

/-- The square of the euclidean norm is smooth. -/
theorem contDiff_euclid {n : ℕ∞} : ContDiff ℝ n fun x : ℂ × ℂ => euclid x x := by
  simp only [euclid_self]
  exact (contDiff_fst.norm_sq ℝ).add (contDiff_snd.norm_sq ℝ)

/-- The derivative of the square of the euclidean norm. -/
theorem fderiv_euclid (x v : ℂ × ℂ) : fderiv ℝ (fun x : ℂ × ℂ => euclid x x) x v =
    2 * euclid x v := by
  have h (L : ℂ × ℂ →L[ℝ] ℝ) : HasFDerivAt (fun y => L y * L y) (L x • L + L x • L) x :=
    L.hasFDerivAt.mul L.hasFDerivAt
  have h₁ : fderiv ℝ (fun x : ℂ × ℂ => euclid x x) x = _ :=
    (((h (reCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ)).add
      (h (imCLM ∘L ContinuousLinearMap.fst ℝ ℂ ℂ))).add
    ((h (reCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ)).add
      (h (imCLM ∘L ContinuousLinearMap.snd ℝ ℂ ℂ)))).fderiv
  rw [h₁, euclid_apply]
  simp
  ring

/-- The main part of the integrand. -/
theorem sub_le_mul_div {C T r q e n u s φ : ℝ} (hC : 0 < C) (hs : 0 < s) (he : 0 ≤ e)
    (hu : n ^ 2 ≤ u) (hφ₀ : 0 ≤ φ) (hφ₁ : φ ≤ 1) (hT : T ≤ C * (r + e)) (hq : -(n ^ 2 * e) ≤ q) :
    φ * (s ^ 2 * (T / C)) / (u + s ^ 2) ^ 2 - e / max n s ^ 2 ≤
      φ * (s ^ 2 * r + q) / (u + s ^ 2) ^ 2 := by
  have hus : 0 < u + s ^ 2 := by nlinarith [sq_nonneg n, pow_pos hs 2]
  have hm : max n s ^ 2 ≤ u + s ^ 2 := by
    rcases max_choice n s with h | h <;> rw [h] <;> nlinarith [sq_nonneg n, sq_nonneg s]
  have hm₀ : 0 < max n s ^ 2 := pow_pos (lt_max_of_lt_right hs) 2
  have h₁ : e / (u + s ^ 2) ≤ e / max n s ^ 2 := by gcongr
  have h₂ : s ^ 2 * (T / C) - (u + s ^ 2) * e ≤ s ^ 2 * r + q := by
    have := mul_le_mul_of_nonneg_left ((div_le_iff₀' hC).2 hT) (sq_nonneg s)
    nlinarith
  have h₃ : φ * (e / (u + s ^ 2)) ≤ e / (u + s ^ 2) :=
    mul_le_of_le_one_left (div_nonneg he hus.le) hφ₁
  have h₄ : φ * (s ^ 2 * (T / C) - (u + s ^ 2) * e) / (u + s ^ 2) ^ 2 =
      φ * (s ^ 2 * (T / C)) / (u + s ^ 2) ^ 2 - φ * (e / (u + s ^ 2)) := by
    field_simp
  have h₅ : φ * (s ^ 2 * (T / C) - (u + s ^ 2) * e) / (u + s ^ 2) ^ 2 ≤
      φ * (s ^ 2 * r + q) / (u + s ^ 2) ^ 2 := by gcongr
  linarith

/-- The boundary part of the integrand. -/
theorem abs_sub_div_le {T r q u s : ℝ} (hs : 0 < s) (hu : 0 ≤ u) (hT : 0 ≤ T) (hr : |r| ≤ 2 * T)
    (hq : |q| ≤ T * u) : |(u * r - q) / (u + s ^ 2)| ≤ 3 * T := by
  have hus : 0 < u + s ^ 2 := by positivity
  rw [abs_div, abs_of_pos hus, div_le_iff₀ hus]
  have h₁ := abs_le.1 hr
  have h₂ := abs_le.1 hq
  have h₃ := mul_nonneg hT (sq_nonneg s)
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    nlinarith [mul_le_mul_of_nonneg_left h₁.1 hu, mul_le_mul_of_nonneg_left h₁.2 hu]

/-- A weight that is constant near the centre. -/
theorem integrableOn_div_max {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {μ : Measure E} {f : E → ℝ} {s : ℝ} (hs : 0 < s) {A : Set E}
    (hf : IntegrableOn f A μ) : IntegrableOn (fun x => f x / max ‖x‖ s ^ 2) A μ := by
  simp only [div_eq_mul_inv]
  refine hf.mul_bdd (c := (s ^ 2)⁻¹) ?_ (.of_forall fun x => ?_)
  · exact (((continuous_norm.max continuous_const).pow 2).inv₀ fun x =>
      (pow_pos (lt_max_of_lt_right hs) 2).ne').aestronglyMeasurable
  · rw [norm_inv, norm_pow, Real.norm_of_nonneg (hs.le.trans (le_max_right _ _))]
    gcongr
    exact le_max_right _ _

/-- **The mass in small balls** is bounded by that in large balls, up to an error. -/
theorem exists_integral_norm_div_le {C : ℝ} (hC : 0 < C) : ∃ c, 0 < c ∧
    ∀ {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {V : Set (ℂ × ℂ)} {E : ℂ × ℂ → ℝ} {s t : ℝ},
      IsOpen V → ContDiffOn ℝ 1 τ V → (∀ x ∈ V, extDeriv τ x = 0) → 0 < s → 2 * s ≤ t →
      closedBall 0 t ⊆ V → IntegrableOn E (ball 0 t) → (∀ x ∈ ball 0 t, 0 ≤ E x) →
      (∀ x ∈ ball 0 t, ‖τ x‖ ≤ C * (τ x ![(1, 0), (I, 0)] + τ x ![(0, 1), (0, I)] + E x)) →
      (∀ x ∈ ball 0 t, -(‖x‖ ^ 2 * E x) ≤ τ x ![x, I • x]) →
        (∫ x in ball 0 s, ‖τ x‖) / s ^ 2 ≤
          c * ((∫ x in ball 0 t, ‖τ x‖) / t ^ 2 + ∫ x in ball 0 t, E x / max ‖x‖ s ^ 2) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c, ∀ y ∈ Icc (-5 : ℝ) 3, ‖deriv Real.smoothTransition y‖ ≤ c :=
    isCompact_Icc.exists_bound_of_continuousOn
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).continuousOn
  have hc₀ : 0 ≤ c₁ := (norm_nonneg _).trans (hc₁ 0 (by norm_num))
  refine ⟨9 * C * (1 + 12 * c₁), by positivity, fun {τ V E s t} hV hτ hd hs hst htV hE hE₀ hn hp =>
    ?_⟩
  have ht : 0 < t := by linarith
  have hu₀ (x : ℂ × ℂ) : 0 ≤ euclid x x := (sq_nonneg _).trans (sq_norm_le_euclid x)
  have hus (x : ℂ × ℂ) : 0 < euclid x x + s ^ 2 := by linarith [hu₀ x, pow_pos hs 2]
  -- the cut-off
  let y : ℂ × ℂ → ℝ := fun x => 3 - 4 / t ^ 2 * euclid x x
  let g : ℂ × ℂ → ℝ := fun x => Real.smoothTransition (y x) * (euclid x x + s ^ 2)⁻¹
  let a : ℂ × ℂ → ℝ := fun x => -(4 / t ^ 2 * deriv Real.smoothTransition (y x) *
    (euclid x x + s ^ 2)⁻¹) - Real.smoothTransition (y x) * ((euclid x x + s ^ 2) ^ 2)⁻¹
  have hy : ContDiff ℝ 1 y := contDiff_const.sub (contDiff_const.mul contDiff_euclid)
  have hg : ContDiff ℝ 1 g := (Real.smoothTransition.contDiff.comp hy).mul
    ((contDiff_euclid.add contDiff_const).inv fun x => (hus x).ne')
  have ha (x v) : fderiv ℝ g x v = 2 * a x * euclid x v := by
    have d := ((contDiff_euclid (n := 1)).differentiable one_ne_zero x).hasFDerivAt
    have h₁ : HasFDerivAt y _ x := (d.const_mul (4 / t ^ 2)).const_sub 3
    have h₂ := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
      (y x)).hasDerivAt.comp_hasFDerivAt x h₁
    have h₃ : fderiv ℝ g x = _ :=
      (h₂.mul ((hasDerivAt_inv (hus x).ne').comp_hasFDerivAt x (d.add_const (s ^ 2)))).fderiv
    rw [h₃]
    simp [fderiv_euclid, a]
    ring
  have hy₀ {x : ℂ × ℂ} (hx : x ∉ ball 0 t) : y x < 0 := by
    have h₁ : t ^ 2 ≤ euclid x x := (pow_le_pow_left₀ ht.le (by simpa using hx) 2).trans
      (sq_norm_le_euclid x)
    have h₂ : 4 ≤ 4 / t ^ 2 * euclid x x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    change 3 - 4 / t ^ 2 * euclid x x < 0
    linarith
  have hg₀ : Function.support g ⊆ closedBall 0 t := fun x hx => by
    by_contra h
    exact hx (by simp [g, Real.smoothTransition.zero_of_nonpos
      (hy₀ fun h' => h (ball_subset_closedBall h')).le])
  have key := integral_radial hV hτ hd hg
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 t) hg₀)
    ((closure_minimal hg₀ isClosed_closedBall).trans htV) ha
  -- the lower bound of the integrand
  have low (x) (hx : x ∈ ball 0 t) :
      (ball 0 s).indicator (fun x => ‖τ x‖ / (9 * C * s ^ 2)) x -
        (E x / max ‖x‖ s ^ 2 + 12 * c₁ / t ^ 2 * ‖τ x‖) ≤
      (g x + a x * euclid x x) * (τ x ![(1, 0), (I, 0)] + τ x ![(0, 1), (0, I)]) -
        a x * τ x ![x, I • x] := by
    set u := euclid x x with hu
    set tr := τ x ![(1, 0), (I, 0)] + τ x ![(0, 1), (0, I)] with htr
    set q := τ x ![x, I • x] with hq
    set φ := Real.smoothTransition (y x) with hφ
    set φ' := deriv Real.smoothTransition (y x) with hφ'
    have e : (g x + a x * u) * tr - a x * q = φ * (s ^ 2 * tr + q) / (u + s ^ 2) ^ 2 -
        4 / t ^ 2 * φ' * ((u * tr - q) / (u + s ^ 2)) := by
      have := (hus x).ne'
      simp only [g, a, ← hu, ← hφ, ← hφ']
      field_simp
      ring
    have hxt : ‖x‖ < t := by simpa using hx
    have hxu : ‖x‖ ^ 2 ≤ u := sq_norm_le_euclid x
    have hb (v w : ℂ × ℂ) : |τ x ![v, w]| ≤ ‖τ x‖ * (‖v‖ * ‖w‖) := by
      simpa using (τ x).le_opNorm ![v, w]
    have h₁ : |φ'| ≤ c₁ := by
      refine hc₁ _ ⟨?_, ?_⟩
      · have : 4 / t ^ 2 * u ≤ 8 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
          nlinarith [euclid_le x, norm_nonneg x]
        change -5 ≤ 3 - 4 / t ^ 2 * u
        linarith
      · have : 0 ≤ 4 / t ^ 2 * u := mul_nonneg (by positivity) (hu₀ x)
        change 3 - 4 / t ^ 2 * u ≤ 3
        linarith
    have h₂ : |(u * tr - q) / (u + s ^ 2)| ≤ 3 * ‖τ x‖ := by
      refine abs_sub_div_le hs (hu₀ x) (norm_nonneg _) ((abs_add_le _ _).trans ?_)
        ((hb x (I • x)).trans ?_)
      · have i₁ := hb (1, 0) (I, 0)
        have i₂ := hb (0, 1) (0, I)
        simp at i₁ i₂
        linarith
      · rw [norm_smul, norm_I, one_mul, ← sq]
        gcongr
    have h₃ := sub_le_mul_div hC hs (hE₀ x hx) hxu (Real.smoothTransition.nonneg (y x))
      (Real.smoothTransition.le_one _) (hn x hx) (hp x hx)
    have h₅ : (ball 0 s).indicator (fun x => ‖τ x‖ / (9 * C * s ^ 2)) x ≤
        φ * (s ^ 2 * (‖τ x‖ / C)) / (u + s ^ 2) ^ 2 := by
      by_cases hxs : x ∈ ball 0 s
      · have hus' : u ≤ 2 * s ^ 2 := (euclid_le x).trans (by
          have : ‖x‖ < s := by simpa using hxs
          gcongr)
        have : φ = 1 := Real.smoothTransition.one_of_one_le (by
          have : 4 / t ^ 2 * u ≤ 2 := by
            rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
            nlinarith
          change 1 ≤ 3 - 4 / t ^ 2 * u
          linarith)
        rw [indicator_of_mem hxs, this, one_mul, div_le_div_iff₀ (by positivity)
          (pow_pos (hus x) 2)]
        have : (u + s ^ 2) ^ 2 ≤ (3 * s ^ 2) ^ 2 := by
          gcongr
          · exact (hus x).le
          · linarith
        calc _ ≤ ‖τ x‖ * (3 * s ^ 2) ^ 2 := by gcongr
          _ = _ := by
            field_simp
            ring
      · rw [indicator_of_notMem hxs]
        have := Real.smoothTransition.nonneg (y x)
        positivity
    have h₄ : 4 / t ^ 2 * φ' * ((u * tr - q) / (u + s ^ 2)) ≤ 12 * c₁ / t ^ 2 * ‖τ x‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / t ^ 2)]
      calc _ ≤ 4 / t ^ 2 * c₁ * (3 * ‖τ x‖) := by gcongr
        _ = _ := by ring
    rw [e]
    linarith
  -- the integrals
  have hi : IntegrableOn (fun x => ‖τ x‖) (ball 0 t) :=
    ((hτ.continuousOn.mono htV).norm.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hi₁ : IntegrableOn ((ball 0 s).indicator fun x => ‖τ x‖ / (9 * C * s ^ 2)) (ball 0 t) :=
    (hi.div_const _).indicator measurableSet_ball
  have hi₂ : IntegrableOn (fun x => E x / max ‖x‖ s ^ 2) (ball 0 t) := integrableOn_div_max hs hE
  have hf₀ (x) (hx : x ∉ ball 0 t) : (g x + a x * euclid x x) *
      (τ x ![(1, 0), (I, 0)] + τ x ![(0, 1), (0, I)]) - a x * τ x ![x, I • x] = 0 := by
    have h₁ := Real.smoothTransition.zero_of_nonpos (hy₀ hx).le
    have h₂ : deriv Real.smoothTransition (y x) = 0 := by
      have : Real.smoothTransition =ᶠ[nhds (y x)] fun _ => 0 :=
        (gt_mem_nhds (hy₀ hx)).mono fun z hz => Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
      rw [this.deriv_eq, deriv_const]
    simp [g, a, h₁, h₂]
  have h := setIntegral_mono_on (hi₁.sub (hi₂.add (hi.const_mul (12 * c₁ / t ^ 2))))
    key.1.integrableOn measurableSet_ball low
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hf₀, key.2,
    integral_sub' hi₁ (hi₂.add (hi.const_mul _)), integral_add' hi₂ (hi.const_mul _),
    integral_const_mul, setIntegral_indicator measurableSet_ball, integral_div,
    inter_eq_right.2 (ball_subset_ball (by linarith))] at h
  set N₁ := ∫ x in ball 0 s, ‖τ x‖
  set N₂ := ∫ x in ball 0 t, ‖τ x‖
  set N₃ := ∫ x in ball 0 t, E x / max ‖x‖ s ^ 2
  have hN₂ : 0 ≤ N₂ / t ^ 2 := div_nonneg (integral_nonneg fun _ => norm_nonneg _) (sq_nonneg t)
  have hN₃ : 0 ≤ N₃ := setIntegral_nonneg measurableSet_ball fun x hx =>
    div_nonneg (hE₀ x hx) (sq_nonneg _)
  have e : N₁ / (9 * C * s ^ 2) = N₁ / s ^ 2 / (9 * C) := by rw [div_div, mul_comm (s ^ 2)]
  have h₁ : N₁ / s ^ 2 / (9 * C) ≤ N₃ + 12 * c₁ * (N₂ / t ^ 2) := by
    rw [← e]
    linarith [h, (by ring : 12 * c₁ * (N₂ / t ^ 2) = 12 * c₁ / t ^ 2 * N₂)]
  rw [div_le_iff₀ (by positivity)] at h₁
  refine h₁.trans ?_
  have h₂ : N₃ + 12 * c₁ * (N₂ / t ^ 2) ≤ (1 + 12 * c₁) * (N₂ / t ^ 2 + N₃) := by
    nlinarith [mul_nonneg hc₀ hN₃]
  calc _ ≤ (1 + 12 * c₁) * (N₂ / t ^ 2 + N₃) * (9 * C) := by gcongr
    _ = _ := by ring

end EmbeddedContact
