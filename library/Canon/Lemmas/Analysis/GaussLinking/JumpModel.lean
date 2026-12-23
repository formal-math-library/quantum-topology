/-
The linear model of the Gauss integrand at a transversal double point: the jump of its integral.
-/
import Canon.Lemmas.Analysis.GaussLinking.JumpError

/-!
# The jump of the Gauss integral across a transversal double point

For linearly independent vectors `A`, `B`, `w` the linear model `u w + σ A - τ B` of the difference
of two curves that pass through each other at `u = 0` has Gauss integrand `u det (A, B, w)` times
the plane kernel (`GaussLinking.gaussIntegrand_model`).  Over the whole `(σ, τ)`-plane its integral
is `2 π sign u sign (det (A, B, w))` for `u ≠ 0` (`GaussLinking.integral_gaussIntegrand_model`), and
the part outside a fixed square is of the order of `u`
(`GaussLinking.exists_integral_planeKernel_compl_le`).  So the integral over the square tends to
`± 2 π sign (det (A, B, w))` as `u → 0` from the right or from the left
(`GaussLinking.tendsto_integral_gaussIntegrand_model_pos`, `_neg`).

Together with the comparison of `Canon/Lemmas/Analysis/GaussLinking/JumpError.lean` this gives the
one-sided limits of the integral of the true Gauss integrand over a small square around a
transversal double point: they differ by `4 π sign (det (A, B, w))`
(`GaussLinking.tendsto_integral_gaussIntegrand_box`).
-/

open MeasureTheory Set Filter Topology

namespace GaussLinking

variable {A B w : ℝ × ℝ × ℝ}

/-! ### The integral of the model over the plane -/

/-- The determinant of the plane `u w + σ A - τ B`. -/
theorem det3_neg_smul (A B w : ℝ × ℝ × ℝ) (u : ℝ) :
    det3 A (-B) (u • w) = -(u * det3 A B w) := by
  simp only [det3, Prod.fst_neg, Prod.snd_neg, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The integral of the linear model of the Gauss integrand over the whole plane is `2 π` times the
signs of `u` and of `det (A, B, w)`. -/
theorem integral_gaussIntegrand_model (hD : det3 A B w ≠ 0) {u : ℝ} (hu : u ≠ 0) :
    ∫ p : ℝ × ℝ, gaussIntegrand A B (u • w + p.1 • A - p.2 • B)
      = 2 * Real.pi * (Real.sign u * Real.sign (det3 A B w)) := by
  have h : det3 A (-B) (u • w) ≠ 0 := by
    rw [det3_neg_smul]
    exact neg_ne_zero.mpr (mul_ne_zero hu hD)
  simp_rw [gaussIntegrand_model]
  rw [integral_const_mul, integral_planeKernel h, det3_neg_smul, abs_neg, abs_mul]
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hD with hD' | hD'
  · rw [Real.sign_of_neg hu', Real.sign_of_neg hD', abs_of_neg hu', abs_of_neg hD']
    field_simp
  · rw [Real.sign_of_neg hu', Real.sign_of_pos hD', abs_of_neg hu', abs_of_pos hD']
    field_simp
  · rw [Real.sign_of_pos hu', Real.sign_of_neg hD', abs_of_pos hu', abs_of_neg hD']
    field_simp
  · rw [Real.sign_of_pos hu', Real.sign_of_pos hD', abs_of_pos hu', abs_of_pos hD']
    field_simp

/-! ### The part outside a square -/

/-- Outside a square the plane kernels of the planes `u w + σ A - τ B` are bounded, uniformly in
`u`, by a multiple of the kernel of the plane `w + σ A - τ B`. -/
theorem planeKernel_model_le (hD : det3 A B w ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : ℝ) (p : ℝ × ℝ), p ∉ Icc (-δ) δ ×ˢ Icc (-δ) δ →
      planeKernel A (-B) (u • w) p ≤ C * planeKernel A (-B) w p := by
  set K : ℝ := max ‖A‖ (max ‖B‖ ‖w‖) + 1 with hK
  have hKA : ‖A‖ ≤ K := (le_max_left _ _).trans (by linarith)
  have hKB : ‖B‖ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (by linarith)
  have hKw : ‖w‖ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (by linarith)
  have hK1 : 1 ≤ K := by
    have : 0 ≤ max ‖A‖ (max ‖B‖ ‖w‖) := (norm_nonneg A).trans (le_max_left _ _)
    linarith
  have hK0 : 0 < K := by linarith
  have hDpos : 0 < |det3 A B w| := abs_pos.mpr hD
  set C₁ : ℝ := 36 * K ^ 3 * (1 + 1 / δ) / |det3 A B w| with hC₁
  have hC₁pos : 0 < C₁ := by positivity
  refine ⟨C₁ ^ 3, by positivity, ?_⟩
  intro u p hp
  have hρ : δ < |p.1| + |p.2| := by
    by_contra hcon
    rw [not_lt] at hcon
    apply hp
    have h1 : |p.1| ≤ δ := le_trans (le_add_of_nonneg_right (abs_nonneg _)) hcon
    have h2 : |p.2| ≤ δ := le_trans (le_add_of_nonneg_left (abs_nonneg _)) hcon
    exact ⟨abs_le.mp h1, abs_le.mp h2⟩
  have hρ0 : 0 < |p.1| + |p.2| := hδ.trans hρ
  set Lu : ℝ × ℝ × ℝ := u • w + p.1 • A - p.2 • B with hLu
  set L1 : ℝ × ℝ × ℝ := (1 : ℝ) • w + p.1 • A - p.2 • B with hL1
  have eu : u • w + p.1 • A + p.2 • -B = Lu := by
    rw [hLu, smul_neg, sub_eq_add_neg]
  have e1 : w + p.1 • A + p.2 • -B = L1 := by
    rw [hL1, one_smul, smul_neg, sub_eq_add_neg]
  have hlow : ∀ v : ℝ,
      |det3 A B w| * (|p.1| + |p.2|) ≤ 18 * K ^ 2 * ‖v • w + p.1 • A - p.2 • B‖ := by
    intro v
    have h := det3_mul_le_norm_plane hKA hKB hKw v p.1 p.2
    nlinarith [abs_nonneg v]
  have hLu_pos : 0 < ‖Lu‖ := by
    have h := hlow u
    have : 0 < |det3 A B w| * (|p.1| + |p.2|) := mul_pos hDpos hρ0
    by_contra hcon
    have h0 : ‖Lu‖ = 0 := le_antisymm (not_lt.mp hcon) (norm_nonneg _)
    rw [← hLu, h0] at h
    linarith
  have hL1_pos : 0 < ‖L1‖ := by
    have h := hlow 1
    have : 0 < |det3 A B w| * (|p.1| + |p.2|) := mul_pos hDpos hρ0
    by_contra hcon
    have h0 : ‖L1‖ = 0 := le_antisymm (not_lt.mp hcon) (norm_nonneg _)
    rw [← hL1, h0] at h
    linarith
  have hL1_le : ‖L1‖ ≤ K * (1 + |p.1| + |p.2|) := by
    calc ‖L1‖ ≤ ‖(1 : ℝ) • w‖ + ‖p.1 • A‖ + ‖p.2 • B‖ := by
          simp only [hL1]
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ = ‖w‖ + |p.1| * ‖A‖ + |p.2| * ‖B‖ := by simp [norm_smul]
      _ ≤ K + |p.1| * K + |p.2| * K := by gcongr
      _ = K * (1 + |p.1| + |p.2|) := by ring
  have hone : 1 + |p.1| + |p.2| ≤ (1 + 1 / δ) * (|p.1| + |p.2|) := by
    have : 1 ≤ (|p.1| + |p.2|) / δ := by
      rw [le_div_iff₀ hδ]
      linarith
    have e : (1 + 1 / δ) * (|p.1| + |p.2|) = (|p.1| + |p.2|) + (|p.1| + |p.2|) / δ := by ring
    linarith
  set x : ℝ := Real.sqrt (dot3 L1 L1) with hx
  set y : ℝ := Real.sqrt (dot3 Lu Lu) with hy
  have hxpos : 0 < x := hL1_pos.trans_le (norm_le_sqrt_dot3 L1)
  have hypos : 0 < y := hLu_pos.trans_le (norm_le_sqrt_dot3 Lu)
  have hxy : x ≤ C₁ * y := by
    have h1 : x ≤ 2 * ‖L1‖ := sqrt_dot3_le L1
    have h2 : ‖L1‖ ≤ K * ((1 + 1 / δ) * (|p.1| + |p.2|)) :=
      hL1_le.trans (mul_le_mul_of_nonneg_left hone hK0.le)
    have h3 : |det3 A B w| * (|p.1| + |p.2|) ≤ 18 * K ^ 2 * y :=
      (hlow u).trans (mul_le_mul_of_nonneg_left (norm_le_sqrt_dot3 Lu) (by positivity))
    have h4 : 2 * (K * ((1 + 1 / δ) * (|p.1| + |p.2|)))
        = C₁ * (|det3 A B w| * (|p.1| + |p.2|) / (18 * K ^ 2)) := by
      rw [hC₁]
      field_simp
      ring
    have h5 : |det3 A B w| * (|p.1| + |p.2|) / (18 * K ^ 2) ≤ y := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc x ≤ 2 * (K * ((1 + 1 / δ) * (|p.1| + |p.2|))) := by linarith
      _ = C₁ * (|det3 A B w| * (|p.1| + |p.2|) / (18 * K ^ 2)) := h4
      _ ≤ C₁ * y := mul_le_mul_of_nonneg_left h5 hC₁pos.le
  have hcube : x ^ 3 ≤ C₁ ^ 3 * y ^ 3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hxpos.le hxy 3
  unfold planeKernel
  rw [eu, e1]
  rw [← hx, ← hy, one_div, one_div, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hxpos 3),
    inv_mul_le_iff₀ (pow_pos hypos 3)]
  linarith

/-- The integrals of the plane kernels of the planes `u w + σ A - τ B` over the complement of a
square are bounded uniformly in `u`. -/
theorem exists_integral_planeKernel_compl_le (hD : det3 A B w ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ u : ℝ,
      |∫ p in (Icc (-δ) δ ×ˢ Icc (-δ) δ)ᶜ, planeKernel A (-B) (u • w) p| ≤ T := by
  obtain ⟨C, hC, hle⟩ := planeKernel_model_le hD hδ
  have h1 : det3 A (-B) w ≠ 0 := by
    have := det3_neg_smul A B w 1
    rw [one_smul, one_mul] at this
    rw [this]
    exact neg_ne_zero.mpr hD
  have hint := integrable_planeKernel h1
  have hmeas : MeasurableSet (Icc (-δ) δ ×ˢ Icc (-δ) δ : Set (ℝ × ℝ))ᶜ :=
    (measurableSet_Icc.prod measurableSet_Icc).compl
  refine ⟨C * ∫ p, planeKernel A (-B) w p, fun u => ?_⟩
  rw [abs_of_nonneg (integral_nonneg fun p => planeKernel_nonneg _ _ _ p)]
  calc ∫ p in (Icc (-δ) δ ×ˢ Icc (-δ) δ)ᶜ, planeKernel A (-B) (u • w) p
      ≤ ∫ p in (Icc (-δ) δ ×ˢ Icc (-δ) δ)ᶜ, C * planeKernel A (-B) w p := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun p => planeKernel_nonneg _ _ _ p)
          (hint.const_mul C).integrableOn ?_
        filter_upwards [ae_restrict_mem hmeas] with p hp
        exact hle u p hp
    _ = C * ∫ p in (Icc (-δ) δ ×ˢ Icc (-δ) δ)ᶜ, planeKernel A (-B) w p := integral_const_mul _ _
    _ ≤ C * ∫ p, planeKernel A (-B) w p :=
        mul_le_mul_of_nonneg_left (setIntegral_le_integral hint
          (Eventually.of_forall fun p => planeKernel_nonneg _ _ _ p)) hC

/-! ### The limits of the model -/

/-- The integral of the linear model over a square, minus `2 π sign u sign (det (A, B, w))`, tends
to zero as `u → 0`, `u ≠ 0`. -/
theorem tendsto_integral_gaussIntegrand_model (hD : det3 A B w ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u : ℝ =>
        (∫ p in Icc (-δ) δ ×ˢ Icc (-δ) δ, gaussIntegrand A B (u • w + p.1 • A - p.2 • B))
          - 2 * Real.pi * (Real.sign u * Real.sign (det3 A B w)))
      (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨T, hT⟩ := exists_integral_planeKernel_compl_le hD hδ
  have hmeas : MeasurableSet (Icc (-δ) δ ×ˢ Icc (-δ) δ : Set (ℝ × ℝ)) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hlim : Tendsto (fun u : ℝ => |u| * (|det3 A B w| * T)) (𝓝[≠] 0) (𝓝 0) := by
    have hc : Continuous fun u : ℝ => |u| * (|det3 A B w| * T) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [abs_zero, zero_mul] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu0 : u ≠ 0 := hu
  have h : det3 A (-B) (u • w) ≠ 0 := by
    rw [det3_neg_smul]
    exact neg_ne_zero.mpr (mul_ne_zero hu0 hD)
  have hint : Integrable fun p : ℝ × ℝ => gaussIntegrand A B (u • w + p.1 • A - p.2 • B) := by
    simp_rw [gaussIntegrand_model]
    exact (integrable_planeKernel h).const_mul _
  have hsplit := integral_add_compl hmeas hint
  rw [integral_gaussIntegrand_model hD hu0] at hsplit
  have hval : (∫ p in Icc (-δ) δ ×ˢ Icc (-δ) δ, gaussIntegrand A B (u • w + p.1 • A - p.2 • B))
      - 2 * Real.pi * (Real.sign u * Real.sign (det3 A B w))
      = -(u * det3 A B w * ∫ p in (Icc (-δ) δ ×ˢ Icc (-δ) δ)ᶜ, planeKernel A (-B) (u • w) p) := by
    rw [← integral_const_mul]
    simp_rw [← gaussIntegrand_model]
    linarith
  rw [hval, norm_neg, Real.norm_eq_abs, abs_mul, abs_mul]
  calc |u| * |det3 A B w| * |∫ p in (Icc (-δ) δ ×ˢ Icc (-δ) δ)ᶜ, planeKernel A (-B) (u • w) p|
      ≤ |u| * |det3 A B w| * T := mul_le_mul_of_nonneg_left (hT u) (by positivity)
    _ = |u| * (|det3 A B w| * T) := by ring

/-- As `u → 0` from the right, the integral of the linear model over a square tends to
`2 π sign (det (A, B, w))`. -/
theorem tendsto_integral_gaussIntegrand_model_pos (hD : det3 A B w ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u : ℝ =>
        ∫ p in Icc (-δ) δ ×ˢ Icc (-δ) δ, gaussIntegrand A B (u • w + p.1 • A - p.2 • B))
      (𝓝[>] 0) (𝓝 (2 * Real.pi * Real.sign (det3 A B w))) := by
  have h := (tendsto_integral_gaussIntegrand_model hD hδ).mono_left
    (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')
  have h2 := h.add_const (2 * Real.pi * Real.sign (det3 A B w))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Real.sign_of_pos hu]
  ring

/-- As `u → 0` from the left, the integral of the linear model over a square tends to
`-2 π sign (det (A, B, w))`. -/
theorem tendsto_integral_gaussIntegrand_model_neg (hD : det3 A B w ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun u : ℝ =>
        ∫ p in Icc (-δ) δ ×ˢ Icc (-δ) δ, gaussIntegrand A B (u • w + p.1 • A - p.2 • B))
      (𝓝[<] 0) (𝓝 (-(2 * Real.pi * Real.sign (det3 A B w)))) := by
  have h := (tendsto_integral_gaussIntegrand_model hD hδ).mono_left
    (nhdsWithin_mono 0 fun x (hx : x < 0) => hx.ne)
  have h2 := h.add_const (-(2 * Real.pi * Real.sign (det3 A B w)))
  rw [zero_add] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [Real.sign_of_neg hu]
  ring

/-! ### The jump of the Gauss integral over a small square -/

variable {α β : ℝ → ℝ → ℝ × ℝ × ℝ} {r : ℝ → ℝ → ℝ → ℝ × ℝ × ℝ} {K δ : ℝ}

/-- **The jump of the Gauss integral across a transversal double point, on a small square.**
Let `r (u, σ, τ)` agree to second order at the origin with the linear map `u w + σ A - τ B`, where
`A`, `B`, `w` are linearly independent, and let `α (u, σ)`, `β (u, τ)` agree to first order with
`A`, `B`, all three functions being continuous.  Then on every small enough square
`|σ|, |τ| ≤ δ'` the integral of the Gauss integrand of `(α u, β u, r u)` has one-sided limits as
`u → 0`: the integral at `u = 0` plus `2 π sign (det (A, B, w))` from the right, and minus the same
from the left.  So the integral jumps by `4 π sign (det (A, B, w))`. -/
theorem tendsto_integral_gaussIntegrand_box (hD : det3 A B w ≠ 0) (hδ : 0 < δ)
    (hαc : Continuous fun q : ℝ × ℝ => α q.1 q.2) (hβc : Continuous fun q : ℝ × ℝ => β q.1 q.2)
    (hrc : Continuous fun q : ℝ × ℝ × ℝ => r q.1 q.2.1 q.2.2)
    (hα : ∀ u σ, |u| ≤ δ → |σ| ≤ δ → ‖α u σ - A‖ ≤ K * (|u| + |σ|))
    (hβ : ∀ u τ, |u| ≤ δ → |τ| ≤ δ → ‖β u τ - B‖ ≤ K * (|u| + |τ|))
    (hr : ∀ u σ τ, |u| ≤ δ → |σ| ≤ δ → |τ| ≤ δ →
      ‖r u σ τ - (u • w + σ • A - τ • B)‖ ≤ K * (|u| + |σ| + |τ|) ^ 2) :
    ∃ η > 0, η ≤ δ ∧ ∀ δ', 0 < δ' → δ' ≤ η →
      Tendsto (fun u : ℝ => ∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
          gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2))
        (𝓝[>] 0)
        (𝓝 ((∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
            gaussIntegrand (α 0 p.1) (β 0 p.2) (r 0 p.1 p.2))
          + 2 * Real.pi * Real.sign (det3 A B w))) ∧
      Tendsto (fun u : ℝ => ∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
          gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2))
        (𝓝[<] 0)
        (𝓝 ((∫ p in Icc (-δ') δ' ×ˢ Icc (-δ') δ',
            gaussIntegrand (α 0 p.1) (β 0 p.2) (r 0 p.1 p.2))
          - 2 * Real.pi * Real.sign (det3 A B w))) := by
  obtain ⟨η₁, hη₁, hη₁δ, hT⟩ :=
    tendsto_integral_gaussIntegrand_sub_model hD hδ hαc hβc hrc hα hβ hr
  obtain ⟨η₂, hη₂, c, hc, C, -, -, hest⟩ := exists_bound_gaussIntegrand_sub_model hD hδ hα hβ hr
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, (min_le_left _ _).trans hη₁δ, fun δ' hδ' hδ'η => ?_⟩
  have hδ'1 : δ' ≤ η₁ := hδ'η.trans (min_le_left _ _)
  have hδ'2 : δ' ≤ η₂ := hδ'η.trans (min_le_right _ _)
  set Q : Set (ℝ × ℝ) := Icc (-δ') δ' ×ˢ Icc (-δ') δ' with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  -- for small `u ≠ 0` both integrands are continuous on the square
  have hsplit : ∀ᶠ u in 𝓝[≠] (0 : ℝ),
      ∫ p in Q, gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2)
        = (∫ p in Q, (gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2)
            - gaussIntegrand A B (u • w + p.1 • A - p.2 • B)))
          + ∫ p in Q, gaussIntegrand A B (u • w + p.1 • A - p.2 • B) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hη₂)] with u hu0 hu
    have hu0' : u ≠ 0 := hu0
    have hu' : |u| ≤ η₂ := by
      have : |u| < η₂ := by simpa [Real.dist_eq] using hu
      exact this.le
    have hne : ∀ p ∈ Q, r u p.1 p.2 ≠ 0 ∧ u • w + p.1 • A - p.2 • B ≠ 0 := by
      intro p hp
      obtain ⟨hp1, hp2⟩ := hp
      have hσ : |p.1| ≤ η₂ := (abs_le.mpr ⟨hp1.1, hp1.2⟩).trans hδ'2
      have hτ : |p.2| ≤ η₂ := (abs_le.mpr ⟨hp2.1, hp2.2⟩).trans hδ'2
      have hρ : 0 < |u| + |p.1| + |p.2| := by
        have := abs_pos.mpr hu0'
        positivity
      obtain ⟨h1, h2, -⟩ := hest u p.1 p.2 hu' hσ hτ hρ
      have hcρ := mul_pos hc hρ
      constructor
      · intro h0
        rw [h0, norm_zero] at h1
        linarith
      · intro h0
        rw [h0, norm_zero] at h2
        linarith
    have hi1 : IntegrableOn
        (fun p : ℝ × ℝ => gaussIntegrand (α u p.1) (β u p.2) (r u p.1 p.2)) Q := by
      refine ContinuousOn.integrableOn_compact hQc fun p hp => ContinuousAt.continuousWithinAt ?_
      refine continuousAt_gaussIntegrand_comp ?_ ?_ ?_ (hne p hp).1
      · exact (hαc.comp (continuous_const.prodMk continuous_fst)).continuousAt
      · exact (hβc.comp (continuous_const.prodMk continuous_snd)).continuousAt
      · exact (hrc.comp
          (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))).continuousAt
    have hi2 : IntegrableOn
        (fun p : ℝ × ℝ => gaussIntegrand A B (u • w + p.1 • A - p.2 • B)) Q := by
      refine ContinuousOn.integrableOn_compact hQc fun p hp => ContinuousAt.continuousWithinAt ?_
      refine continuousAt_gaussIntegrand_comp continuousAt_const continuousAt_const ?_ (hne p hp).2
      exact (by fun_prop : Continuous fun p : ℝ × ℝ => u • w + p.1 • A - p.2 • B).continuousAt
    rw [integral_sub hi1 hi2]
    ring
  constructor
  · have h1 := (hT δ' hδ' hδ'1).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h2 := tendsto_integral_gaussIntegrand_model_pos (A := A) (B := B) (w := w) hD hδ'
    refine (h1.add h2).congr' ?_
    filter_upwards [hsplit.filter_mono (nhdsWithin_mono 0 fun x (hx : 0 < x) => hx.ne')] with u hu
    exact hu.symm
  · have h1 := (hT δ' hδ' hδ'1).mono_left (nhdsWithin_le_nhds (s := Iio 0))
    have h2 := tendsto_integral_gaussIntegrand_model_neg (A := A) (B := B) (w := w) hD hδ'
    rw [sub_eq_add_neg]
    refine (h1.add h2).congr' ?_
    filter_upwards [hsplit.filter_mono (nhdsWithin_mono 0 fun x (hx : x < 0) => hx.ne)] with u hu
    exact hu.symm

end GaussLinking
