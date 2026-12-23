/-
The second order of a solution along a path of frames and gradients.
-/
import Canon.InstantonFloer.Closed.Proofs.Trajectory.ContinuationVelocity

/-!
# The second order along a path of frames and gradients

A solution with bounded velocity and one slice bounded in second order is bounded in the supremum.
Near that slice, with a cut-off that decreases away from it, the gradient in first order costs
only a small multiple of the second order of `W` on a short interval, so the interior estimate
gains the second order there; a chain of short intervals reaches the whole interval.

* `FarTopology.InstantonClosed.exists_formJet_growth_short`: growth over a short time.
* `FarTopology.InstantonClosed.exists_bound_two_window`: the second order on a short interval.
* `FarTopology.InstantonClosed.exists_continuation_bound_two`: on the interval.
-/

open Set Filter Topology Module MeasureTheory InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

/-- A cut-off at `0` that decreases away from it. -/
theorem exists_decreasing_cutoff {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ (χ : ℝ → ℝ) (C : ℝ),
    ContDiff ℝ ∞ χ ∧ (∀ u, 0 ≤ χ u ∧ χ u ≤ 1 ∧ |deriv χ u| ≤ C) ∧
      (∀ u v, |u| ≤ |v| → χ v ≤ χ u) ∧ (∀ u, |u| ≤ ℓ / 2 → χ u = 1) ∧
        ∀ u, ℓ ≤ |u| → χ u = 0 ∧ deriv χ u = 0 := by
  set ρ : ℝ → ℝ := fun u => 4 / 3 * (1 - (u / ℓ) ^ 2)
  have hρ : ContDiff ℝ ∞ ρ :=
    (contDiff_const.sub ((contDiff_id.div_const ℓ).pow 2)).const_smul (4 / 3 : ℝ)
  set χ := fun u => Real.smoothTransition (ρ u)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp hρ
  have hzero : ∀ u, ℓ ≤ |u| → χ u = 0 := fun u hu =>
    Real.smoothTransition.zero_of_nonpos (by
      have h : 1 ≤ |u / ℓ| := by rwa [abs_div, abs_of_pos hℓ, one_le_div hℓ]
      show 4 / 3 * (1 - (u / ℓ) ^ 2) ≤ 0
      nlinarith [sq_abs (u / ℓ)])
  have hd0 : ∀ u, ℓ ≤ |u| → deriv χ u = 0 := fun u hu =>
    IsLocalMin.deriv_eq_zero (Eventually.of_forall fun v => by
      rw [hzero u hu]; exact Real.smoothTransition.nonneg _)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -ℓ) (b := ℓ)).exists_bound_of_continuousOn
    ((hχ.continuous_deriv (by simp)).continuousOn)
  refine ⟨χ, max C 0, hχ, fun u => ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _, ?_⟩, fun u v huv => ?_, fun u hu => ?_,
    fun u hu => ⟨hzero u hu, hd0 u hu⟩⟩
  · rcases le_or_gt ℓ |u| with h | h
    · rw [hd0 u h, abs_zero]; exact le_max_right _ _
    · exact ((hC u (abs_le.1 h.le)).trans (le_max_left _ _))
  · refine Real.smoothTransition.monotone ?_
    have h : |u / ℓ| ≤ |v / ℓ| := by
      rw [abs_div, abs_div]; exact div_le_div_of_nonneg_right huv (abs_nonneg ℓ)
    have := sq_le_sq.2 h
    simp only [ρ]
    linarith
  · refine Real.smoothTransition.one_of_one_le ?_
    have h : |u / ℓ| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ]; linarith
    simp only [ρ]
    nlinarith [sq_abs (u / ℓ), abs_nonneg (u / ℓ)]

/-- The integral of a function that vanishes outside a middle interval. -/
theorem integral_eq_of_eq_zero_outside {f : ℝ → ℝ} (hf : Continuous f) {a p q b : ℝ} (hap : a ≤ p)
    (hqb : q ≤ b) (h : ∀ t, t ≤ p ∨ q ≤ t → f t = 0) :
    ∫ t in a..b, f t = ∫ t in p..q, f t := by
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable a p)
      (hf.intervalIntegrable p b),
    ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable p q)
      (hf.intervalIntegrable q b),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := a) (b := p) fun t ht => h t
      (.inl ((uIcc_of_le hap ▸ ht : t ∈ Icc a p).2)),
    intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (a := q) (b := b) fun t ht => h t
      (.inr ((uIcc_of_le hqb ▸ ht : t ∈ Icc q b).1))]
  simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

omit [T2Space M] [CompactSpace M] in
/-- The jet norms of a multiple of a form. -/
theorem formJet_smul_eq (k : ℕ) (c : ℝ) {b : Form M}
    (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a)) :
    formJet e k (c • b) = |c| * formJet e k b := by
  rw [formJet, formJet, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => jetNorm_const_smul c k (hb a) e.isFrame

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The coderivative and the rotation of the frame are homogeneous. -/
theorem covAdjoint_starCovCurl_zero_smul (c : ℝ) {b : Form M} (hb : IsConnection b) :
    covAdjoint e 0 (c • b) = c • covAdjoint e 0 b ∧
      starCovCurl e 0 (c • b) = c • starCovCurl e 0 b := by
  have h := extendedHessian_smul e 0 (u := ((0 : M → ℍ[ℝ]), b))
    ⟨contMDiff_const, fun _ => by simp, hb⟩ c
  rw [Prod.smul_mk, smul_zero] at h
  have h2 := congrArg Prod.snd h
  rw [Prod.smul_snd, snd_extendedHessian_zero, snd_extendedHessian_zero] at h2
  exact ⟨congrArg Prod.fst h, h2⟩

/-- **Growth over a short time**: the square of the jet norms gains the length times the integral
of the square of those of the velocity. -/
theorem exists_formJet_growth_short (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ → Form M,
    IsSmoothPath w → ∀ κ s t : ℝ, 0 < κ → |t - s| ≤ κ →
      formJet e k (w t) ^ 2 ≤ C *
        (formJet e k (w s) ^ 2 + κ * |∫ r in s..t, formJet e k (formVelocity w r) ^ 2|) := by
  obtain ⟨C, hC0, hC⟩ := exists_formJet_growth (e := e) k 1
  refine ⟨C, hC0, fun w hw κ s t hκ hst => ?_⟩
  set u : ℝ → Form M := fun r => w (κ * r + s)
  have hu : IsSmoothPath u := fun a => (hw a).comp
    ((((contDiff_const.mul contDiff_id).add contDiff_const).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hv : ∀ r, formVelocity u r = κ • formVelocity w (κ * r + s) := fun r => by
    funext a x
    refine Eq.trans ?_ ((((hasDerivAt_formVelocity hw (κ * r + s) a x).scomp r
      (((hasDerivAt_id' r).const_mul κ).add_const s)).deriv).trans (by simp))
    rfl
  have h := hC u hu 0 ((t - s) / κ) (by
    rwa [sub_zero, abs_div, abs_of_pos hκ, div_le_one hκ])
  have hint : ∫ r in (0 : ℝ)..(t - s) / κ, formJet e k (formVelocity u r) ^ 2 =
      κ * ∫ r in s..t, formJet e k (formVelocity w r) ^ 2 := by
    simp only [hv, formJet_smul_eq k κ
      (fun a => contMDiff_slice (isSmoothPath_formVelocity hw a) _), mul_pow, sq_abs]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (fun r => formJet e k (formVelocity w r) ^ 2) hκ.ne' s,
      mul_zero, zero_add, mul_div_cancel₀ _ hκ.ne', sub_add_cancel, smul_eq_mul]
    field_simp
  rw [hint, abs_mul, abs_of_pos hκ] at h
  simpa [u, mul_div_cancel₀ _ hκ.ne'] using h

/-- A root of a product under a factor at most one. -/
theorem mul_sqrt_le_add {ψ T x : ℝ} (hψ : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hT : 0 ≤ T) (hx : 0 ≤ x) :
    ψ * √(T * x) ≤ T + ψ * x := by
  have h : √(T * x) ≤ T + x := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  nlinarith [mul_le_mul_of_nonneg_left h hψ]

/-- The square of the term of the derivative of the gradient under a factor at most one. -/
theorem sq_mul_one_add_sqrt_le {ψ T b p q : ℝ} (hψ : 0 ≤ ψ) (hψ1 : ψ ≤ 1) (hT : 0 ≤ T)
    (hb : 0 ≤ b) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (ψ * ((1 + √(T * b)) * √(p * q))) ^ 2 ≤ 2 * (1 + T) * (1 + ψ * b) * p * (ψ * q) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hp hq)]
  have h1 : ψ * (1 + √(T * b)) ^ 2 ≤ 2 * (1 + T) * (1 + ψ * b) := by
    nlinarith [Real.sq_sqrt (mul_nonneg hT hb), sq_nonneg (1 - √(T * b)),
      mul_nonneg hT (mul_nonneg hψ hb), mul_nonneg hψ hb]
  calc ψ ^ 2 * ((1 + √(T * b)) ^ 2 * (p * q)) = ψ * (1 + √(T * b)) ^ 2 * p * (ψ * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hp) (mul_nonneg hψ hq)

/-- A product of a factor up to the square of a bound and two numbers, split. -/
theorem mul_mul_le_split {c y Y z u η : ℝ} (hc : 0 ≤ c) (hyY : y ^ 2 ≤ Y)
    (hη : 0 < η) : c * (1 + y) * u * z ≤ c * (η * z ^ 2) + c * (1 + Y) * u ^ 2 / (2 * η) := by
  rw [← sub_nonneg]
  have h : c * (η * z ^ 2) + c * (1 + Y) * u ^ 2 / (2 * η) - c * (1 + y) * u * z =
      c / (4 * η) * ((2 * η * z - (1 + y) * u) ^ 2 +
        (2 * (1 + Y) - (1 + y) ^ 2) * u ^ 2) := by field_simp; ring
  rw [h]
  have : (1 + y) ^ 2 ≤ 2 * (1 + Y) := by nlinarith [sq_nonneg (1 - y)]
  exact mul_nonneg (div_nonneg hc (by positivity))
    (add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _)))

/-- The square of a sum of four numbers. -/
theorem add_four_sq_le (p q u v : ℝ) :
    (p + q + u + v) ^ 2 ≤ 4 * (p ^ 2 + q ^ 2 + u ^ 2 + v ^ 2) := by
  linarith [sq_nonneg (p - q), sq_nonneg (p - u), sq_nonneg (p - v), sq_nonneg (q - u),
    sq_nonneg (q - v), sq_nonneg (u - v)]

/-- The square of a multiple of a sum under a factor at most one. -/
theorem sq_mul_linear_le {ψ c p q : ℝ} (hψ : 0 ≤ ψ) (hψ1 : ψ ≤ 1) :
    (ψ * (c * (p + q))) ^ 2 ≤ c ^ 2 * 2 * p ^ 2 + c ^ 2 * 2 * q ^ 2 := by
  rw [mul_pow]
  refine (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hψ hψ1)).trans ?_
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_left (add_sq_le (a := p) (b := q)) (sq_nonneg c)]

/-- The terms of the weighted defect, collected. -/
theorem weighted_terms_le {u v g j z y d m η Y q₀ q₁ t k a : ℝ} (hY : y ^ 2 ≤ Y)
    (hu : u ≤ 3 ^ 2 * 2 * (q₀ * j) ^ 2 + 3 ^ 2 * 2 * q₁ ^ 2)
    (hv : v ≤ 4 * ((m * j) ^ 2 + (6 ^ 2 * 2 * (q₀ * j) ^ 2 + 6 ^ 2 * 2 * q₁ ^ 2) +
      (2 * t ^ 2 + 2 * k ^ 2 * y ^ 2) + d ^ 2))
    (hd : 4 * d ^ 2 ≤ a * η * z + a * (1 + Y) / (2 * η) * j ^ 2) (hg : g ≤ j ^ 2) :
    u + v + g ≤ (4 * m ^ 2 + ((3 * q₀) ^ 2 * 2 + 4 * (6 * q₀) ^ 2 * 2 + 1) +
        a * (1 + Y) / (2 * η)) * j ^ 2 +
      (((3 * q₁) ^ 2 * 2 + 4 * (6 * q₁) ^ 2 * 2 + 4 * (2 * t ^ 2 + 2 * k ^ 2)) * (1 + Y) +
        a * η * z) := by
  have hY0 : 0 ≤ Y := (sq_nonneg y).trans hY
  linarith [mul_le_mul_of_nonneg_left hY (sq_nonneg k), mul_nonneg (sq_nonneg q₁) hY0,
    mul_nonneg (sq_nonneg t) hY0, sq_nonneg k]

variable {F : ℝ → ℝ → OrientedFrame o}
  (hF : ∀ a b, ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
    fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
  {J : Set ℝ} (hJ : IsCompact J) {R : ℝ} (hR : 0 ≤ R)
  (hFR : ∀ s ∈ J, ∀ t, F s t = F s (max (-R) (min R t))) (K : ℕ → ℝ)

include hF hJ hR hFR

omit [T2Space M] in
/-- The velocity is bounded by `W` in every order. -/
theorem exists_formJet_velocity_le_unmoved (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ J, ∀ B : ℝ → Form M,
    IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ t,
      formJet e k (formVelocity B t) ≤ C * formJet e k (unmovedVelocity e (F σ) B t) := by
  obtain ⟨C, hC0, hC⟩ := exists_formJet_unmoved_le hF hJ hR hFR k
  refine ⟨C, hC0, fun σ hσ B hB hB' t => ?_⟩
  rw [← matForm_unmovedVelocity e (F σ) B t]
  exact (hC σ hσ t _ ((isSmoothPath_unmovedVelocity (isSmoothFramePath_member hF σ) hB hB').2 t)).1

/-- **The weighted growth of the connection** about a time, for a weight that decreases away from
it and vanishes outside a short interval. -/
theorem exists_weighted_growth_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ J, ∀ B : ℝ → Form M, IsSmoothPath B →
    (∀ t, IsConnection (B t)) → ∀ (c ℓ : ℝ) (ψ : ℝ → ℝ), 0 < ℓ → ContDiff ℝ ∞ ψ →
      (∀ r, 0 ≤ ψ r ∧ ψ r ≤ 1) → (∀ r s, |s - c| ≤ |r - c| → ψ r ≤ ψ s) →
      (∀ r, ℓ ≤ |r - c| → ψ r = 0) → ∀ r,
        (ψ r * formJet e 2 (B r)) ^ 2 ≤ C * (formJet e 2 (B c) ^ 2 +
          ℓ * ∫ s in (c - ℓ)..(c + ℓ), formJet e 2 (ψ s • unmovedVelocity e (F σ) B s) ^ 2) := by
  obtain ⟨Y, hY0, hY⟩ := exists_formJet_growth_short (e := e) 2
  obtain ⟨c₂, hc₂0, hc₂⟩ := exists_formJet_velocity_le_unmoved hF hJ hR hFR 2
  refine ⟨Y * (1 + c₂ ^ 2), by positivity, fun σ hσ B hB hB' c ℓ ψ hℓ hψ hψb hψmono hψzero r => ?_⟩
  obtain ⟨hW, hW'⟩ := isSmoothPath_unmovedVelocity (isSmoothFramePath_member hF σ) hB hB'
  set W := unmovedVelocity e (F σ) B
  have hu : IsSmoothPath fun s => ψ s • W s := fun i =>
    ((hψ.contMDiff.comp contMDiff_fst).smul (hW i) :)
  have hz : Continuous fun s => formJet e 2 (ψ s • W s) ^ 2 := (continuous_formJet hu 2).pow 2
  have hX0 : 0 ≤ ∫ s in (c - ℓ)..(c + ℓ), formJet e 2 (ψ s • W s) ^ 2 :=
    intervalIntegral.integral_nonneg (by linarith) fun s _ => sq_nonneg _
  set X := ∫ s in (c - ℓ)..(c + ℓ), formJet e 2 (ψ s • W s) ^ 2
  rcases le_or_gt ℓ |r - c| with h | h
  · rw [hψzero r h, zero_mul, zero_pow two_ne_zero]
    exact mul_nonneg (by positivity) (add_nonneg (sq_nonneg _) (mul_nonneg hℓ.le hX0))
  obtain ⟨hl, hr⟩ := abs_le.1 h.le
  have hrI : r ∈ Icc (c - ℓ) (c + ℓ) := ⟨by linarith, by linarith⟩
  have hcI : c ∈ Icc (c - ℓ) (c + ℓ) := ⟨by linarith, by linarith⟩
  have hv : Continuous fun s => formJet e 2 (formVelocity B s) ^ 2 :=
    (continuous_formJet (isSmoothPath_formVelocity hB) 2).pow 2
  have hint : ψ r ^ 2 * |∫ s in c..r, formJet e 2 (formVelocity B s) ^ 2| ≤ c₂ ^ 2 * X := by
    rw [← abs_of_nonneg (sq_nonneg (ψ r)), ← abs_mul, ← intervalIntegral.integral_const_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (abs_integral_le_of_mem_Icc hz (fun s => sq_nonneg _) hcI hrI) (sq_nonneg c₂))
    rw [← abs_of_nonneg (sq_nonneg c₂), ← abs_mul, ← intervalIntegral.integral_const_mul,
      ← Real.norm_eq_abs, intervalIntegral.norm_intervalIntegral_eq, ← Real.norm_eq_abs,
      intervalIntegral.norm_intervalIntegral_eq,
      Real.norm_of_nonneg (integral_nonneg fun s => by positivity),
      Real.norm_of_nonneg (integral_nonneg fun s => by positivity)]
    refine setIntegral_mono_on (hv.const_mul _).integrableOn_uIoc
      (hz.const_mul _).integrableOn_uIoc measurableSet_uIoc fun s hs => ?_
    rw [formJet_smul_eq 2 _ fun i => (hW' s i).1, abs_of_nonneg (hψb s).1, ← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (mul_nonneg (hψb r).1 (formJet_nonneg _ _))
      ((mul_le_mul (hψmono r s (abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hs)))
        (hc₂ σ hσ B hB hB' s) (formJet_nonneg _ _) (hψb s).1).trans_eq (by ring)) 2
  have h1 : ψ r ^ 2 * formJet e 2 (B c) ^ 2 ≤ formJet e 2 (B c) ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (hψb r).1 (hψb r).2)
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (hY B hB ℓ c r hℓ h.le) (sq_nonneg _)).trans ?_
  have e1 := mul_le_mul_of_nonneg_left hint (mul_nonneg hY0 hℓ.le)
  have e2 := mul_le_mul_of_nonneg_left h1 hY0
  nlinarith [mul_nonneg (mul_nonneg hY0 hℓ.le) hX0,
    mul_nonneg (mul_nonneg hY0 (sq_nonneg c₂)) (sq_nonneg (formJet e 2 (B c)))]

/-- **The integrand at a time**: with a weight, the coderivative and the defect of `W` in first
order cost a small multiple of the weighted second order of `W`, the rest being bounded by the
first order and the weighted second order of the connection. -/
theorem exists_weighted_defect_le (V S₀ T : ℝ) (hV : 0 ≤ V) (hS₀ : 0 ≤ S₀) (hT : 0 ≤ T) :
    ∃ A₁ A₂ A₃ : ℝ, 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧ ∀ σ ∈ J, ∀ G G' D, IsGaugeGradientPath e G G' D K →
      ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a < b →
      (∀ t ∈ Icc a b,
        formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
      ∀ r ∈ Icc a b, (∀ i x, ‖formVelocity B r i x‖ ≤ V ∧ ‖B r i x‖ ≤ S₀) →
        formJet e 1 (B r) ≤ T → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → 0 ≤ ψ r → ψ r ≤ 1 →
        ∀ Yb η m : ℝ, 0 < η → |deriv ψ r| ≤ m → (ψ r * formJet e 2 (B r)) ^ 2 ≤ Yb →
        jetNorm e.toFun 1 (covAdjoint e 0 (ψ r • unmovedVelocity e (F σ) B r)) ^ 2 +
          formJet e 1 (formVelocity (fun s => ψ s • unmovedVelocity e (F σ) B s) r -
            starCovCurl e 0
              (matForm (frameStar e (F σ r)) (ψ r • unmovedVelocity e (F σ) B r))) ^ 2 +
          formJet e 1 (ψ r • unmovedVelocity e (F σ) B r) ^ 2 ≤
        (4 * m ^ 2 + A₁ + A₃ * (1 + Yb) / (2 * η)) *
            formJet e 1 (unmovedVelocity e (F σ) B r) ^ 2 +
          (A₂ * (1 + Yb) + A₃ * η * formJet e 2 (ψ r • unmovedVelocity e (F σ) B r) ^ 2) := by
  obtain ⟨c₁, hc₁0, hc₁⟩ := exists_formJet_velocity_le_unmoved hF hJ hR hFR 1
  obtain ⟨c₂, hc₂0, hc₂⟩ := exists_formJet_velocity_le_unmoved hF hJ hR hFR 2
  obtain ⟨w, hw0, hw⟩ := exists_norm_unmovedVelocity_le hF hJ hR hFR
  set k₁ := |K 1|
  set q₀ := 2 * S₀ * (1 + c₁)
  set q₁ := 2 * ((1 + w) * V) * T
  set a₃ := 4 * (k₁ ^ 2 * (2 * (1 + T) * (c₁ * c₂)))
  refine ⟨(3 * q₀) ^ 2 * 2 + 4 * (6 * q₀) ^ 2 * 2 + 1,
    (3 * q₁) ^ 2 * 2 + 4 * (6 * q₁) ^ 2 * 2 + 4 * (2 * (k₁ * (1 + T)) ^ 2 + 2 * k₁ ^ 2), a₃,
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) zero_le_two)
      (mul_nonneg (mul_nonneg zero_le_four (sq_nonneg _)) zero_le_two)) zero_le_one,
    add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) zero_le_two)
      (mul_nonneg (mul_nonneg zero_le_four (sq_nonneg _)) zero_le_two))
      (mul_nonneg zero_le_four (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
        (mul_nonneg zero_le_two (sq_nonneg _)))),
    mul_nonneg zero_le_four (mul_nonneg (sq_nonneg _)
      (mul_nonneg (by linarith) (mul_nonneg hc₁0 hc₂0))),
    fun σ hσ G G' D hG B hB hB' a b hab hflow r hrab hsup hT₁ ψ hψ hψ0 hψ1 Yb η m hη hm hy2 => ?_⟩
  obtain ⟨hW, hW'⟩ := isSmoothPath_unmovedVelocity (isSmoothFramePath_member hF σ) hB hB'
  set W := unmovedVelocity e (F σ) B
  have hYb : 0 ≤ Yb := (sq_nonneg _).trans hy2
  have hv := isConnection_formVelocity hB hB' r
  set j₁ := formJet e 1 (W r)
  set j₂ := formJet e 2 (W r)
  set y := ψ r * formJet e 2 (B r)
  have hj₁ : 0 ≤ j₁ := formJet_nonneg _ _
  have hj₂ : 0 ≤ j₂ := formJet_nonneg _ _
  have hy : 0 ≤ y := mul_nonneg hψ0 (formJet_nonneg _ _)
  have hus : ∀ k, formJet e k (ψ r • W r) = ψ r * formJet e k (W r) := fun k => by
    rw [formJet_smul_eq k _ fun i => (hW' r i).1, abs_of_nonneg hψ0]
  have hbr : ∀ {v : Form M}, IsConnection v → (∀ i x, ‖v i x‖ ≤ (1 + w) * V) →
      formJet e 1 v ≤ (1 + c₁) * j₁ → ∀ i j,
      jetNorm e.toFun 1 (fun x => ⁅B r i x, v j x⁆) ≤ q₀ * j₁ + q₁ := fun hv hvV hv1 i j =>
    (jetNorm_one_bracket_le (hB' r) hv hS₀ (by positivity) (fun i x => (hsup i x).2) hvV
      i j).trans (add_le_add ((mul_le_mul_of_nonneg_left hv1 (by positivity)).trans_eq
        (by simp only [q₀]; ring)) (mul_le_mul_of_nonneg_left (hT₁) (by positivity)))
  have h1 := jetNorm_covAdjoint_unmoved_le (isSmoothFramePath_member hF σ) hG hB hB' hflow hrab
    (hbr (hW' r) (fun i x => (hw σ hσ B r V (fun i x => (hsup i x).1) i x).trans
      (mul_le_mul_of_nonneg_right (by linarith) hV))
      (le_mul_of_one_le_left hj₁ (by linarith)))
  have h2 := formJet_unmovedDefect_le (isSmoothFramePath_member hF σ) hG hB hB' hflow hab hrab
    (hbr hv (fun i x => (hsup i x).1.trans (le_mul_of_one_le_left hV (by linarith)))
      ((hc₁ σ hσ B hB hB' r).trans (mul_le_mul_of_nonneg_right (by linarith) hj₁)))
  have hG' : ψ r * formJet e 1 (G' r (B r)) ≤ k₁ * (1 + T) + k₁ * y := by
    refine (mul_le_mul_of_nonneg_left ((hG.jet_one r _ (hB' r)).2.trans
      (mul_le_mul (le_abs_self _) (add_le_add le_rfl (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (hT₁) (formJet_nonneg _ _)))) (by positivity)
          (abs_nonneg _))) hψ0).trans ?_
    have := mul_sqrt_le_add hψ0 hψ1 hT (formJet_nonneg (e := e) 2 (B r))
    nlinarith [abs_nonneg (K 1)]
  have hD : (ψ r * formJet e 1 (D r (B r) (formVelocity B r))) ^ 2 ≤
      k₁ ^ 2 * (2 * (1 + T) * (c₁ * c₂)) * ((1 + y) * j₁ * (ψ r * j₂)) := by
    refine (pow_le_pow_left₀ (mul_nonneg hψ0 (formJet_nonneg _ _)) (mul_le_mul_of_nonneg_left
      ((hG.deriv_one r _ _ (hB' r) hv).trans (mul_le_mul (mul_le_mul (le_abs_self _)
        (add_le_add le_rfl (Real.sqrt_le_sqrt
          (mul_le_mul_of_nonneg_right (hT₁) (formJet_nonneg _ _)))) (by positivity)
            (abs_nonneg _)) (Real.sqrt_le_sqrt (mul_le_mul (hc₁ σ hσ B hB hB' r)
              (hc₂ σ hσ B hB hB' r)
              (formJet_nonneg _ _) (mul_nonneg hc₁0 hj₁))) (Real.sqrt_nonneg _)
                (mul_nonneg (abs_nonneg _) (by positivity)))) hψ0) 2).trans ?_
    rw [show ψ r * (|K 1| * (1 + √(T * formJet e 2 (B r))) * √(c₁ * j₁ * (c₂ * j₂))) =
      k₁ * (ψ r * ((1 + √(T * formJet e 2 (B r))) * √(c₁ * j₁ * (c₂ * j₂)))) by
        simp only [k₁]; ring, mul_pow]
    refine (mul_le_mul_of_nonneg_left (sq_mul_one_add_sqrt_le hψ0 hψ1 hT (formJet_nonneg _ _)
      (mul_nonneg hc₁0 hj₁) (mul_nonneg hc₂0 hj₂)) (sq_nonneg _)).trans_eq ?_
    simp only [y]
    ring
  -- assemble
  have hcov : jetNorm e.toFun 1 (covAdjoint e 0 (ψ r • W r)) =
      ψ r * jetNorm e.toFun 1 (covAdjoint e 0 (W r)) := by
    rw [(covAdjoint_starCovCurl_zero_smul _ (hW' r)).1, jetNorm_const_smul _ _
      (contMDiff_slice (isSmoothFamily_covAdjoint_starCovCurl (e := e) hW).1 r) e.isFrame,
      abs_of_nonneg hψ0]
  have hdef : formJet e 1
      (formVelocity (fun s => ψ s • W s) r -
        starCovCurl e 0 (matForm (frameStar e (F σ r)) (ψ r • W r))) ≤
      m * j₁ + ψ r * (6 * (q₀ * j₁ + q₁)) + (k₁ * (1 + T) + k₁ * y) +
        ψ r * formJet e 1 (D r (B r) (formVelocity B r)) := by
    have hc := isConnection_matForm_frameStar e (F σ r) (hW' r)
    have hs := isConnection_starCovCurl_zero (e := e) hc
    have hWd := isConnection_formVelocity hW hW' r
    rw [show formVelocity (fun s => ψ s • W s) r = deriv ψ r • W r + ψ r • formVelocity W r from
        funext fun i => funext fun x => by
          rw [show formVelocity (fun s => ψ s • W s) r i x = _ from
            ((hψ.differentiable (by simp) r).hasDerivAt.fun_smul
              (hasDerivAt_formVelocity hW r i x)).deriv]
          exact add_comm _ _,
      show matForm (frameStar e (F σ r)) (ψ r • W r) = ψ r • matForm (frameStar e (F σ r)) (W r)
        from funext fun i => funext fun x => by
          simp [matForm, Finset.smul_sum, smul_comm (ψ r)],
      (covAdjoint_starCovCurl_zero_smul _ hc).2, add_sub_assoc, ← smul_sub]
    have hZ : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
        ((formVelocity W r - starCovCurl e 0 (matForm (frameStar e (F σ r)) (W r))) i) :=
      fun i => (hWd i).1.sub (hs i).1
    set Z := formVelocity W r - starCovCurl e 0 (matForm (frameStar e (F σ r)) (W r))
    refine (formJet_add_le (b := deriv ψ r • W r) (c := ψ r • Z) 1
      (fun i => ((hW' r).smul _ i).1) fun i =>
        (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := ψ r)).smul (hZ i)).trans ?_
    rw [formJet_smul_eq 1 _ fun i => (hW' r i).1, formJet_smul_eq 1 _ hZ, abs_of_nonneg hψ0,
      add_assoc, add_assoc]
    refine add_le_add (mul_le_mul_of_nonneg_right hm hj₁) ?_
    refine (mul_le_mul_of_nonneg_left h2 hψ0).trans ?_
    rw [mul_add, mul_add (ψ r) (formJet e 1 (G' r (B r)))]
    exact add_le_add le_rfl (add_le_add hG' le_rfl)
  set d := ψ r * formJet e 1 (D r (B r) (formVelocity B r))
  have e1 : jetNorm e.toFun 1 (covAdjoint e 0 (ψ r • W r)) ^ 2 ≤
      3 ^ 2 * 2 * (q₀ * j₁) ^ 2 + 3 ^ 2 * 2 * q₁ ^ 2 := by
    rw [hcov]
    exact (pow_le_pow_left₀ (mul_nonneg hψ0 (jetNorm_nonneg _ _))
      (mul_le_mul_of_nonneg_left h1 hψ0) 2).trans (sq_mul_linear_le hψ0 hψ1)
  have h5 : (k₁ * (1 + T) + k₁ * y) ^ 2 ≤ 2 * (k₁ * (1 + T)) ^ 2 + 2 * k₁ ^ 2 * y ^ 2 :=
    add_sq_le.trans_eq (by ring)
  have e2 := (pow_le_pow_left₀ (formJet_nonneg _ _) hdef 2).trans ((add_four_sq_le _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
      (add_le_add le_rfl (sq_mul_linear_le hψ0 hψ1)) h5) le_rfl) zero_le_four))
  have e3 : 4 * d ^ 2 ≤ a₃ * η * formJet e 2 (ψ r • W r) ^ 2 +
      a₃ * (1 + Yb) * j₁ ^ 2 / (2 * η) := by
    refine (mul_le_mul_of_nonneg_left hD (by norm_num)).trans (le_of_eq_of_le (by ring)
      ((mul_mul_le_split (u := j₁) (z := ψ r * j₂) (by positivity : 0 ≤ a₃) hy2 hη).trans_eq
        ?_))
    rw [hus, mul_assoc a₃ η]
  have e4 : formJet e 1 (ψ r • W r) ^ 2 ≤ j₁ ^ 2 := by
    rw [hus]
    exact pow_le_pow_left₀ (mul_nonneg hψ0 hj₁) (mul_le_of_le_one_left hj₁ hψ1) 2
  rw [show a₃ * (1 + Yb) * j₁ ^ 2 / (2 * η) = a₃ * (1 + Yb) / (2 * η) * j₁ ^ 2 by ring] at e3
  exact weighted_terms_le hy2 e1 e2 e3 e4

/-- **The second order on a short interval** about a slice bounded in second order, where the
connection, the velocity and the lower orders are bounded. -/
theorem exists_bound_two_window (V S₀ T U : ℝ) (hV : 0 ≤ V) (hS₀ : 0 ≤ S₀) (hT : 0 ≤ T) {δ : ℝ}
    (hδ : 0 < δ) : ∃ ℓ : ℝ, 0 < ℓ ∧ ℓ ≤ δ ∧ ∀ S : ℝ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ σ ∈ J, ∀ G G' D, IsGaugeGradientPath e G G' D K → ∀ B : ℝ → Form M, IsSmoothPath B →
        (∀ t, IsConnection (B t)) → ∀ a b c : ℝ, a + 2 * δ ≤ c → c + 2 * δ ≤ b →
        (∀ t ∈ Icc a b,
          formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
        (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B t i x‖ ≤ V ∧ ‖B t i x‖ ≤ S₀) →
        (∀ t ∈ Icc a b, formJet e 1 (B t) ≤ T) →
        ∫ t in a..b, formJet e 1 (unmovedVelocity e (F σ) B t) ^ 2 ≤ U →
        formJet e 2 (B c) ≤ S → ∀ t ∈ Icc (c - ℓ / 2) (c + ℓ / 2),
          formJet e 2 (B t) ≤ C ∧
            |∫ r in c..t, formJet e 2 (unmovedVelocity e (F σ) B r) ^ 2| ≤ C := by
  obtain ⟨Γ, hΓ0, hΓ⟩ := exists_integral_formJet_frameStar_le e hF hJ hR hFR 1 (4 * δ) hδ
  obtain ⟨Y, hY0, hY⟩ := exists_weighted_growth_le hF hJ hR hFR
  obtain ⟨A₁, A₂, A₃, hA₁, hA₂, hA₃, hpt⟩ := exists_weighted_defect_le hF hJ hR hFR K
    V S₀ T hV hS₀ hT
  set η := 1 / (4 * (Γ * A₃ + 1))
  have hη : 0 < η := by positivity
  set β := Γ * ((A₂ * (4 * δ) + A₃ * |U| / (2 * η)) * Y)
  set ℓ := min δ (1 / (4 * (β + 1)))
  have hβ : 0 ≤ β := by positivity
  have hℓ : 0 < ℓ := lt_min hδ (by positivity)
  have hℓδ : ℓ ≤ δ := min_le_left _ _
  have hℓβ : β * ℓ ≤ 1 / 4 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hβ).trans ?_
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨χ, m, hχ, hχb, hχmono, hχone, hχzero⟩ := exists_decreasing_cutoff hℓ
  refine ⟨ℓ, hℓ, hℓδ, fun S => ?_⟩
  set A := Γ * ((4 * m ^ 2 + A₁) * |U| + (1 + Y * S ^ 2) * (A₂ * (4 * δ) + A₃ * |U| / (2 * η)))
  have hA : 0 ≤ A := by positivity
  refine ⟨√(Y * (S ^ 2 + ℓ * (2 * A))) + 2 * A, by positivity,
    fun σ hσ G G' D hG B hB hB' a b c hac hcb hflow hsup hT₁ hU hS t ht => ?_⟩
  have hFσ := isSmoothFramePath_member hF σ
  obtain ⟨hW, hW'⟩ := isSmoothPath_unmovedVelocity hFσ hB hB'
  set W := unmovedVelocity e (F σ) B
  set ψ : ℝ → ℝ := fun r => χ (r - c)
  have hψ : ContDiff ℝ ∞ ψ := hχ.comp (contDiff_id.sub contDiff_const)
  have hψd : ∀ r, deriv ψ r = deriv χ (r - c) := fun r => deriv_comp_sub_const χ c r
  set u : ℝ → Form M := fun r => ψ r • W r
  have hu : IsSmoothPath u := fun i =>
    ((hψ.contMDiff.comp contMDiff_fst).smul (hW i) :)
  have hu' : ∀ r, IsConnection (u r) := fun r => (hW' r).smul _
  set p := c - ℓ
  set q := c + ℓ
  have hz : Continuous fun r => formJet e 2 (u r) ^ 2 := (continuous_formJet hu 2).pow 2
  set X := ∫ r in p..q, formJet e 2 (u r) ^ 2
  have hX0 : 0 ≤ X := intervalIntegral.integral_nonneg (by linarith) fun r _ => sq_nonneg _
  have hgrow : ∀ r, (ψ r * formJet e 2 (B r)) ^ 2 ≤ Y * (S ^ 2 + ℓ * X) := fun r =>
    (hY σ hσ B hB hB' c ℓ ψ hℓ hψ (fun r => ⟨(hχb _).1, (hχb _).2.1⟩)
      (fun r s h => hχmono _ _ h) (fun r h => (hχzero _ h).1) r).trans
        (mul_le_mul_of_nonneg_left (add_le_add (pow_le_pow_left₀ (formJet_nonneg _ _) hS 2) le_rfl)
          hY0)
  set Yb := Y * (S ^ 2 + ℓ * X)
  have hYb : 0 ≤ Yb := by positivity
  have hzero : ∀ r, r ≤ p ∨ q ≤ r → formJet e 2 (u r) ^ 2 = 0 := fun r hr => by
    have h : ψ r = 0 := (hχzero _ (le_abs.2 (by
      rcases hr with h | h
      · exact .inr (by linarith)
      · exact .inl (by linarith)))).1
    simp only [u, formJet_smul_eq 2 _ fun i => (hW' r i).1, h, abs_zero, zero_mul, zero_pow,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
  have hcW : Continuous fun r => formJet e 1 (W r) ^ 2 := (continuous_formJet hW 1).pow 2
  have hmain : X ≤ Γ * ((4 * m ^ 2 + A₁ + A₃ * (1 + Yb) / (2 * η)) * |U| +
      A₂ * (1 + Yb) * (4 * δ) + A₃ * η * X) := by
    have h := hΓ σ hσ u hu hu' (p - δ) (q + δ) (by linarith) (by linarith)
    rw [sub_add_cancel, add_sub_cancel_right] at h
    refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left ?_ hΓ0))
    · exact intervalIntegral.integral_mono_on (by linarith) (hz.intervalIntegrable _ _)
        ((hz.add ((continuous_formJet (isSmoothPath_formVelocity hu) 1).pow 2)).intervalIntegrable
          _ _) fun r _ => le_add_of_nonneg_right (sq_nonneg _)
    have hcf : Continuous fun r => jetNorm e.toFun 1 (covAdjoint e 0 (u r)) ^ 2 +
        formJet e 1 (formVelocity u r - starCovCurl e 0 (matForm (frameStar e (F σ r)) (u r))) ^ 2 +
          formJet e 1 (u r) ^ 2 :=
      (((continuous_jetNorm e (isSmoothFamily_covAdjoint_starCovCurl (e := e) hu).1 1).pow 2).add
        ((continuous_formJet (fun i => (isSmoothPath_formVelocity hu i).sub
          ((isSmoothFamily_covAdjoint_starCovCurl (e := e)
            (isSmoothPath_matForm_frameStar e hFσ.smooth hu)).2 i)) 1).pow 2)).add
        ((continuous_formJet hu 1).pow 2)
    set α := 4 * m ^ 2 + A₁ + A₃ * (1 + Yb) / (2 * η) with hα
    have hα0 : 0 ≤ α := by positivity
    have hg : Continuous fun r => α * formJet e 1 (W r) ^ 2 +
        (A₂ * (1 + Yb) + A₃ * η * formJet e 2 (u r) ^ 2) :=
      (hcW.const_mul _).add (continuous_const.add (hz.const_mul _))
    have hle : ∀ r ∈ Icc (p - δ) (q + δ), jetNorm e.toFun 1 (covAdjoint e 0 (u r)) ^ 2 +
        formJet e 1 (formVelocity u r - starCovCurl e 0 (matForm (frameStar e (F σ r)) (u r))) ^ 2 +
          formJet e 1 (u r) ^ 2 ≤
        α * formJet e 1 (W r) ^ 2 + (A₂ * (1 + Yb) + A₃ * η * formJet e 2 (u r) ^ 2) :=
      fun r hr => by
        have hrab : r ∈ Icc a b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        exact hpt σ hσ G G' D hG B hB hB' a b (by linarith) hflow r hrab (hsup r hrab) (hT₁ r hrab)
          ψ hψ (hχb _).1 (hχb _).2.1 Yb η m hη ((hψd r).symm ▸ (hχb _).2.2) (hgrow r)
    refine (intervalIntegral.integral_mono_on (by linarith) (hcf.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _) hle).trans ?_
    have hg₂ : Continuous fun r => A₂ * (1 + Yb) + A₃ * η * formJet e 2 (u r) ^ 2 :=
      continuous_const.add (hz.const_mul _)
    rw [intervalIntegral.integral_add ((hcW.const_mul _).intervalIntegrable _ _)
        (hg₂.intervalIntegrable _ _),
      intervalIntegral.integral_add (f := fun _ => A₂ * (1 + Yb)) intervalIntegrable_const
        ((hz.const_mul _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul,
      integral_eq_of_eq_zero_outside hz (by linarith) (by linarith) hzero, ← add_assoc,
      mul_comm (q + δ - (p - δ))]
    refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ hα0)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) le_rfl
    refine le_trans ?_ (hU.trans (le_abs_self U))
    exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith)
      (Eventually.of_forall fun r => sq_nonneg _) (hcW.intervalIntegrable _ _)
  have hX : X ≤ 2 * A := by
    have h1 : Γ * (A₃ * η * X) ≤ X / 4 := by
      rw [show Γ * (A₃ * η * X) = Γ * A₃ / (Γ * A₃ + 1) * (X / 4) by
        simp only [η]; field_simp]
      exact mul_le_of_le_one_left (by linarith) ((div_le_one (by positivity)).2 (by linarith))
    have h2 : β * ℓ * X ≤ 1 / 4 * X := mul_le_mul_of_nonneg_right hℓβ hX0
    have h3 : Γ * ((4 * m ^ 2 + A₁ + A₃ * (1 + Yb) / (2 * η)) * |U| +
        A₂ * (1 + Yb) * (4 * δ) + A₃ * η * X) = A + β * ℓ * X + Γ * (A₃ * η * X) := by
      simp only [A, β, Yb]
      ring
    linarith
  -- the conclusion on the inner interval
  have hone : ∀ r ∈ Icc (c - ℓ / 2) (c + ℓ / 2), ψ r = 1 := fun r hr =>
    hχone _ (abs_le.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have hcI : c ∈ Icc p q := ⟨by linarith, by linarith⟩
  have htI : t ∈ Icc p q := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hX' : |∫ r in c..t, formJet e 2 (W r) ^ 2| ≤ 2 * A := by
    refine le_of_eq_of_le (congrArg abs (intervalIntegral.integral_congr fun r hr => ?_))
      ((abs_integral_le_of_mem_Icc hz (fun r => sq_nonneg _) hcI htI).trans hX)
    simp only [u, hone r (uIcc_subset_Icc ⟨by linarith, by linarith⟩ ht hr), one_smul]
  refine ⟨le_add_of_le_of_nonneg (Real.le_sqrt_of_sq_le ?_) (by positivity),
    hX'.trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))⟩
  have h := hgrow t
  rw [hone t ht, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hX hℓ.le)) hY0)

variable [ConnectedSpace M]

/-- **The second order of a solution** over an interval from one bounded slice. -/
theorem exists_continuation_bound_two (V S : ℝ) (hV : 0 ≤ V) {δ L : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ J, ∀ G G' D, IsGaugeGradientPath e G G' D K → ∀ B : ℝ → Form M,
      IsSmoothPath B → (∀ t, IsConnection (B t)) → ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      (∀ t ∈ Icc a b,
        formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B t i x‖ ≤ V) →
      ∀ s ∈ Icc (a + δ / 2) (b - δ / 2), formJet e 2 (B s) ≤ S →
        (∀ t ∈ Icc (a + δ / 4) (b - δ / 4), formJet e 2 (B t) ≤ C) ∧
          ∫ t in (a + δ / 4)..(b - δ / 4), formJet e 2 (unmovedVelocity e (F σ) B t) ^ 2 ≤ C := by
  obtain ⟨E, hE0, hE⟩ :=
    exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame finrank_euclideanSpace_fin
  set S₀ := E * |S| + V * |L|
  have hS₀ : 0 ≤ S₀ := add_nonneg (mul_nonneg hE0 (abs_nonneg S)) (mul_nonneg hV (abs_nonneg L))
  obtain ⟨U, hU0, hU⟩ := exists_integral_unmoved_le hF hJ hR hFR K V |S| hV (L := L)
    (δ := δ / 16) (by linarith)
  obtain ⟨c₁, hc₁0, hc₁⟩ := exists_formJet_velocity_le_unmoved hF hJ hR hFR 1
  obtain ⟨Y, hY0, hY⟩ := exists_formJet_growth (e := e) 1 L
  set T := √(Y * (S ^ 2 + c₁ ^ 2 * U))
  obtain ⟨ℓ, hℓ, -, hwin⟩ := exists_bound_two_window hF hJ hR hFR K V S₀ T U hV hS₀
    (Real.sqrt_nonneg _) (δ := δ / 16) (by linarith)
  choose Cw hCw0 hCw using hwin
  obtain ⟨N, hN⟩ := exists_nat_ge (|L| / (ℓ / 2))
  have hstep : ∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ σ ∈ J, ∀ G G' D, IsGaugeGradientPath e G G' D K →
      ∀ B : ℝ → Form M, IsSmoothPath B → (∀ t, IsConnection (B t)) →
      ∀ a b : ℝ, a + 2 * δ ≤ b → b ≤ a + L →
      (∀ t ∈ Icc a b,
        formVelocity B t = matForm (frameStar e (F σ t)) (starCurvature e (B t) + G t (B t))) →
      (∀ t ∈ Icc a b, ∀ i x, ‖formVelocity B t i x‖ ≤ V) →
      ∀ s ∈ Icc (a + δ / 2) (b - δ / 2), formJet e 2 (B s) ≤ S →
        ∀ t ∈ Icc (a + δ / 4) (b - δ / 4), |t - s| ≤ n * (ℓ / 2) →
          formJet e 2 (B t) ≤ C ∧
            |∫ r in s..t, formJet e 2 (unmovedVelocity e (F σ) B r) ^ 2| ≤ C := by
    intro n
    induction n with
    | zero =>
      refine ⟨|S|, abs_nonneg _, fun σ hσ G G' D _ B _ _ a b _ _ _ _ s _ hS t _ hts => ?_⟩
      simp only [CharP.cast_eq_zero, zero_mul] at hts
      obtain rfl : t = s := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hts (abs_nonneg _)))
      exact ⟨hS.trans (le_abs_self S), by simp⟩
    | succ n ih =>
      obtain ⟨C, hC0, hC⟩ := ih
      refine ⟨C + Cw C, add_nonneg hC0 (hCw0 C),
        fun σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hS t ht hts => ?_⟩
      have hih := hC σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hS
      rcases le_or_gt |t - s| (n * (ℓ / 2)) with hle | hgt
      · exact ⟨(hih t ht hle).1.trans (le_add_of_nonneg_right (hCw0 C)),
          (hih t ht hle).2.trans (le_add_of_nonneg_right (hCw0 C))⟩
      have hn0 : (0 : ℝ) ≤ n * (ℓ / 2) := by positivity
      push_cast at hts
      set c := if s ≤ t then s + n * (ℓ / 2) else s - n * (ℓ / 2) with hc
      have hcs : |c - s| ≤ n * (ℓ / 2) ∧ |t - c| ≤ ℓ / 2 ∧ c ∈ uIcc s t := by
        rw [hc]
        split_ifs with h
        · rw [abs_of_nonneg (by linarith : 0 ≤ t - s)] at hgt hts
          exact ⟨by simp [abs_of_nonneg hn0], abs_le.2 ⟨by linarith, by linarith⟩,
            mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)⟩
        · rw [abs_of_neg (by linarith : t - s < 0)] at hgt hts
          exact ⟨by simp [abs_of_nonneg hn0], abs_le.2 ⟨by linarith, by linarith⟩,
            mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)⟩
      have hs₄ : s ∈ Icc (a + δ / 4) (b - δ / 4) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hcI : c ∈ Icc (a + δ / 4) (b - δ / 4) := uIcc_subset_Icc hs₄ ht hcs.2.2
      obtain ⟨hBc, hWc⟩ := hih c hcI hcs.1
      have hsab : s ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hS' : formJet e 2 (B s) ≤ |S| := hS.trans (le_abs_self S)
      have hlen : ∀ {r}, r ∈ Icc a b → |r - s| ≤ L := fun hr =>
        abs_le.2 ⟨by linarith [hsab.2, hr.1], by linarith [hsab.1, hr.2]⟩
      have hsup : ∀ r ∈ Icc a b, ∀ i x, ‖B r i x‖ ≤ S₀ := fun r hr i x => by
        have h1 : ‖B r i x - B s i x‖ ≤ V * |r - s| :=
          (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
            (fun u _ => (hasDerivAt_formVelocity hB u i x).hasDerivWithinAt)
            (fun u hu => hVb u hu i x) hsab hr
        have h2 := (hE _ (hB' s i).1 x).trans
          (mul_le_mul_of_nonneg_left ((jetNorm_le_formJet 2 (B s) i).trans hS') hE0)
        have h3 : V * |r - s| ≤ V * |L| :=
          mul_le_mul_of_nonneg_left ((hlen hr).trans (le_abs_self L)) hV
        exact (norm_le_norm_sub_add _ (B s i x)).trans (by simp only [S₀]; linarith)
      have hint := hU σ hσ G G' D hG B hB hB' a b (by linarith) hbL hflow hVb s hsab
        ((formJet_mono (Nat.zero_le 2) _).trans hS')
      obtain ⟨hW, -⟩ := isSmoothPath_unmovedVelocity (isSmoothFramePath_member hF σ) hB hB'
      have hcW : Continuous fun r => formJet e 1 (unmovedVelocity e (F σ) B r) ^ 2 :=
        (continuous_formJet hW 1).pow 2
      have hUint : ∫ r in (a + δ / 16)..(b - δ / 16),
          formJet e 1 (unmovedVelocity e (F σ) B r) ^ 2 ≤ U :=
        (intervalIntegral.integral_mono_on (by linarith) (hcW.intervalIntegrable _ _)
          ((hcW.add ((continuous_formJet (isSmoothPath_formVelocity hW) 0).pow
            2)).intervalIntegrable _ _) fun r _ => le_add_of_nonneg_right (sq_nonneg _)).trans hint
      have hs₁₆ : s ∈ Icc (a + δ / 16) (b - δ / 16) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hT : ∀ r ∈ Icc (a + δ / 16) (b - δ / 16), formJet e 1 (B r) ≤ T := fun r hr => by
        refine Real.le_sqrt_of_sq_le ((hY B hB s r
          (hlen ⟨by linarith [hr.1], by linarith [hr.2]⟩)).trans
          (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hY0))
        · rw [← sq_abs S]
          exact pow_le_pow_left₀ (formJet_nonneg _ _) ((formJet_mono one_le_two _).trans hS') 2
        refine (abs_integral_le_of_mem_Icc ((continuous_formJet (isSmoothPath_formVelocity hB)
          1).pow 2) (fun r => sq_nonneg _) hs₁₆ hr).trans
          (le_trans ?_ (mul_le_mul_of_nonneg_left hUint (sq_nonneg c₁)))
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by linarith)
          (((continuous_formJet (isSmoothPath_formVelocity hB) 1).pow 2).intervalIntegrable _ _)
          ((hcW.const_mul _).intervalIntegrable _ _) fun u _ => by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (formJet_nonneg _ _) (hc₁ σ hσ B hB hB' u) 2
      have hsub : Icc (a + δ / 16) (b - δ / 16) ⊆ Icc a b :=
        Icc_subset_Icc (by linarith) (by linarith)
      obtain ⟨h1, h2⟩ := hCw C σ hσ G G' D hG B hB hB' (a + δ / 16) (b - δ / 16) c
        (by linarith [hcI.1]) (by linarith [hcI.2]) (fun r hr => hflow r (hsub hr))
        (fun r hr i x => ⟨hVb r (hsub hr) i x, hsup r (hsub hr) i x⟩) hT hUint hBc t
        ⟨by linarith [(abs_le.1 hcs.2.1).1], by linarith [(abs_le.1 hcs.2.1).2]⟩
      refine ⟨h1.trans (le_add_of_nonneg_left hC0), ?_⟩
      have hc2 : Continuous fun r => formJet e 2 (unmovedVelocity e (F σ) B r) ^ 2 :=
        (continuous_formJet hW 2).pow 2
      rw [← intervalIntegral.integral_add_adjacent_intervals (hc2.intervalIntegrable s c)
        (hc2.intervalIntegrable c t)]
      exact (abs_add_le _ _).trans (add_le_add hWc h2)
  obtain ⟨C, hC0, hC⟩ := hstep N
  refine ⟨2 * C, by positivity, fun σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hS => ?_⟩
  have hih := hC σ hσ G G' D hG B hB hB' a b hab hbL hflow hVb s hs hS
  have hall : ∀ t ∈ Icc (a + δ / 4) (b - δ / 4), |t - s| ≤ N * (ℓ / 2) := fun t ht => by
    rw [div_le_iff₀ (by positivity)] at hN
    have := le_abs_self L
    exact abs_le.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  refine ⟨fun t ht => ((hih t ht (hall t ht)).1).trans (by linarith), ?_⟩
  obtain ⟨hW, -⟩ := isSmoothPath_unmovedVelocity (isSmoothFramePath_member hF σ) hB hB'
  have hc2 : Continuous fun r => formJet e 2 (unmovedVelocity e (F σ) B r) ^ 2 :=
    (continuous_formJet hW 2).pow 2
  have hl : a + δ / 4 ∈ Icc (a + δ / 4) (b - δ / 4) := ⟨le_rfl, by linarith⟩
  have hr : b - δ / 4 ∈ Icc (a + δ / 4) (b - δ / 4) := ⟨by linarith, le_rfl⟩
  rw [← intervalIntegral.integral_interval_sub_left (hc2.intervalIntegrable s _)
    (hc2.intervalIntegrable s _)]
  have h1 := abs_le.1 (hih _ hl (hall _ hl)).2
  have h2 := abs_le.1 (hih _ hr (hall _ hr)).2
  linarith

end FarTopology.InstantonClosed
