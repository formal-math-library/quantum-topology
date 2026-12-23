/-
Thick curves in coordinates with complex vertical lines and the polynomials of their limits.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.GraphLimit
import Canon.Lemmas.EmbeddedContact.ThickCurve.NullSequence
import Canon.Lemmas.EmbeddedContact.ThickCurve.RootProduct
import Canon.Lemmas.EmbeddedContact.ThickCurve.Winding
import Canon.Lemmas.EmbeddedContact.ThickCurve.Zeros
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Thick curves and the zeros of polynomials

Thick curves for the standard complex structure that tend to the graph of a function with several
values tend to the zeros of a polynomial in the second variable, whose coefficients are holomorphic
in the first one. The integrals over a disc tend to the number of times that the polynomial turns
round the origin on its boundary: the difference from the forms of the zeros of large multiples of
the polynomial tends to zero in the mean over small translates of the disc, and it is an integer.

## Main results

* `EmbeddedContact.IsThickSequence.tendstoZeros`: the convergence to the zeros of the polynomial.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ComplexConjugate

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {y : ℂ → Fin N → ℂ} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K R : ℝ} {ε : ℕ → ℝ}
  {Z : ℕ → Set (ℂ × ℂ)} {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- The polynomials do not vanish near a point. -/
theorem frequently_rootProduct_ne_zero (y : ℂ → Fin N → ℂ) (p : ℂ × ℂ) :
    ∃ᶠ q in 𝓝 p, rootProduct y q ≠ 0 := by
  have h1 : Tendsto (fun w => (p.1, w)) (𝓝 p.2) (𝓝 p) :=
    (Continuous.prodMk_right p.1).tendsto p.2
  refine h1.frequently ?_
  have h2 := mem_closure_iff_frequently.1
    ((finite_range (y p.1)).countable.dense_compl ℝ p.2)
  exact h2.mono fun w hw => Finset.prod_ne_zero_iff.2 fun i _ h =>
    hw ⟨i, (sub_eq_zero.1 h).symm⟩

/-- Far from the roots the polynomials are not small. -/
theorem le_norm_rootProduct {x w : ℂ} {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, s ≤ ‖w - y x i‖) :
    s ^ N ≤ ‖rootProduct y (x, w)‖ := by
  rw [rootProduct, norm_prod]
  simpa using Finset.prod_le_prod (s := Finset.univ) (f := fun _ => s) (fun i _ => hs)
    fun i _ => h i

/-- Near a root the polynomials are small. -/
theorem norm_rootProduct_le {x w : ℂ} {M : ℝ} (hM : 1 ≤ M) (h : ∀ i, ‖w - y x i‖ ≤ M) (i : Fin N) :
    ‖rootProduct y (x, w)‖ ≤ ‖w - y x i‖ * M ^ N := by
  rw [rootProduct, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => h i).trans ?_
  rw [Finset.prod_const]
  refine pow_le_pow_right₀ hM ?_
  simp

/-- The curves leave compact sets without zeros. -/
theorem TendstoGraph.eventually_notMem (hT : TendstoGraph R Z τ y y')
    (hF : ContinuousOn (rootProduct y) (ball 0 1 ×ˢ univ)) {A : Set (ℂ × ℂ)} (hA : IsCompact A)
    (hAU : A ⊆ ball 0 1 ×ˢ ball 0 R) (h0 : ∀ p ∈ A, rootProduct y p ≠ 0) :
    ∀ᶠ n in atTop, ∀ p ∈ A, p ∉ Z n := by
  obtain ⟨c, hc, hcA⟩ : ∃ c > 0, ∀ p ∈ A, c ≤ ‖rootProduct y p‖ := by
    rcases A.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    obtain ⟨p, hp, hpA⟩ := hA.exists_isMinOn hne
      (hF.norm.mono (hAU.trans (prod_mono subset_rfl (subset_univ _))))
    exact ⟨_, norm_pos_iff.2 (h0 p hp), fun q hq => hpA hq⟩
  set M := |R| + 1
  have hM : 1 ≤ M := by simp [M]
  filter_upwards [hT.exists_norm_sub_lt (c / M ^ N) (by positivity)] with n hn p hp hpZ
  have h1 := mem_ball_zero_iff.1 (hAU hp).2
  obtain ⟨i, hi⟩ := hn p hpZ (mem_ball_zero_iff.1 (hAU hp).1) h1
  have h2 := norm_rootProduct_le (y := y) (x := p.1) (w := p.2) hM (fun j => (norm_sub_le _ _).trans
    (add_le_add (h1.le.trans (le_abs_self R)) (hT.norm_le_one _ j))) i
  rw [lt_div_iff₀ (by positivity)] at hi
  exact (hcA p hp).not_gt (h2.trans_lt hi)

/-- The reference forms are closed and of type `(1, 1)`. -/
theorem windingForm_I_smul {w : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hw : AnalyticOnNhd ℂ w U) {p : ℂ × ℂ} (hp : p ∈ U) (u v : ℂ × ℂ) :
    windingForm w 0 p ![I • u, I • v] = windingForm w 0 p ![u, v] := by
  have hw' : ContDiffOn ℝ ∞ w U := fun q hq =>
    ((hw q hq).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have h1 (u : ℂ × ℂ) : covariantDeriv 0 w p (I • u) = I * covariantDeriv 0 w p u := by
    have h2 := (hw p hp).differentiableAt.fderiv_restrictScalars ℝ
    simp [covariantDeriv, h2]
  have h2 := two_pi_mul_windingForm hU hw' (A := 0) contDiffOn_const hp
  have h3 := h2 (I • u) (I • v)
  have h4 : conj (I * covariantDeriv 0 w p u) * (I * covariantDeriv 0 w p v) =
      conj (covariantDeriv 0 w p u) * covariantDeriv 0 w p v := by
    rw [map_mul, conj_I]
    linear_combination -(conj (covariantDeriv 0 w p u) * covariantDeriv 0 w p v) * I_mul_I
  have h5 (u v : ℂ × ℂ) : connectionCurvature 0 p u v = 0 := by
    simp [connectionCurvature]
  rw [h1, h1, h4, h5, ← h5 u v, ← h2 u v] at h3
  exact mul_left_cancel₀ Real.two_pi_pos.ne' h3

/-- **The difference** from the reference forms tends to zero. -/
theorem IsThickSequence.exists_isNullSequence (h : IsThickSequence J K R N ε Z τ)
    (hJ : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ u, J p u = I • u)
    (hT : TendstoGraph R Z τ y y')
    (hF : AnalyticOnNhd ℂ (rootProduct y) (ball 0 1 ×ˢ univ)) {b : ℝ} (hb : 1 < b) (hbR : b < R) :
    ∃ n₀ : ℕ, IsNullSequence b R fun n p => τ n p -
      windingForm (fun q => ((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y q) 0 p := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((b - 1) ^ N)⁻¹
  refine ⟨n₀, ?_⟩
  have hU : IsOpen (ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
  have hV : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  have hVU : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R ⊆ ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ) :=
    prod_mono subset_rfl (subset_univ _)
  have hV2 : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R :=
    prod_mono (ball_subset_ball one_le_two) subset_rfl
  have hFs : ContDiffOn ℝ ∞ (rootProduct y) (ball 0 1 ×ˢ univ) := fun q hq =>
    ((hF q hq).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  have hW (n : ℕ) : AnalyticOnNhd ℂ (fun q => ((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y q)
      (ball 0 1 ×ˢ univ) := analyticOnNhd_const.mul hF
  have hWs (n : ℕ) : ContDiffOn ℝ ∞ (fun q => ((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y q)
      (ball 0 1 ×ˢ univ) := contDiffOn_const.mul hFs
  have hσ (n : ℕ) := contDiffOn_windingForm hU (hWs n) (A := 0) contDiffOn_const
  have hi (n : ℕ) {f : ℂ × ℂ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
      (hs : tsupport f ⊆ ball 0 1 ×ˢ ball 0 R) (u v : ℂ × ℂ) :
      Integrable (fun p => f p * τ n p ![u, v]) ∧ Integrable fun p => f p *
        windingForm (fun q => ((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y q) 0 p ![u, v] := by
    have h1 := (ContinuousAlternatingMap.apply ℝ (ℂ × ℂ) ℝ ![u, v]).continuous
    exact ⟨integrable_mul_of_tsupport hV hf hc hs
      (h1.comp_continuousOn ((h.contDiffOn_form n).continuousOn.mono hV2)),
      integrable_mul_of_tsupport hV hf hc hs (h1.comp_continuousOn ((hσ n).continuousOn.mono hVU))⟩
  refine ⟨by linarith, hbR, fun n => ((h.contDiffOn_form n).mono hV2).sub ((hσ n).mono hVU),
    fun n p hp => ?_, fun n p hp hpb => ?_, fun f hf hc hs u v => ?_, fun f hf hc hs => ?_⟩
  · have h1 : (fun p => τ n p - windingForm (fun q => ((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y q) 0
        p) = τ n + (-1 : ℝ) •
          windingForm (fun q => ((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y q) 0 :=
      (sub_eq_add_neg _ _).trans (congrArg _ (neg_one_smul ℝ _).symm)
    have h2 := ((hσ n).contDiffAt (hU.mem_nhds (hVU hp))).differentiableAt (by simp)
    rw [h1, extDeriv_add (((h.contDiffOn_form n).contDiffAt (isOpen_bidisc.mem_nhds
      (hV2 hp))).differentiableAt (by simp)) (h2.const_smul _), extDeriv_smul,
      h.extDeriv_eq_zero n p (hV2 hp),
      extDeriv_windingForm hU (hWs n) (A := 0) contDiffOn_const (hVU hp),
      smul_zero, add_zero]
  · rw [h.eq_zero n p (hV2 hp) (hb.trans hpb), zero_sub, neg_eq_zero]
    refine windingForm_eq_zero hU (hWs n) contDiffOn_const (hVU hp) ?_
    have h1 := le_norm_rootProduct (y := y) (x := p.1) (w := p.2) (s := b - 1) (by linarith)
      fun i => by linarith [norm_sub_norm_le p.2 (y p.1 i), hT.norm_le_one p.1 i]
    have h2 : 0 < (b - 1) ^ N := pow_pos (by linarith) N
    have h3 : 1 ≤ ‖((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y p‖ := by
      have h4 : ‖((n + n₀ : ℕ) + 1 : ℂ)‖ = n + n₀ + 1 := by
        have := Complex.norm_natCast (n + n₀ + 1)
        push_cast at this ⊢
        exact this
      rw [norm_mul, h4]
      calc 1 = ((b - 1) ^ N)⁻¹ * (b - 1) ^ N := (inv_mul_cancel₀ h2.ne').symm
        _ ≤ _ := mul_le_mul (hn₀.trans (by linarith [n.cast_nonneg (α := ℝ)])) h1 h2.le
          (by positivity)
    nlinarith
  · have h1 := h.tendsto_integral_mul hf.continuous hc (hs.trans hV2)
      (ψ := fun n p => τ n p ![I • u, I • v] - τ n p ![u, v]) (B := K * ‖u‖ * ‖v‖)
      (fun c hc => (h.eventually_abs_sub_le u v hc).mono fun n hn p hp => by
        have := hn p hp
        rwa [hJ p hp, hJ p hp] at this)
      fun n p hp hpZ => by simp [h.eq_zero_of_notMem hp hpZ]
    refine h1.congr fun n => integral_congr_ae (.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport f
    · have h2 := windingForm_I_smul hU (hW n) (hVU (hs hp)) u v
      simp only [ContinuousAlternatingMap.sub_apply, h2]
      ring
    · simp [image_eq_zero_of_notMem_tsupport hp]
  · have h1 := hT.tendsto_vertical f hf.continuous hc hs
    have h2 := (tendsto_integral_windingForm_rootProduct hT.norm_le_one hFs hf hc
      (hs.trans hVU)).comp (tendsto_add_atTop_nat n₀)
    have h3 := h1.sub h2
    rw [sub_self] at h3
    refine h3.congr fun n => ?_
    have h4 := integral_sub (hi n hf.continuous hc hs (0, 1) (0, I)).1
      (hi n hf.continuous hc hs (0, 1) (0, I)).2
    refine h4.symm.trans (integral_congr_ae (.of_forall fun p => ?_))
    exact (mul_sub _ _ _).symm

/-- Integrals over the translates of a disc are constant if they are integers. -/
theorem setIntegral_translate_eq {t : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {V : Set (ℂ × ℂ)}
    (ht : ContinuousOn t V) {D : ℂ → ℂ × ℂ} (hD : ContDiff ℝ ∞ D) {r : ℝ} (hr : 0 ≤ r)
    (hV : ∀ q ∈ closedBall (0 : ℂ × ℂ) r, ∀ z ∈ closedBall (0 : ℂ) 1, q + D z ∈ V)
    (hi : ∀ q ∈ closedBall (0 : ℂ × ℂ) r, ∃ m : ℤ,
      ∫ z in ball 0 1, t (q + D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m) {q : ℂ × ℂ}
    (hq : q ∈ closedBall (0 : ℂ × ℂ) r) :
    ∫ z in ball 0 1, t (q + D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] =
      ∫ z in ball 0 1, t (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] := by
  have hc : ContinuousOn (fun x : (ℂ × ℂ) × ℂ => t (x.1 + D x.2)
      ![fderiv ℝ D x.2 1, fderiv ℝ D x.2 I]) (closedBall 0 r ×ˢ closedBall 0 1) := by
    have h1 : Continuous fun x : (ℂ × ℂ) × ℂ => x.1 + D x.2 :=
      continuous_fst.add (hD.continuous.comp continuous_snd)
    have h2 (w : ℂ) : Continuous fun x : (ℂ × ℂ) × ℂ => fderiv ℝ D x.2 w :=
      ((hD.continuous_fderiv (by simp)).clm_apply continuous_const).comp continuous_snd
    refine (ht.comp h1.continuousOn fun x hx => hV _ hx.1 _ hx.2).eval (Continuous.continuousOn ?_)
    exact continuous_pi fun i => by fin_cases i <;> exact h2 _
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℂ × ℂ) r).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_bound_of_continuousOn hc
  have h1 : ContinuousOn (fun q => ∫ z in ball 0 1, t (q + D z) ![fderiv ℝ D z 1, fderiv ℝ D z I])
      (closedBall 0 r) := by
    refine continuousOn_of_dominated (bound := fun _ => C) (fun q hq => ?_) (fun q hq => ?_)
      (integrableOn_const measure_ball_lt_top.ne) ?_
    · exact (hc.comp (Continuous.prodMk_right q).continuousOn fun z hz =>
        ⟨hq, ball_subset_closedBall hz⟩).aestronglyMeasurable measurableSet_ball
    · exact ae_restrict_of_forall_mem measurableSet_ball fun z hz =>
        hC (q, z) ⟨hq, ball_subset_closedBall hz⟩
    · exact ae_restrict_of_forall_mem measurableSet_ball fun z hz =>
        hc.comp (Continuous.prodMk_left z).continuousOn fun q hq => ⟨hq, ball_subset_closedBall hz⟩
  have h2 := (convex_closedBall (0 : ℂ × ℂ) r).isPreconnected.constant_of_mapsTo
    Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range h1
    (fun q hq => (hi q hq).imp fun m hm => hm.symm) hq (mem_closedBall_self hr)
  simpa using h2


/-- Functions with a winding number on the unit circle have no zeros there. -/
theorem ne_zero_of_hasWinding {f : ℂ → ℂ} {x : ℝ} {m : ℤ}
    (hm : Ends.HasWinding (fun t => f (exp (2 * Real.pi * t * I))) x m) {z : ℂ} (hz : ‖z‖ = 1) :
    f z ≠ 0 := by
  have h1 : (2 * Real.pi * (z.arg / (2 * Real.pi) : ℝ) : ℂ) = z.arg := by
    push_cast
    field_simp
  have h2 := norm_mul_exp_arg_mul_I z
  rw [hz, ofReal_one, one_mul] at h2
  simpa only [h1, h2] using hm.1 (z.arg / (2 * Real.pi))

/-- The forms of the zeros of the multiples of a function count its turns round the origin. -/
theorem integral_windingForm_of_hasWinding {F : ℂ × ℂ → ℂ} {U : Set (ℂ × ℂ)} (hU : IsOpen U)
    (hF : ContDiffOn ℝ ∞ F U) {D : ℂ → ℂ × ℂ} (hD : ContDiff ℝ ∞ D)
    (hDU : MapsTo D (closedBall 0 1) U) {m : ℤ}
    (hm : Ends.HasWinding (fun t => F (D (exp (2 * Real.pi * t * I)))) 1 m) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, ‖z‖ = 1 → 3 / 4 ≤ ‖c * F (D z)‖ ^ 2) :
    ∫ z in ball 0 1, windingForm (fun q => c * F q) 0 (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] =
      m := by
  obtain ⟨h0, φ, hφ, hφF, hφm⟩ := hm
  have h1 : Continuous fun θ : ℝ => F (D (exp (θ * I))) := continuous_iff_continuousAt.2 fun θ =>
    ((hF.continuousOn.continuousAt (hU.mem_nhds (hDU (mem_closedBall_zero_iff.2
      (norm_exp_ofReal_mul_I θ).le)))).comp (x := (θ : ℝ)) (f := fun θ : ℝ => D (exp (θ * I)))
        (hD.continuous.comp (by fun_prop)).continuousAt)
  have h2 (θ : ℝ) : (2 * Real.pi * (θ / (2 * Real.pi) : ℝ) : ℂ) = θ := by
    push_cast
    field_simp
  have h3 (θ : ℝ) : F (D (exp (θ * I))) ≠ 0 := by simpa only [h2] using h0 (θ / (2 * Real.pi))
  have h4 := sub_eq_integral_windingForm hU (w := fun q => c * F q) (contDiffOn_const.mul hF)
    (A := 0) contDiffOn_const hD hDU
    (ψ := fun θ => log c + Real.log ‖F (D (exp (θ * I)))‖ + 2 * Real.pi * φ (θ / (2 * Real.pi)) * I)
    (by
      refine (continuous_const.add (continuous_ofReal.comp (h1.norm.log fun θ =>
        norm_ne_zero_iff.2 (h3 θ)))).add ?_
      fun_prop) fun θ => ⟨h _ (norm_exp_ofReal_mul_I θ), by
        have h5 := hφF (θ / (2 * Real.pi))
        simp only [h2] at h5
        rw [exp_add, exp_add, exp_log hc, ← ofReal_exp, Real.exp_log (norm_pos_iff.2 (h3 θ)),
          mul_assoc, ← h5]⟩
  have h5 : exp ((2 * Real.pi : ℝ) * I) = exp ((0 : ℝ) * I) := by simp
  rw [h5, add_sub_add_left_eq_sub, div_self (by positivity), zero_div, ← sub_mul, ← mul_sub,
    ← ofReal_sub, hφm, mul_right_comm] at h4
  exact_mod_cast (mul_left_cancel₀ two_pi_I_ne_zero h4).symm


/-- **Thick curves for the standard structure** tend to the zeros of a polynomial. -/
theorem IsThickSequence.tendstoZeros (h : IsThickSequence J K R N ε Z τ)
    (hJ : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, ∀ u, J p u = I • u)
    (hT : TendstoGraph R Z τ y y')
    (hF : AnalyticOnNhd ℂ (rootProduct y) (ball 0 1 ×ˢ univ))
    (hi : ∀ n (D : ℂ → ℂ × ℂ), ContDiff ℝ ∞ D →
      MapsTo D (closedBall 0 1) (ball 0 1 ×ˢ ball 0 R) → (∀ z, ‖z‖ = 1 → D z ∉ Z n) →
        ∃ m : ℤ, ∫ z in ball 0 1, τ n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m) :
    TendstoZeros (ball 0 1 ×ˢ ball 0 R) Z τ (rootProduct y) := by
  have hVU : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R ⊆ ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ) :=
    prod_mono subset_rfl (subset_univ _)
  have hV2 : ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R ⊆ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R :=
    prod_mono (ball_subset_ball one_le_two) subset_rfl
  have hV : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R) := isOpen_ball.prod isOpen_ball
  have hU : IsOpen (ball (0 : ℂ) 1 ×ˢ (univ : Set ℂ)) := isOpen_ball.prod isOpen_univ
  refine ⟨hF.mono hVU, fun p _ => frequently_rootProduct_ne_zero y p, fun A hA hAU h0 =>
    hT.eventually_notMem hF.continuousOn hA hAU h0, fun D m hD hDW hm => ?_⟩
  have hFs : ContDiffOn ℝ ∞ (rootProduct y) (ball 0 1 ×ˢ univ) := fun q hq =>
    ((hF q hq).contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  -- a small distance from the boundary and from the zeros
  obtain ⟨ρ₁, hρ₁, h1⟩ := exists_lt_subset_ball
    (((isCompact_closedBall 0 1).image (continuous_fst.comp hD.continuous)).isClosed)
    (image_subset_iff.2 fun z hz => (hDW hz).1)
  obtain ⟨ρ₂, hρ₂, h2⟩ := exists_lt_subset_ball
    (((isCompact_closedBall 0 1).image (continuous_snd.comp hD.continuous)).isClosed)
    (image_subset_iff.2 fun z hz => (hDW hz).2)
  have hS : IsCompact (D '' sphere 0 1) := (isCompact_sphere 0 1).image hD.continuous
  obtain ⟨r, hr, h3⟩ := hS.exists_cthickening_subset_open
    ((hF.continuousOn.mono hVU).isOpen_inter_preimage hV (isOpen_ne (x := 0)))
    (image_subset_iff.2 fun z hz => ⟨hDW (sphere_subset_closedBall hz),
      ne_zero_of_hasWinding (f := fun z => rootProduct y (D z)) hm (mem_sphere_zero_iff_norm.1 hz)⟩)
  set A := cthickening r (D '' sphere 0 1)
  have hA : IsCompact A := hS.cthickening
  obtain ⟨c, hc, hcA⟩ : ∃ c > 0, ∀ p ∈ A, c ≤ ‖rootProduct y p‖ := by
    rcases A.eq_empty_or_nonempty with h0 | hne
    · exact ⟨1, one_pos, by simp [h0]⟩
    obtain ⟨p, hp, hpA⟩ := hA.exists_isMinOn hne
      (hF.continuousOn.norm.mono fun q hq => hVU (h3 hq).1)
    exact ⟨_, norm_pos_iff.2 (h3 hp).2, fun q hq => hpA hq⟩
  obtain ⟨d, hd, hdr, hd₁, hd₂, hdR⟩ : ∃ d > 0, d ≤ r ∧ ρ₁ + 2 * d ≤ 1 ∧ ρ₂ + 2 * d ≤ R ∧
      (1 + R) / 2 + d < R := by
    have := h.one_lt
    refine ⟨min (min r ((1 - ρ₁) / 2)) (min ((R - ρ₂) / 2) ((R - 1) / 4)), ?_, ?_, ?_, ?_, ?_⟩
    · refine lt_min (lt_min hr ?_) (lt_min ?_ ?_) <;> linarith
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · linarith [(min_le_left (min r ((1 - ρ₁) / 2)) (min ((R - ρ₂) / 2) ((R - 1) / 4))).trans
        (min_le_right _ _)]
    · linarith [(min_le_right (min r ((1 - ρ₁) / 2)) (min ((R - ρ₂) / 2) ((R - 1) / 4))).trans
        (min_le_left _ _)]
    · linarith [(min_le_right (min r ((1 - ρ₁) / 2)) (min ((R - ρ₂) / 2) ((R - 1) / 4))).trans
        (min_le_right _ _)]
  have h1' (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(D z).1‖ < ρ₁ :=
    mem_ball_zero_iff.1 (h1 ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩)
  have h2' (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖(D z).2‖ < ρ₂ :=
    mem_ball_zero_iff.1 (h2 ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩)
  have hqV (q : ℂ × ℂ) (hq : q ∈ closedBall 0 d) (z : ℂ) (hz : z ∈ closedBall 0 1) :
      q + D z ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) R := by
    rw [mem_closedBall_zero_iff] at hq hz
    exact ⟨mem_ball_zero_iff.2 ((norm_add_le q.1 (D z).1).trans_lt (by
        linarith [_root_.norm_fst_le q, h1' z hz])),
      mem_ball_zero_iff.2 ((norm_add_le q.2 (D z).2).trans_lt (by
        linarith [_root_.norm_snd_le q, h2' z hz]))⟩
  have hqA (q : ℂ × ℂ) (hq : q ∈ closedBall 0 d) (z : ℂ) (hz : ‖z‖ = 1) : q + D z ∈ A := by
    refine mem_cthickening_of_dist_le _ (D z) _ _ ⟨z, mem_sphere_zero_iff_norm.2 hz, rfl⟩ ?_
    rw [dist_eq_norm, add_sub_cancel_right]
    exact (mem_closedBall_zero_iff.1 hq).trans hdr
  obtain ⟨n₀, hn₀⟩ := h.exists_isNullSequence hJ hT hF (b := (1 + R) / 2) (by linarith [h.one_lt])
    (by linarith [h.one_lt])
  set σ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ := fun n =>
    windingForm (fun q => ((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y q) 0
  have hWs (n : ℕ) : ContDiffOn ℝ ∞ (fun q => ((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y q)
      (ball 0 1 ×ˢ univ) := contDiffOn_const.mul hFs
  have hσc (n : ℕ) : ContinuousOn (σ n) (ball 0 1 ×ˢ ball 0 R) :=
    (contDiffOn_windingForm hU (hWs n) (A := 0) contDiffOn_const).continuousOn.mono hVU
  have hτc (n : ℕ) : ContinuousOn (τ n) (ball 0 1 ×ˢ ball 0 R) :=
    (h.contDiffOn_form n).continuousOn.mono hV2
  have hfd (q : ℂ × ℂ) : fderiv ℝ (fun z => q + D z) = fderiv ℝ D :=
    funext fun z => fderiv_const_add q
  have hint {t : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (ht : ContinuousOn t (ball 0 1 ×ˢ ball 0 R))
      (q : ℂ × ℂ) (hq : q ∈ closedBall 0 d) :
      IntegrableOn (fun z => t (q + D z) ![fderiv ℝ D z 1, fderiv ℝ D z I]) (ball 0 1) := by
    have h1 (w : ℂ) : Continuous fun z => fderiv ℝ D z w :=
      (hD.continuous_fderiv (by simp)).clm_apply continuous_const
    refine IntegrableOn.mono_set (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1) ?_)
      ball_subset_closedBall
    refine (ht.comp (continuous_const.add hD.continuous).continuousOn (hqV q hq)).eval
      (Continuous.continuousOn ?_)
    exact continuous_pi fun i => by fin_cases i <;> exact h1 _
  -- integers for large n
  have hτi : ∀ᶠ n in atTop, ∀ q ∈ closedBall (0 : ℂ × ℂ) d, ∃ k : ℤ,
      ∫ z in ball 0 1, τ n (q + D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = k := by
    filter_upwards [hT.eventually_notMem hF.continuousOn hA (fun p hp => (h3 hp).1)
      fun p hp => (h3 hp).2] with n hn q hq
    have h4 := hi n (fun z => q + D z) (contDiff_const.add hD) (hqV q hq)
      fun z hz => hn _ (hqA q hq z hz)
    rwa [hfd] at h4
  have hlong : ∀ᶠ n : ℕ in atTop, ∀ p ∈ A,
      3 / 4 ≤ ‖((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y p‖ ^ 2 := by
    obtain ⟨k, hk⟩ := exists_nat_ge c⁻¹
    filter_upwards [eventually_ge_atTop k] with n hn p hp
    have h5 : ‖((n + n₀ : ℕ) + 1 : ℂ)‖ = (n + n₀ : ℕ) + 1 :=
      mod_cast Complex.norm_natCast (n + n₀ + 1)
    have h6 : c⁻¹ ≤ (n + n₀ : ℕ) + 1 := by
      have : (k : ℝ) ≤ (n + n₀ : ℕ) := Nat.cast_le.2 (by omega)
      linarith
    have h7 : 1 ≤ ‖((n + n₀ : ℕ) + 1 : ℂ) * rootProduct y p‖ := by
      rw [norm_mul, h5]
      exact (inv_mul_cancel₀ hc.ne').symm.trans_le
        (mul_le_mul h6 (hcA p hp) hc.le (by positivity))
    nlinarith
  have hσi : ∀ᶠ n in atTop, ∀ q ∈ closedBall (0 : ℂ × ℂ) d, ∃ k : ℤ,
      ∫ z in ball 0 1, σ n (q + D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = k := by
    filter_upwards [hlong] with n hn q hq
    have h4 := exists_int_eq_integral_windingForm hU (hWs n) (A := 0) contDiffOn_const
      (D := fun z => q + D z) (contDiff_const.add hD) (fun z hz => hVU (hqV q hq z hz))
      fun z hz => hn _ (hqA q hq z hz)
    rwa [hfd] at h4
  have h0 : (0 : ℂ × ℂ) ∈ closedBall (0 : ℂ × ℂ) d := mem_closedBall_self hd.le
  have key := hn₀.tendsto_integral_disc hD hd hdR (fun z hz => ⟨by linarith [h1' z hz],
    by linarith [h2' z hz]⟩) (by
      filter_upwards [hτi, hσi] with n h5 h6 q hq
      have h7 (q : ℂ × ℂ) (hq : q ∈ closedBall 0 d) := integral_sub (hint (hτc n) q hq)
        (hint (hσc n) q hq)
      have h8 := h7 0 h0
      simp only [zero_add] at h8
      refine (h7 q hq).trans (Eq.trans ?_ h8.symm)
      rw [setIntegral_translate_eq (hτc n) hD hd.le hqV h5 hq,
        setIntegral_translate_eq (hσc n) hD hd.le hqV h6 hq])
  filter_upwards [hτi, hlong, key.eventually_lt_const one_pos,
    key.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)] with n h5 h6 h7 h8
  obtain ⟨k, hk⟩ := h5 0 h0
  have h9 := integral_windingForm_of_hasWinding hU hFs hD (fun z hz => hVU (hDW hz)) hm
    (c := ((n + n₀ : ℕ) + 1 : ℂ)) (Nat.cast_add_one_ne_zero (n + n₀)) fun z hz => by
      have := hqA 0 h0 z hz
      rw [zero_add] at this
      exact h6 _ this
  have h10 := integral_sub (hint (hτc n) 0 h0) (hint (hσc n) 0 h0)
  simp only [zero_add] at h10 hk
  rw [hk, show ∫ z in ball 0 1, σ n (D z) ![fderiv ℝ D z 1, fderiv ℝ D z I] = m from h9] at h10
  change ∫ z in ball 0 1, (τ n (D z) - σ n (D z)) ![fderiv ℝ D z 1, fderiv ℝ D z I] < 1 at h7
  change -1 < ∫ z in ball 0 1, (τ n (D z) - σ n (D z)) ![fderiv ℝ D z 1, fderiv ℝ D z I] at h8
  simp only [ContinuousAlternatingMap.sub_apply, h10] at h7 h8
  rw [hk]
  have h11 : k - m < 1 := by exact_mod_cast h7
  have h12 : -1 < k - m := by exact_mod_cast h8
  exact_mod_cast (by omega : k = m)

end EmbeddedContact
