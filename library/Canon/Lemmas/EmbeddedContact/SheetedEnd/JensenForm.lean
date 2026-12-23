/-
The form in Jensen's inequality for the distances between the values of a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.PairForm

/-!
# The form in Jensen's inequality

Near a closed orbit a holomorphic curve is a function with several values. The sum of the
differentials of the arguments of the differences of the values, cut off where the differences are
small and at large heights, is a form whose exterior derivative bounds the energy of the distances.

## Main definition

* `EmbeddedContact.Ends.jensenForm K R T x u u'`: the form at `x`, for the values `u` and their
  derivatives `u'`.

## Main results

* `EmbeddedContact.Ends.IsSheeted.exists_jensenForm`: its exterior derivative.
* `EmbeddedContact.Ends.IsTubeStructure.exists_norm_jensenForm_le`: its size.
-/

open Complex Filter Topology Function
open scoped ContDiff

noncomputable section

namespace EmbeddedContact.Ends

variable {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ}

/-- The primitive of the smooth transition function. -/
def ramp (u : ℝ) : ℝ := ∫ v in (0 : ℝ)..u, Real.smoothTransition v

theorem hasDerivAt_ramp (u : ℝ) : HasDerivAt ramp (Real.smoothTransition u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (Real.smoothTransition.continuous.intervalIntegrable _ _)
    (Real.smoothTransition.continuous.stronglyMeasurableAtFilter _ _)
    Real.smoothTransition.continuous.continuousAt

theorem ramp_of_nonpos {u : ℝ} (hu : u ≤ 0) : ramp u = 0 := by
  rw [ramp, intervalIntegral.integral_congr (g := fun _ => 0) fun v hv => ?_]
  · simp
  · rw [Set.uIcc_of_ge hu] at hv
    exact Real.smoothTransition.zero_of_nonpos hv.2

theorem abs_ramp_le {u b : ℝ} (hb : 0 ≤ b) (hu : u ≤ b) : |ramp u| ≤ b := by
  rcases le_total u 0 with h | h
  · rwa [ramp_of_nonpos h, abs_zero]
  · have h1 : ‖ramp u‖ ≤ 1 * |u - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun v _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg v)]
        exact Real.smoothTransition.le_one v
    rw [one_mul, sub_zero, abs_of_nonneg h] at h1
    exact h1.trans hu

theorem deriv_smoothTransition_of_one_le {u : ℝ} (hu : 1 ≤ u) :
    deriv Real.smoothTransition u = 0 :=
  IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => by
    rw [Real.smoothTransition.one_of_one_le hu]
    exact Real.smoothTransition.le_one s)

/-- The first two derivatives of the smooth transition function are bounded. -/
theorem exists_abs_deriv_smoothTransition_le : ∃ M, 0 ≤ M ∧ ∀ u,
    |deriv Real.smoothTransition u| ≤ M ∧ |deriv (deriv Real.smoothTransition) u| ≤ M := by
  have hc : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) := hc.deriv'
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine .of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun u hu => ?_
    exact ⟨le_of_not_ge fun h => hu (deriv_smoothTransition_of_nonpos h),
      le_of_not_ge fun h => hu (deriv_smoothTransition_of_one_le h)⟩
  obtain ⟨M₁, h₁⟩ := hs.exists_bound_of_continuous hd.continuous
  obtain ⟨M₂, h₂⟩ := hs.deriv.exists_bound_of_continuous (hd.continuous_deriv (by simp))
  exact ⟨max M₁ M₂, le_max_of_le_left ((norm_nonneg _).trans (h₁ 0)), fun u =>
    ⟨(h₁ u).trans (le_max_left _ _), (h₂ u).trans (le_max_right _ _)⟩⟩

variable {n : ℕ}

/-- The form whose exterior derivative bounds the energy of the distances. -/
def jensenForm (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (R T : ℝ) (x : ℝ × ℝ) (u : Fin n → ℂ)
    (u' : Fin n → ℝ × ℝ →L[ℝ] ℂ) : ℝ × ℝ →L[ℝ] ℝ :=
  ∑ q ∈ Finset.univ.offDiag, pairForm K (fun s => 1 - Real.smoothTransition (s / T - 1))
    (fun s => -(deriv Real.smoothTransition (s / T - 1) / T))
    (fun r => Real.smoothTransition (1 + (r + R) / T)) (fun r => T * ramp (1 + (r + R) / T))
    x (u q.1) (u q.2) (u' q.1) (u' q.2)

/-- The form does not depend on the order of the values. -/
theorem jensenForm_perm (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (R T : ℝ) (x : ℝ × ℝ)
    (u : Fin n → ℂ) (u' : Fin n → ℝ × ℝ →L[ℝ] ℂ) (σ : Equiv.Perm (Fin n)) :
    jensenForm K R T x (fun i => u (σ i)) (fun i => u' (σ i)) = jensenForm K R T x u u' :=
  Finset.sum_equiv (σ.prodCongr σ) (by simp) fun q _ => rfl

theorem separationEnergy_eq (R T : ℝ) (y : ℝ × ℝ → Fin n → ℂ)
    (y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ) (x : ℝ × ℝ) : separationEnergy R T y y' x =
      ∑ q ∈ Finset.univ.offDiag, T⁻¹ * deriv Real.smoothTransition
        (1 + (Real.log ‖y x q.1 - y x q.2‖ + R) / T) *
          (‖y' x q.1 - y' x q.2‖ / ‖y x q.1 - y x q.2‖) ^ 2 := by
  rw [separationEnergy, ← Finset.sum_product', Finset.univ_product_univ]
  refine (Finset.sum_subset (Finset.subset_univ _) fun q _ hq => ?_).symm
  have : q.1 = q.2 := by simpa using hq
  simp [this]

/-- The estimate of the terms of lower order. -/
theorem jensen_error {A c g a'' a' r κ C M R T S V l v N : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hT : 0 < T) (hA1 : A ≤ 1) (hg0 : 0 ≤ g) (hg : g ≤ M) (ha'' : |a''| ≤ M)
    (ha' : |a'| ≤ M) (hr : |r| ≤ 1 + R) (hκ : |κ| ≤ 1) (hS : 0 ≤ S) (hl0 : 0 ≤ l) (hl : l ^ 2 ≤ S)
    (hv0 : 0 ≤ v) (hv : v ≤ V) : c * (A * (T⁻¹ * g * N)) -
      5 * (C * M) * (1 + R) * (T⁻¹ * (1 + S) + V) ≤
    A * (T⁻¹ * g) * (c * N - C * (1 + l) ^ 2) - |-(a'' / T / T)| * |T * r| * C -
      |-(a' / T)| * |κ| * (C * (1 + l)) - |-(a' / T)| * |T * r| * (C * v) := by
  have hsq : (1 + l) ^ 2 ≤ 2 * (1 + S) := by linarith [sq_nonneg (1 - l)]
  have hlin : 1 + l ≤ 2 * (1 + S) := by linarith [sq_nonneg (1 - l)]
  have b1 : A * (T⁻¹ * g) * (C * (1 + l) ^ 2) ≤ 1 * (T⁻¹ * M) * (C * (2 * (1 + S))) := by gcongr
  have b2 : |-(a'' / T / T)| * |T * r| * C ≤ M / T / T * (T * (1 + R)) * C := by
    rw [abs_neg, abs_div, abs_div, abs_mul, abs_of_pos hT]
    gcongr
  have b3 : |-(a' / T)| * |κ| * (C * (1 + l)) ≤ M / T * 1 * (C * (2 * (1 + S))) := by
    rw [abs_neg, abs_div, abs_of_pos hT]
    gcongr
  have b4 : |-(a' / T)| * |T * r| * (C * v) ≤ M / T * (T * (1 + R)) * (C * V) := by
    rw [abs_neg, abs_div, abs_mul, abs_of_pos hT]
    gcongr
  have e2 : M / T / T * (T * (1 + R)) * C = (1 + R) * (C * M * T⁻¹) := by field_simp
  have e3 : M / T * 1 * (C * (2 * (1 + S))) = 2 * (C * M * T⁻¹ * (1 + S)) := by field_simp
  have e4 : M / T * (T * (1 + R)) * (C * V) = (1 + R) * (C * M * V) := by field_simp
  rw [e2] at b2
  rw [e3] at b3
  rw [e4] at b4
  have p0 : 0 ≤ C * M * T⁻¹ := by positivity
  have p1 := mul_nonneg p0 hS
  have p2 := mul_nonneg p0 hR
  have p3 := mul_nonneg p1 hR
  have p4 : 0 ≤ C * M * V := mul_nonneg (by positivity) (hv0.trans hv)
  have p5 := mul_nonneg p4 hR
  linarith

/-- The exterior derivative of the form bounds the energy of the distances, for sheets. -/
theorem IsFibredTube.exists_jensenForm_sheets (hK : IsFibredTube K) (n : ℕ) : ∃ C c, 0 ≤ C ∧ 0 < c ∧
    ∀ {f : Fin n → ℝ × ℝ → ℂ} {x : ℝ × ℝ}, (∀ i, ContDiffAt ℝ ∞ (f i) x) →
      (Injective fun i => f i x) → (∀ i, ‖f i x‖ ≤ 1 / 2) →
      (∀ i, IsComplexSlope K (x.2, f i x) (fderiv ℝ (f i) x)) → ∀ {R T : ℝ}, 0 ≤ R → 1 ≤ T →
      let β := fun x => jensenForm K R T x (fun i => f i x) (fun i => fderiv ℝ (f i) x)
      ContDiffAt ℝ 1 β x ∧
      c * ((1 - Real.smoothTransition (x.1 / T - 1)) * ∑ q ∈ Finset.univ.offDiag,
          T⁻¹ * deriv Real.smoothTransition (1 + (Real.log ‖f q.1 x - f q.2 x‖ + R) / T) *
          (‖fderiv ℝ (f q.1) x - fderiv ℝ (f q.2) x‖ / ‖f q.1 x - f q.2 x‖) ^ 2) -
          C * (1 + R) * (T⁻¹ * (1 + ∑ i, ‖fderiv ℝ (f i) x‖ ^ 2) +
            ∑ i, (‖f i x‖ + ‖fderiv ℝ (f i) x‖)) ≤
        fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0) := by
  obtain ⟨C, c, hC, hc, h⟩ := hK.exists_pairForm (1 / 2)
  obtain ⟨M, hM, hM'⟩ := exists_abs_deriv_smoothTransition_le
  refine ⟨(Finset.univ.offDiag : Finset (Fin n × Fin n)).card * (5 * (C * M)), c,
    by positivity, hc, fun {f x} hf hi hx hL {R T} hR hT => ?_⟩
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  have hκ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : ContDiff ℝ ∞ (deriv Real.smoothTransition) := hκ.deriv'
  have hs (s : ℝ) : HasDerivAt (fun s => s / T - 1) (1 / T) s :=
    ((hasDerivAt_id s).div_const T).sub_const 1
  have hr (r : ℝ) : HasDerivAt (fun r => 1 + (r + R) / T) (1 / T) r :=
    (((hasDerivAt_id r).add_const R).div_const T).const_add 1
  have ha (s : ℝ) : HasDerivAt (fun s => 1 - Real.smoothTransition (s / T - 1))
      (-(deriv Real.smoothTransition (s / T - 1) / T)) s :=
    (((hκ.differentiable (by simp) _).hasDerivAt.comp s (hs s)).const_sub 1).congr_deriv (by ring)
  have ha' (s : ℝ) : HasDerivAt (fun s => -(deriv Real.smoothTransition (s / T - 1) / T))
      (-(deriv (deriv Real.smoothTransition) (s / T - 1) / T / T)) s :=
    (((hd.differentiable (by simp) _).hasDerivAt.comp s (hs s)).div_const T).neg.congr_deriv
      (by ring)
  have hG₁ (r : ℝ) : HasDerivAt (fun r => Real.smoothTransition (1 + (r + R) / T))
      (T⁻¹ * deriv Real.smoothTransition (1 + (r + R) / T)) r :=
    ((hκ.differentiable (by simp) _).hasDerivAt.comp r (hr r)).congr_deriv (by ring)
  have hG₂ (r : ℝ) : HasDerivAt (fun r => T * ramp (1 + (r + R) / T))
      (Real.smoothTransition (1 + (r + R) / T)) r :=
    (((hasDerivAt_ramp _).comp r (hr r)).const_mul T).congr_deriv (by field_simp)
  have hpair (q : Fin n × Fin n) (hq : q ∈ Finset.univ.offDiag) := h ha ha' hG₁ hG₂
    (by
      have := (hd.continuous_deriv (by simp))
      fun_prop)
    (by
      have := hd.continuous
      fun_prop) (hf q.1) (hf q.2) (hx q.1) (hx q.2) (hi.ne (by simpa using hq)) (hL q.1) (hL q.2)
    (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (mul_nonneg (by positivity) (deriv_smoothTransition_nonneg _))
  refine ⟨ContDiffAt.sum fun q hq => (hpair q hq).1, ?_⟩
  set S := ∑ i, ‖fderiv ℝ (f i) x‖ ^ 2 with hS
  set V := ∑ i, (‖f i x‖ + ‖fderiv ℝ (f i) x‖) with hV
  have hS0 : 0 ≤ S := by positivity
  have hV0 : 0 ≤ V := by positivity
  have hlow (q : Fin n × Fin n) (hq : q ∈ Finset.univ.offDiag) :
      c * ((1 - Real.smoothTransition (x.1 / T - 1)) * (T⁻¹ * deriv Real.smoothTransition
        (1 + (Real.log ‖f q.1 x - f q.2 x‖ + R) / T) *
        (‖fderiv ℝ (f q.1) x - fderiv ℝ (f q.2) x‖ / ‖f q.1 x - f q.2 x‖) ^ 2)) -
      5 * (C * M) * (1 + R) * (T⁻¹ * (1 + S) + V) ≤
      fderiv ℝ (fun x => pairForm K (fun s => 1 - Real.smoothTransition (s / T - 1))
        (fun s => -(deriv Real.smoothTransition (s / T - 1) / T))
        (fun r => Real.smoothTransition (1 + (r + R) / T)) (fun r => T * ramp (1 + (r + R) / T))
        x (f q.1 x) (f q.2 x) (fderiv ℝ (f q.1) x) (fderiv ℝ (f q.2) x)) x (1, 0) (0, 1) -
      fderiv ℝ (fun x => pairForm K (fun s => 1 - Real.smoothTransition (s / T - 1))
        (fun s => -(deriv Real.smoothTransition (s / T - 1) / T))
        (fun r => Real.smoothTransition (1 + (r + R) / T)) (fun r => T * ramp (1 + (r + R) / T))
        x (f q.1 x) (f q.2 x) (fderiv ℝ (f q.1) x) (fderiv ℝ (f q.2) x)) x (0, 1) (1, 0) := by
    refine le_trans ?_ (hpair q hq).2
    have hl0 : Real.log ‖f q.1 x - f q.2 x‖ ≤ 0 := by
      refine Real.log_nonpos (norm_nonneg _) ((norm_sub_le _ _).trans ?_)
      linarith [hx q.1, hx q.2]
    refine jensen_error hC hM hR hT0
      (sub_le_self _ (Real.smoothTransition.nonneg _)) (deriv_smoothTransition_nonneg _)
      ((le_abs_self _).trans (hM' _).1) (hM' _).2 (hM' _).1 (abs_ramp_le (by linarith) ?_)
      (abs_le.2 ⟨(neg_nonpos.2 zero_le_one).trans (Real.smoothTransition.nonneg _),
        Real.smoothTransition.le_one _⟩) hS0 (norm_nonneg _)
      (Finset.single_le_sum (f := fun i => ‖fderiv ℝ (f i) x‖ ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ q.2)) (by positivity)
      (Finset.single_le_sum (f := fun i => ‖f i x‖ + ‖fderiv ℝ (f i) x‖)
        (fun i _ => by positivity) (Finset.mem_univ q.1))
    have : (Real.log ‖f q.1 x - f q.2 x‖ + R) / T ≤ R := by
      rw [div_le_iff₀ hT0]
      nlinarith
    linarith
  have hsum : ∀ v w : ℝ × ℝ, fderiv ℝ (fun x => jensenForm K R T x (fun i => f i x)
      (fun i => fderiv ℝ (f i) x)) x v w = ∑ q ∈ Finset.univ.offDiag,
      fderiv ℝ (fun x => pairForm K (fun s => 1 - Real.smoothTransition (s / T - 1))
        (fun s => -(deriv Real.smoothTransition (s / T - 1) / T))
        (fun r => Real.smoothTransition (1 + (r + R) / T)) (fun r => T * ramp (1 + (r + R) / T))
        x (f q.1 x) (f q.2 x) (fderiv ℝ (f q.1) x) (fderiv ℝ (f q.2) x)) x v w := fun v w => by
    have h1 := fderiv_fun_sum (fun q hq => (hpair q hq).1.differentiableAt one_ne_zero)
    refine (congrArg (fun B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ => B v w) h1).trans ?_
    simp only [sum_apply]
  rw [hsum, hsum, ← Finset.sum_sub_distrib]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hlow)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

variable {s₀ : ℝ} {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

/-- The exterior derivative of the form bounds the energy of the distances. -/
theorem IsSheeted.exists_jensenForm (hK : IsFibredTube K) (h : IsSheeted K s₀ y y') : ∃ C c, 0 ≤ C ∧
    0 < c ∧ ∀ {x : ℝ × ℝ}, s₀ < x.1 → Injective (y x) → (∀ i, ‖y x i‖ ≤ 1 / 2) →
      ∀ {R T : ℝ}, 0 ≤ R → 1 ≤ T → let β := fun x => jensenForm K R T x (y x) (y' x)
      ContDiffAt ℝ 1 β x ∧
      c * ((1 - Real.smoothTransition (x.1 / T - 1)) * separationEnergy R T y y' x) -
          C * (1 + R) * (T⁻¹ * (1 + ∑ i, ‖y' x i‖ ^ 2) + ∑ i, (‖y x i‖ + ‖y' x i‖)) ≤
        fderiv ℝ β x (1, 0) (0, 1) - fderiv ℝ β x (0, 1) (1, 0) := by
  obtain ⟨C, c, hC, hc, hf⟩ := hK.exists_jensenForm_sheets n
  refine ⟨C, c, hC, hc, fun {x} hx hi hy {R T} hR hT => ?_⟩
  obtain ⟨f, hfx, hfi, hfL, hΦ⟩ := h.exists_localSheets hx hi
  have hβ := hΦ (fun v w x => jensenForm K R T x v w) fun σ v w =>
    funext fun x => jensenForm_perm K R T x v w σ
  have h1 := (hΦ (fun v _ _ => ∀ i, ‖v i‖ ≤ 1 / 2) fun σ v w => funext fun _ =>
    propext (σ.surjective.forall (p := fun i => ‖v i‖ ≤ 1 / 2)).symm).self_of_nhds
  have h2 := (hΦ (fun _ w _ => ∑ i, ‖w i‖ ^ 2) fun σ v w => funext fun _ =>
    Equiv.sum_comp σ fun i => ‖w i‖ ^ 2).self_of_nhds
  have h3 := (hΦ (fun v w _ => ∑ i, (‖v i‖ + ‖w i‖)) fun σ v w => funext fun _ =>
    Equiv.sum_comp σ fun i => ‖v i‖ + ‖w i‖).self_of_nhds
  have h4 := (hΦ (fun v w _ => ∑ q ∈ Finset.univ.offDiag, T⁻¹ * deriv Real.smoothTransition
    (1 + (Real.log ‖v q.1 - v q.2‖ + R) / T) * (‖w q.1 - w q.2‖ / ‖v q.1 - v q.2‖) ^ 2)
      fun σ v w => funext fun _ => Finset.sum_equiv (σ.prodCongr σ) (by simp)
        fun q _ => rfl).self_of_nhds
  obtain ⟨h5, h6⟩ := hf hfx hfi (h1.mp hy) hfL hR hT
  refine ⟨h5.congr_of_eventuallyEq hβ, ?_⟩
  beta_reduce at h2 h3 h4
  rw [hβ.fderiv_eq, separationEnergy_eq, h2, h3, h4]
  exact h6

/-- The form is bounded by the derivatives of the values. -/
theorem IsTubeStructure.exists_norm_jensenForm_le (hK : IsTubeStructure K) (n : ℕ) {R T : ℝ}
    (hR : 0 ≤ R) (hT : 1 ≤ T) : ∃ C, 0 ≤ C ∧ ∀ (x : ℝ × ℝ) (u : Fin n → ℂ)
      (u' : Fin n → ℝ × ℝ →L[ℝ] ℂ), (∀ i, ‖u i‖ ≤ 1 / 2) →
      ‖jensenForm K R T x u u'‖ ≤ C * (1 + ∑ i, ‖u' i‖) := by
  obtain ⟨M, hM, hM'⟩ := exists_abs_deriv_smoothTransition_le
  obtain ⟨C, hC, hC'⟩ := hK.exists_fderiv_heightForm_le (1 / 2)
  have hT0 : 0 < T := zero_lt_one.trans_le hT
  refine ⟨(Finset.univ.offDiag : Finset (Fin n × Fin n)).card *
    (2 * Real.exp (R + T) + M / T * (T * (1 + R)) * C), by positivity, fun x u u' hu => ?_⟩
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun q _ => ?_
  have hS0 : 0 ≤ ∑ i, ‖u' i‖ := by positivity
  have h1 := smoothTransition_mul_div_le (R := R) hT0 (u q.1 - u q.2)
    (norm_nonneg (u' q.1 - u' q.2))
  have h2 (i : Fin n) : ‖u' i‖ ≤ ∑ i, ‖u' i‖ :=
    Finset.single_le_sum (f := fun i => ‖u' i‖) (fun i _ => norm_nonneg _) (Finset.mem_univ i)
  have h3 : Real.log ‖u q.1 - u q.2‖ ≤ 0 :=
    Real.log_nonpos (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hu q.1, hu q.2]))
  have h4 : |ramp (1 + (Real.log ‖u q.1 - u q.2‖ + R) / T)| ≤ 1 + R := by
    refine abs_ramp_le (by linarith) ?_
    have : (Real.log ‖u q.1 - u q.2‖ + R) / T ≤ R := by
      rw [div_le_iff₀ hT0]
      nlinarith
    linarith
  have h5 : Real.exp (R + T) * ‖u' q.1 - u' q.2‖ ≤ Real.exp (R + T) * (2 * ∑ i, ‖u' i‖) := by
    gcongr
    exact (norm_sub_le _ _).trans (by linarith [h2 q.1, h2 q.2])
  have hκ := Real.smoothTransition.nonneg (1 + (Real.log ‖u q.1 - u q.2‖ + R) / T)
  calc _ ≤ 1 * (Real.smoothTransition (1 + (Real.log ‖u q.1 - u q.2‖ + R) / T) *
          (‖u' q.1 - u' q.2‖ / ‖u q.1 - u q.2‖)) + M / T * (T * (1 + R)) * C := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hκ, mul_assoc,
            abs_of_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one _))]
          gcongr
          · exact sub_le_self _ (Real.smoothTransition.nonneg _)
          · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
            rw [imCLM_norm, one_mul, norm_smul, norm_inv, inv_mul_eq_div]
        · rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
            abs_of_pos hT0]
          gcongr
          · exact (hM' _).1
          · exact (hC' x.2 (u q.1) (hu q.1)).1
    _ ≤ _ := by
        have h6 : 0 ≤ M / T * (T * (1 + R)) * C := by positivity
        have h7 := mul_nonneg h6 hS0
        have h8 := Real.exp_nonneg (R + T)
        linarith

/-- The form on slices on which the distances are not small. -/
theorem jensenForm_of_le {R T : ℝ} (hT : 0 < T) {x : ℝ × ℝ} (hx : x.1 ≤ T) {u : Fin n → ℂ}
    {u' : Fin n → ℝ × ℝ →L[ℝ] ℂ} (h : ∀ i j, i ≠ j → -R ≤ Real.log ‖u i - u j‖) :
    jensenForm K R T x u u' = ∑ q ∈ Finset.univ.offDiag,
      imCLM.comp ((u q.1 - u q.2)⁻¹ • (u' q.1 - u' q.2)) := by
  have h1 : x.1 / T - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one hT]
    exact hx
  refine Finset.sum_congr rfl fun q hq => ?_
  have h2 : 0 ≤ (Real.log ‖u q.1 - u q.2‖ + R) / T :=
    div_nonneg (by linarith [h q.1 q.2 (by simpa using hq)]) hT.le
  simp only [pairForm, Real.smoothTransition.zero_of_nonpos h1,
    deriv_smoothTransition_of_nonpos h1,
    Real.smoothTransition.one_of_one_le (le_add_of_nonneg_right h2)]
  simp

/-- The form vanishes at large heights. -/
theorem jensenForm_of_ge {R T : ℝ} (hT : 0 < T) {x : ℝ × ℝ} (hx : 2 * T ≤ x.1) (u : Fin n → ℂ)
    (u' : Fin n → ℝ × ℝ →L[ℝ] ℂ) : jensenForm K R T x u u' = 0 := by
  have h1 : 1 ≤ x.1 / T - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hT]
    linarith
  refine Finset.sum_eq_zero fun q hq => ?_
  simp [pairForm, Real.smoothTransition.one_of_one_le h1, deriv_smoothTransition_of_one_le h1]

end EmbeddedContact.Ends
