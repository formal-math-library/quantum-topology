/-
Sums of terms over separated sets, and covectors in a gauge.
-/
import Canon.Lemmas.ContactOpenBook.Count
import Canon.Lemmas.ContactOpenBook.PeakDeriv

/-!
# Sections

A sum of terms over a `1 / √k`-separated set of centres sees `O(ℓ³)` of them near each point, so
its bounds are polynomial in `ℓ`.  In the gauge of a point `q` the restriction of its
differential to the contact planes near `q` is bounded by `√k` and Lipschitz with constant `k`.

## Main results

* `ContactOpenBook.Ambient.Bounds.exists_isScaledBound_sumTerms`: the bound at the scale.
* `ContactOpenBook.Ambient.Bounds.exists_antiholo_sumTerms`: the antiholomorphic part.
* `ContactOpenBook.Ambient.Bounds.exists_planeDeriv_bounds`: the differential along the planes.
-/

open scoped ContDiff ComplexConjugate Topology
open Set Metric

noncomputable section

namespace ContactOpenBook.Ambient

variable {N : ℕ} (A : Ambient N)

/-- The sum of the terms with coefficients `c` over the centres `P`. -/
def sumTerms (k ℓ : ℝ) (P : Finset (Space N)) (c : Space N → ℂ × ℂ) (y : Space N) : ℂ :=
  ∑ p ∈ P, A.term k ℓ p (c p) y

/-- The differential of the phase. -/
def phaseDeriv (q y : Space N) : Space N →L[ℝ] ℝ :=
  A.a q + (2 : ℝ)⁻¹ • (fderiv ℝ A.a q (y - q) + (fderiv ℝ A.a q).flip (y - q))

/-- In the gauge of `q`, the differential along the contact plane of the function with values `f`
and differential `f'` in this gauge. -/
def planeDeriv (k : ℝ) (q : Space N) (f : Space N → ℂ) (y : Space N) : Space N →L[ℝ] ℂ :=
  (fderiv ℝ f y + (k • (A.phaseDeriv q y)).smulRight (Complex.I * f y)).comp (A.proj y)

/-- The sum of terms is smooth. -/
theorem contDiff_sumTerms (k ℓ : ℝ) (P : Finset (Space N)) (c : Space N → ℂ × ℂ) :
    ContDiff ℝ ∞ (A.sumTerms k ℓ P c) :=
  ContDiff.sum fun p _ => A.contDiff_term k ℓ p (c p)

/-- The phase has the differential `phaseDeriv`. -/
theorem hasFDerivAt_phase (q y : Space N) : HasFDerivAt (A.phase q) (A.phaseDeriv q y) y := by
  have hh : HasFDerivAt (fun z : Space N => z - q) (ContinuousLinearMap.id ℝ (Space N)) y :=
    (hasFDerivAt_id y).sub_const q
  have h : HasFDerivAt (A.phase q) _ y := ((A.a q).hasFDerivAt.comp y hh).add
    (((((fderiv ℝ A.a q).hasFDerivAt.comp y hh).clm_apply hh)).mul_const ((2 : ℝ)⁻¹))
  exact h.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [phaseDeriv])

/-- The projection to the planes has its image in the kernel of the form. -/
theorem a_proj {y : Space N} (hy : y ∈ A.carrier) (v : Space N) : A.a y (A.proj y v) = 0 := by
  simp [proj, (A.reeb_spec hy).2.1]

/-- The projection to the planes fixes the plane. -/
theorem proj_eq {y e : Space N} (hT : A.T y e = e) (ha : A.a y e = 0) : A.proj y e = e := by
  simp [proj, hT, ha]

/-- The differential of a gauged function, restricted to the plane. -/
theorem planeDeriv_gauge (k : ℝ) (q : Space N) {S : Space N → ℂ} {y : Space N}
    (hS : DifferentiableAt ℝ S y) :
    A.planeDeriv k q (A.gauge k q S) y =
      Complex.exp (-((k * A.phase q y : ℝ) : ℂ) * Complex.I) •
        (fderiv ℝ S y).comp (A.proj y) := by
  have h : HasFDerivAt (A.gauge k q S) _ y :=
    (((Complex.ofRealCLM.hasFDerivAt.comp y ((A.hasFDerivAt_phase q y).const_mul k)).neg.mul_const
      Complex.I).cexp).mul hS.hasFDerivAt
  rw [planeDeriv, h.fderiv]
  ext v
  simp [gauge]
  ring

/-- Terms centred far from `q` vanish near `q`. -/
theorem term_eqOn_zero {k ℓ : ℝ} (hk : 0 < k) (hℓ : 2 ≤ ℓ) {p q : Space N}
    (h : ¬‖p - q‖ ≤ 3 * ℓ / √k) (c : ℂ × ℂ) :
    EqOn (A.term k ℓ p c) 0 (ball q (2 / √k)) := fun y hy => by
  refine A.term_eq_zero (by linarith) ?_ c
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  have h1 : 3 * ℓ < ‖p - q‖ * √k := (div_lt_iff₀ hs).1 (not_le.1 h)
  have h2 : ‖y - q‖ * √k < 2 := (lt_div_iff₀ hs).1 (by rwa [← dist_eq_norm, ← mem_ball])
  have h3 : ‖p - q‖ ≤ ‖y - p‖ + ‖y - q‖ := by
    calc ‖p - q‖ = ‖(y - q) - (y - p)‖ := by rw [sub_sub_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (by rw [add_comm])
  have h4 : 2 * ℓ ≤ ‖y - p‖ * √k := by nlinarith
  calc 4 * ℓ ^ 2 = (2 * ℓ) ^ 2 := by ring
    _ ≤ (‖y - p‖ * √k) ^ 2 := pow_le_pow_left₀ (by linarith) h4 2
    _ = k * ‖y - p‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hk.le]; ring

/-- Near `q` only the centres near `q` matter. -/
theorem sumTerms_eqOn {k ℓ : ℝ} (hk : 0 < k) (hℓ : 2 ≤ ℓ) (P : Finset (Space N))
    (c : Space N → ℂ × ℂ) (q : Space N) :
    EqOn (A.sumTerms k ℓ P c) (A.sumTerms k ℓ {p ∈ P | ‖p - q‖ ≤ 3 * ℓ / √k} c)
      (ball q (2 / √k)) := fun y hy => by
  simp only [sumTerms]
  rw [Finset.sum_filter_of_ne fun p _ hne => ?_]
  by_contra hp
  exact hne (A.term_eqOn_zero hk hℓ hp (c p) hy)

namespace Bounds

variable {A} {C δ : ℝ} (hB : A.Bounds C δ)
include hB

/-- A separated set has `O(ℓ³)` points in a ball of radius `m ℓ / √k`. -/
theorem card_filter_le {k ℓ m : ℝ} (hk : 0 < k) (hℓ : 1 ≤ ℓ) (hm : 1 ≤ m)
    (hsmall : m * ℓ / √k ≤ δ / 2) {P : Finset (Space N)} (hP : ↑P ⊆ A.carrier)
    (hsep : ∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → 1 / √k ≤ ‖z - z'‖) {q : Space N} (hq : q ∈ A.carrier) :
    (({p ∈ P | ‖p - q‖ ≤ m * ℓ / √k}.card : ℕ) : ℝ) ≤ (147 * C ^ 4 * m * ℓ) ^ 3 := by
  have hs : 0 < √k := Real.sqrt_pos.2 hk
  refine (hB.card_le_of_separated hq (one_div_pos.2 hs) (by positivity) hsmall
    (s := {p ∈ P | ‖p - q‖ ≤ m * ℓ / √k}) (fun z hz => ?_) fun z hz z' hz' => ?_).trans ?_
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
    exact ⟨hP h1, h2⟩
  · exact hsep z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1
  · have h1 : 1 ≤ C ^ 4 * m * ℓ :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB.one_le) hm) hℓ
    have h0 : 0 ≤ C ^ 4 := pow_nonneg (le_trans zero_le_one hB.one_le) 4
    refine pow_le_pow_left₀ (by positivity) ?_ 3
    rw [show 144 * C ^ 4 * (m * ℓ / √k) / (1 / √k) = 144 * (C ^ 4 * m * ℓ) by field_simp]
    linarith

/-- **Sums of terms are bounded at the scale.** -/
theorem exists_isScaledBound_sumTerms :
    ∃ K, 1 ≤ K ∧ ∀ k ℓ : ℝ, 1 ≤ k → 2 ≤ ℓ → 12 * ℓ / √k ≤ δ → ∀ P : Finset (Space N),
        ↑P ⊆ A.carrier →
      (∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → 1 / √k ≤ ‖z - z'‖) → ∀ (c : Space N → ℂ × ℂ) (W : ℝ),
      (∀ p ∈ P, ‖c p‖ ≤ W) → 0 ≤ W → ∀ q ∈ A.carrier,
        IsScaledBound k (K * ℓ ^ 8 * W) (ball q (2 / √k)) (A.gauge k q (A.sumTerms k ℓ P c)) := by
  obtain ⟨K, hK, hT⟩ := hB.isScaledBound_gauge_term
  refine ⟨(441 * C ^ 4) ^ 3 * K, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by
    linarith [one_le_pow₀ (n := 4) hB.one_le])) hK, ?_⟩
  intro k ℓ hk hℓ hsmall P hP hsep c W hc hW q hq
  have hs : 0 < √k := Real.sqrt_pos.2 (by linarith)
  have h5 : 5 * ℓ / √k ≤ δ := le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hsmall
  set Q := {p ∈ P | ‖p - q‖ ≤ 3 * ℓ / √k} with hQ
  have h := IsScaledBound.sum isOpen_ball Q fun p hp =>
    ((hT k ℓ hk hℓ h5 p (hP (Finset.mem_filter.1 hp).1) q hq (Finset.mem_filter.1 hp).2 (c p)).mono
      (mul_le_mul_of_nonneg_left (hc p (Finset.mem_filter.1 hp).1) (by positivity)))
  refine (h.congr isOpen_ball fun y hy => ?_).mono ?_
  · show _ * A.sumTerms k ℓ P c y = _
    rw [A.sumTerms_eqOn (by linarith) hℓ P c q hy, sumTerms, Finset.mul_sum]
    rfl
  · rw [Finset.sum_const, nsmul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (hB.card_filter_le (m := 3) (by linarith)
        (by linarith)
      (by norm_num) ?_ hP hsep hq) (by positivity)) (le_of_eq (by ring))
    have : 12 * ℓ / √k = 4 * (3 * ℓ / √k) := by ring
    linarith [show (0 : ℝ) ≤ 3 * ℓ / √k by positivity]

/-- **The antiholomorphic part of a sum of terms.** -/
theorem exists_antiholo_sumTerms :
    ∃ K c₀, 1 ≤ K ∧ 0 < c₀ ∧ ∀ k ℓ : ℝ, 1 ≤ k → 2 ≤ ℓ → 12 * ℓ / √k ≤ δ → ∀ P : Finset (Space N),
      ↑P ⊆ A.carrier → (∀ z ∈ P, ∀ z' ∈ P, z ≠ z' → 1 / √k ≤ ‖z - z'‖) →
      ∀ (c : Space N → ℂ × ℂ) (W : ℝ), (∀ p ∈ P, ‖c p‖ ≤ W) → 0 ≤ W → ∀ y ∈ A.carrier,
        ‖A.antiholo y (fderiv ℝ (A.sumTerms k ℓ P c) y)‖ ≤
          K * ℓ ^ 7 * W * √k * (1 / √(√k) + Real.exp (-(c₀ * ℓ ^ 2))) := by
  obtain ⟨K, c₀, hK, hc₀, hT⟩ := hB.exists_antiholo_term
  refine ⟨(441 * C ^ 4) ^ 3 * K, c₀, one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by
    linarith [one_le_pow₀ (n := 4) hB.one_le])) hK, hc₀, ?_⟩
  intro k ℓ hk hℓ hsmall P hP hsep c W hc hW y hy
  have hk0 : 0 < k := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have h4 : 4 * ℓ / √k ≤ δ := le_trans (div_le_div_of_nonneg_right (by linarith) hs.le) hsmall
  set Q := {p ∈ P | ‖p - y‖ ≤ 3 * ℓ / √k} with hQ
  have hev : A.sumTerms k ℓ P c =ᶠ[𝓝 y] A.sumTerms k ℓ Q c :=
    Filter.eventually_of_mem (ball_mem_nhds y (by positivity)) (A.sumTerms_eqOn hk0 hℓ P c y)
  have hfd : fderiv ℝ (A.sumTerms k ℓ Q c) y = ∑ p ∈ Q, fderiv ℝ (A.term k ℓ p (c p)) y :=
    fderiv_fun_sum fun p _ => (A.contDiff_term k ℓ p (c p)).differentiable (by simp) y
  have hlin : A.antiholo y (∑ p ∈ Q, fderiv ℝ (A.term k ℓ p (c p)) y) =
      ∑ p ∈ Q, A.antiholo y (fderiv ℝ (A.term k ℓ p (c p)) y) := by
    simp only [antiholo, sum_apply, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
  rw [hev.fderiv_eq, hfd, hlin]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun p hp => (hT k ℓ hk (by linarith) h4 p
    (hP (Finset.mem_filter.1 hp).1) y hy (c p)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hc p (Finset.mem_filter.1 hp).1) (by linarith))
        (by positivity)) hs.le) (by positivity))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right (hB.card_filter_le (m := 3) hk0 (by linarith)
    (by norm_num) ?_ hP hsep hy) (by positivity)) (le_of_eq (by ring))
  have : 12 * ℓ / √k = 4 * (3 * ℓ / √k) := by ring
  linarith [show (0 : ℝ) ≤ 3 * ℓ / √k by positivity]

/-- The linear part of a covector is at most a multiple of its norm. -/
theorem norm_holo_le {y : Space N} (hy : y ∈ A.carrier) (l : Space N →L[ℝ] ℂ) :
    ‖A.holo y l‖ ≤ C * ‖l‖ := by
  obtain ⟨h1, h2⟩ := hB.frame_le y hy _ _ (A.isFrame hy)
  rw [holo, norm_div, Complex.norm_two, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := (l.le_opNorm (A.frame₁ y)).trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))
  have e2 := (l.le_opNorm (A.frame₂ y)).trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
  linarith

/-- The squared linear part of a covector is Lipschitz in the point. -/
theorem holo_sq_le {y z : Space N} (hy : y ∈ A.carrier) (hz : z ∈ A.carrier) (h : ‖z - y‖ ≤ δ)
    (l : Space N →L[ℝ] ℂ) : ‖A.holo z l‖ ^ 2 ≤ ‖A.holo y l‖ ^ 2 + C * ‖z - y‖ * ‖l‖ ^ 2 := by
  obtain ⟨h1, -⟩ := A.holo_antiholo_sq hy l
  obtain ⟨h2, -⟩ := A.holo_antiholo_sq hz l
  have h3 := abs_le.1 (hB.energy_sub y hy z h l)
  have h4 := abs_le.1 (hB.pairing_sub y hy z h l)
  have : 0 ≤ C * ‖z - y‖ * ‖l‖ ^ 2 :=
    mul_nonneg (mul_nonneg (le_trans zero_le_one hB.one_le) (norm_nonneg _)) (sq_nonneg _)
  linarith

/-- **In a gauge the differential along the planes is bounded and Lipschitz.** -/
theorem exists_planeDeriv_bounds :
    ∃ K, 1 ≤ K ∧ ∀ k B : ℝ, 1 ≤ k → 4 / √k ≤ δ → ∀ q ∈ A.carrier, ∀ f : Space N → ℂ,
      IsScaledBound k B (ball q (2 / √k)) f → ∀ y ∈ A.carrier, y ∈ ball q (2 / √k) →
        ‖A.planeDeriv k q f y‖ ≤ K * B * √k ∧ ∀ z ∈ A.carrier, z ∈ ball q (2 / √k) →
          ‖A.planeDeriv k q f y - A.planeDeriv k q f z‖ ≤ K * B * k * ‖y - z‖ := by
  have hC := hB.one_le
  refine ⟨10 * C ^ 2, by nlinarith, ?_⟩
  intro k B hk hsmall q hq f hf y hy hyb
  have hk0 : 0 < k := by linarith
  have hC0 : (0 : ℝ) ≤ C := by linarith
  have hs : 0 < √k := Real.sqrt_pos.2 hk0
  have hs1 : 1 ≤ √k := Real.one_le_sqrt.2 hk
  have hsk : √k * √k = k := Real.mul_self_sqrt hk0.le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hf.norm_le hyb)
  have hnear : ∀ w ∈ ball q (2 / √k), ‖w - q‖ ≤ 2 / √k := fun w hw => by
    rw [← dist_eq_norm]; exact (mem_ball.1 hw).le
  have h2δ : 2 / √k ≤ δ := le_trans (div_le_div_of_nonneg_right (by norm_num) hs.le) hsmall
  let E : Space N → Space N →L[ℝ] ℝ := fun w => k • (A.phaseDeriv q w).comp (A.proj w)
  have hpd : ∀ w ∈ ball q (2 / √k), ‖A.phaseDeriv q w - A.a q‖ ≤ C * (2 / √k) := fun w hw => by
    rw [phaseDeriv, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_two,
      inv_mul_le_iff₀ two_pos, two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((fderiv ℝ A.a q).le_opNorm _).trans
        (mul_le_mul (hB.fderiv_a_le q hq) (hnear w hw) (norm_nonneg _) hC0)
    · refine ((fderiv ℝ A.a q).flip.le_opNorm _).trans ?_
      rw [ContinuousLinearMap.opNorm_flip]
      exact mul_le_mul (hB.fderiv_a_le q hq) (hnear w hw) (norm_nonneg _) hC0
  have hE : ∀ w ∈ A.carrier, w ∈ ball q (2 / √k) → ‖E w‖ ≤ 4 * C ^ 2 * √k := fun w hw hwb => by
    have h0 : (A.phaseDeriv q w).comp (A.proj w) =
        ((A.phaseDeriv q w - A.a q) + (A.a q - A.a w)).comp (A.proj w) := by
      ext v
      simp [A.a_proj hw]
    have h1 : ‖A.a q - A.a w‖ ≤ C * (2 / √k) := by
      rw [norm_sub_rev]
      exact (hB.a_sub q hq w ((hnear w hwb).trans h2δ)).trans
        (mul_le_mul_of_nonneg_left (hnear w hwb) hC0)
    simp only [E]
    rw [norm_smul, Real.norm_of_nonneg hk0.le, h0]
    calc k * ‖((A.phaseDeriv q w - A.a q) + (A.a q - A.a w)).comp (A.proj w)‖
        ≤ k * ((C * (2 / √k) + C * (2 / √k)) * C) := by
          refine mul_le_mul_of_nonneg_left ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul ((norm_add_le _ _).trans (add_le_add (hpd w hwb) h1)) (hB.proj_le w hw)
              (norm_nonneg _) (by positivity))) hk0.le
      _ = 4 * C ^ 2 * √k := by
          field_simp
          linear_combination -4 * hsk
  have hsplit : ∀ w, A.planeDeriv k q f w =
      (fderiv ℝ f w).comp (A.proj w) + (E w).smulRight (Complex.I * f w) := fun w => by
    ext v
    simp [planeDeriv, E]
  have hDf : ∀ w ∈ A.carrier, w ∈ ball q (2 / √k) →
      ‖(fderiv ℝ f w).comp (A.proj w)‖ ≤ B * √k * C := fun w hw hwb =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hf.norm_fderiv_le hwb) (hB.proj_le w hw) (norm_nonneg _) (by positivity))
  have hIf : ∀ c : ℂ, ‖Complex.I * c‖ = ‖c‖ := fun c => by simp
  refine ⟨?_, fun z hz hzb => ?_⟩
  · rw [hsplit]
    have hb : ‖(E y).smulRight (Complex.I * f y)‖ ≤ 4 * C ^ 2 * √k * B := by
      rw [ContinuousLinearMap.norm_smulRight_apply, hIf]
      exact mul_le_mul (hE y hy hyb) (hf.norm_le hyb) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans ((add_le_add (hDf y hy hyb) hb).trans ?_)
    nlinarith [mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero)
      (show 0 ≤ B * √k by positivity), show 0 ≤ C ^ 2 * (B * √k) by positivity]
  have hd : ‖y - z‖ ≤ δ := by
    calc ‖y - z‖ = ‖(y - q) - (z - q)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ 2 / √k + 2 / √k := (norm_sub_le _ _).trans (add_le_add (hnear y hyb) (hnear z hzb))
      _ ≤ δ := by rw [← add_div]; norm_num; exact hsmall
  have hP : ‖A.proj y - A.proj z‖ ≤ C * ‖y - z‖ := hB.proj_sub z hz y hd
  have hEd : ‖E y - E z‖ ≤ 4 * C ^ 2 * k * ‖y - z‖ := by
    have h1 : ‖A.phaseDeriv q y - A.phaseDeriv q z‖ ≤ C * ‖y - z‖ := by
      rw [show A.phaseDeriv q y - A.phaseDeriv q z =
        (2 : ℝ)⁻¹ • (fderiv ℝ A.a q (y - z) + (fderiv ℝ A.a q).flip (y - z)) by
          simp only [phaseDeriv, map_sub]
          module, norm_smul, norm_inv, Real.norm_two,
        inv_mul_le_iff₀ two_pos, two_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((fderiv ℝ A.a q).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB.fderiv_a_le q hq) (norm_nonneg _))
      · refine ((fderiv ℝ A.a q).flip.le_opNorm _).trans ?_
        rw [ContinuousLinearMap.opNorm_flip]
        exact mul_le_mul_of_nonneg_right (hB.fderiv_a_le q hq) (norm_nonneg _)
    have h2 : ‖A.phaseDeriv q z‖ ≤ 3 * C := by
      have := norm_le_norm_sub_add (A.phaseDeriv q z) (A.a q)
      have h3 : C * (2 / √k) ≤ C * 2 :=
        mul_le_mul_of_nonneg_left (div_le_self zero_le_two hs1) hC0
      linarith [hpd z hzb, hB.a_le q hq]
    have he : E y - E z = k • ((A.phaseDeriv q y - A.phaseDeriv q z).comp (A.proj y) +
        (A.phaseDeriv q z).comp (A.proj y - A.proj z)) := by
      ext v
      simp [E]
      ring
    rw [he, norm_smul, Real.norm_of_nonneg hk0.le]
    calc k * ‖_‖ ≤ k * (C * ‖y - z‖ * C + 3 * C * (C * ‖y - z‖)) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul h1 (hB.proj_le y hy) (norm_nonneg _) (by positivity)))
            ((ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul h2 hP (norm_nonneg _) (by positivity))))) hk0.le
      _ = 4 * C ^ 2 * k * ‖y - z‖ := by ring
  have hfd : ‖fderiv ℝ f y - fderiv ℝ f z‖ ≤ B * k * ‖y - z‖ :=
    hf.norm_fderiv_sub_le hk0.le isOpen_ball (convex_ball _ _) hzb hyb
  have hfv : ‖f y - f z‖ ≤ B * √k * ‖y - z‖ :=
    hf.norm_sub_le isOpen_ball (convex_ball _ _) hzb hyb
  have e : A.planeDeriv k q f y - A.planeDeriv k q f z =
      ((fderiv ℝ f y - fderiv ℝ f z).comp (A.proj y) +
        (fderiv ℝ f z).comp (A.proj y - A.proj z)) +
      ((E y - E z).smulRight (Complex.I * f y) +
        (E z).smulRight (Complex.I * (f y - f z))) := by
    rw [hsplit, hsplit]
    ext v
    simp
    ring
  rw [e]
  have b1 : ‖(E y - E z).smulRight (Complex.I * f y)‖ ≤ 4 * C ^ 2 * k * ‖y - z‖ * B := by
    rw [ContinuousLinearMap.norm_smulRight_apply, hIf]
    exact mul_le_mul hEd (hf.norm_le hyb) (norm_nonneg _) (by positivity)
  have b2 : ‖(E z).smulRight (Complex.I * (f y - f z))‖ ≤
      4 * C ^ 2 * √k * (B * √k * ‖y - z‖) := by
    rw [ContinuousLinearMap.norm_smulRight_apply, hIf]
    exact mul_le_mul (hE z hz hzb) hfv (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hfd (hB.proj_le y hy) (norm_nonneg _) (by positivity)))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hf.norm_fderiv_le hzb) hP (norm_nonneg _) (by positivity)))))
    ((norm_add_le _ _).trans (add_le_add b1 b2))).trans ?_)
  have hs2 : √k ≤ k := (le_mul_of_one_le_right hs.le hs1).trans (le_of_eq hsk)
  have hC2 : C ≤ C ^ 2 := le_self_pow₀ hC two_ne_zero
  have hn : 0 ≤ B * ‖y - z‖ := by positivity
  have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC2 hk0.le) hn
  have a2 := mul_le_mul_of_nonneg_left (mul_le_mul hs2 hC2 hC0 hk0.le) hn
  have a3 : 4 * C ^ 2 * √k * (B * √k * ‖y - z‖) = 4 * C ^ 2 * k * (B * ‖y - z‖) := by
    linear_combination (4 * C ^ 2 * B * ‖y - z‖) * hsk
  linarith

end Bounds

end ContactOpenBook.Ambient
