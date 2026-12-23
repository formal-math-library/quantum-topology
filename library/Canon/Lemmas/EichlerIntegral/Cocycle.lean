import Canon.Lemmas.EichlerIntegral.HalfWeight
import Canon.Lemmas.EichlerIntegral.WeilOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# The cocycle of radial values over the modular group

To every `γ` and every real point off its pole belongs an operator that transforms the theta
series, intertwines the Weyl operators, and makes the defect of the radial values analytic at the
point. Its values on the space are unique by the linear independence of theta series, so the
operators found at different points agree. The proof is an induction on the bottom row of `γ`
along words in `S` and `T` whose intermediate points avoid `∞`.

## Main results

* `EichlerIntegral.exists_isTransform_isRegularAt`
* `EichlerIntegral.IsTransform.eqOn`
-/

noncomputable section

open Complex Filter Topology Matrix ModularGroup
open scoped MatrixGroups ComplexConjugate

namespace EichlerIntegral

variable {M : ℕ} [NeZero M] {j : ℕ} {u : ℤ}

/-- The operator `L` of `γ`: it transforms theta series, intertwines Weyl operators, preserves
the space and has determinant of finite order. -/
structure IsTransform (j : ℕ) (u : ℤ) (γ : SL(2, ℤ))
    (L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)) : Prop where
  /-- `L` preserves the space. -/
  mem : ∀ ψ ∈ space M j u, L ψ ∈ space M j u
  /-- `L` intertwines the Weyl operators with the action of `γ` on labels. -/
  weyl_comm : ∀ a b ψ, L (weyl M a b ψ) =
    weyl M (γ 1 1 * a + γ 1 0 * b) (γ 0 1 * a + γ 0 0 * b) (L ψ)
  /-- `L` is the transformation of the theta series under `γ`. -/
  theta : ∀ ψ ∈ space M j u, ∀ τ : ℂ, 0 < τ.im → series (1 - j) ψ τ =
    conj (halfWeight γ (conj τ)) ^ (2 * (1 - j) + 1) * series (1 - j) (L ψ) (moeb γ τ)
  /-- The determinant of `L` is a root of unity. -/
  det_fin : IsOfFinOrder (LinearMap.det L)

/-- The defect of the radial values under `γ` and `L` is analytic at `x₀`. -/
def IsRegularAt (j : ℕ) (u : ℤ) (γ : SL(2, ℤ)) (L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ))
    (x₀ : ℝ) : Prop :=
  ∀ ψ ∈ space M j u, ∃ g : ℝ → ℂ, AnalyticAt ℝ g x₀ ∧ ∀ᶠ y in 𝓝 x₀, ∀ x : ℚ, (x : ℝ) = y →
    radialValue j ψ x - halfWeight γ (y : ℂ) ^ (2 * j + 1) * radialValue j (L ψ) (moeb γ x) = g y

/-- There is an operator of `γ` regular at `x₀`. -/
def IsGood (M : ℕ) [NeZero M] (j : ℕ) (u : ℤ) (γ : SL(2, ℤ)) (x₀ : ℝ) : Prop :=
  ∃ L : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ), IsTransform j u γ L ∧ IsRegularAt j u γ L x₀

/-- The radial value is homogeneous in the function. -/
theorem radialValue_smul (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1)
    {ψ : ZMod M → ℂ} (h : ψ ∈ space M j u) (c : ℂ) (x : ℚ) :
    radialValue j (c • ψ) x = c * radialValue j ψ x := by
  set τ : ℝ → ℂ := fun t => (x : ℂ) + t * I
  have hτ : Tendsto τ (𝓝[>] (0 : ℝ)) (𝓝 (x : ℂ)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp [τ])).mono_left nhdsWithin_le_nhds
  have hc : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < (τ t).im ∧ ‖τ t - x‖ ≤ 2 * (τ t).im :=
    eventually_nhdsWithin_of_forall fun t (ht : (0 : ℝ) < t) => by
      have : (τ t).im = t := by simp [τ]
      rw [this, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg ht.le]
      exact ⟨ht, by linarith⟩
  refine tendsto_nhds_unique
    (tendsto_series_radialValue hj hM hu ((space M j u).smul_mem c h) hτ hc) ?_
  simp only [series_smul]
  exact (tendsto_series_radialValue hj hM hu h hτ hc).const_mul c

/-- Every translation has an operator at every real point. -/
theorem isGood_T_zpow (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) (n : ℤ) (x₀ : ℝ) :
    IsGood M j u (T ^ n) x₀ := by
  refine ⟨shiftOp M n, ⟨fun ψ h => shiftOp_mem hM hu n h, fun a b ψ => ?_,
    fun ψ _ τ _ => ?_, isOfFinOrder_det_shiftOp n⟩, fun ψ _ => ?_⟩
  · rw [shiftOp_weyl hM]
    simp [coe_T_zpow, add_comm]
  · rw [halfWeight_T_zpow, map_one, one_pow, one_mul, moeb_T_zpow, series_shiftOp hM]
  · refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun y x _ => ?_⟩
    rw [halfWeight_T_zpow, one_pow, one_mul, moeb_T_zpow, sub_eq_zero, radialValue, radialValue]
    congr 1
    funext t
    rw [← series_shiftOp hM n ψ ((x : ℂ) + t * I)]
    push_cast
    ring_nf

/-- An odd power of the factor of the inversion is the factor over a power of the point. -/
theorem halfWeight_S_pow (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    halfWeight S z ^ (2 * k + 1) = halfWeight S z / z ^ k := by
  have h := halfWeight_sq_mul S (z := z) (by rwa [moebDen_S])
  rw [moebDen_S] at h
  rw [pow_succ, pow_mul, eq_div_iff (pow_ne_zero k hz), mul_right_comm, ← mul_pow, h, one_pow,
    one_mul]

/-- The inversion has an operator at every non-zero real point. -/
theorem isGood_S (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) {x₀ : ℝ}
    (hx₀ : x₀ ≠ 0) : IsGood M j u S x₀ := by
  refine ⟨fourierOp M, ⟨fun ψ h => fourierOp_mem hu h, fun a b ψ => ?_, fun ψ hψ τ hτ => ?_,
    isOfFinOrder_det_fourierOp⟩, fun ψ hψ => ?_⟩
  · rw [fourierOp_weyl]
    simp [coe_S]
  · have hp : ∀ r, ψ (-r) = (-1) ^ (1 - j) * ψ r := fun r => by
      rw [hψ.1]
      interval_cases j <;> norm_num
    have hne : τ ≠ 0 := fun h => by simp [h] at hτ
    rw [moeb_S, fourierOp_apply, series_smul,
      series_eq_weight_mul ψ (by omega) (sum_eq_zero_of_mem hu hψ) (apply_zero_of_mem hψ) hp hτ,
      ← map_pow, halfWeight_S_pow _ ((map_ne_zero _).2 hne), map_div₀, map_pow, conj_conj,
      conj_halfWeight_S hτ, weight]
    rw [show cexp (-(Real.pi / 4 * I)) * (-I * τ) ^ (-(1 / 2 : ℂ)) / τ ^ (1 - j) *
        (cexp (Real.pi / 4 * I) * series (1 - j) (finFourier ψ) (-1 / τ)) =
      cexp (Real.pi / 4 * I) * (cexp (-(Real.pi / 4 * I)) *
        ((-I * τ) ^ (-(1 / 2 : ℂ)) / τ ^ (1 - j) * series (1 - j) (finFourier ψ) (-1 / τ))) by
      ring, exp_neg_pi_div_four_mul]
  · obtain ⟨g, hg, hev⟩ := exists_analyticAt_radialValue_inversion hj hM hu hψ hx₀
    refine ⟨g, hg, ?_⟩
    filter_upwards [hev, isOpen_ne.mem_nhds hx₀] with y hy hy0 x hxy
    have hy0' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy0
    rw [← hy x hxy, fourierOp_apply, radialValue_smul hj hM hu (finFourier_mem hu hψ),
      halfWeight_S_pow _ hy0', moeb_S, weight]
    congr 1
    rw [show (Real.sign y : ℂ) * ((-I * (y : ℂ)) ^ (-(1 / 2 : ℂ)) / (y : ℂ) ^ j *
        radialValue j (finFourier ψ) (-1 / x)) = (Real.sign y : ℂ) *
          (-I * (y : ℂ)) ^ (-(1 / 2 : ℂ)) * radialValue j (finFourier ψ) (-1 / x) / (y : ℂ) ^ j
      by ring, sign_mul_sqrt_eq hy0]
    ring

/-- A Möbius map is real analytic off its pole. -/
theorem analyticAt_moeb (γ : SL(2, ℤ)) {x₀ : ℝ} (h : moebDen γ x₀ ≠ 0) :
    AnalyticAt ℝ (fun y : ℝ => moeb γ y) x₀ :=
  ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) h

/-- The half-weight factor is analytic on the real axis off the pole. -/
theorem analyticAt_halfWeight_real (γ : SL(2, ℤ)) {x₀ : ℝ} (h : moebDen γ x₀ ≠ 0) :
    AnalyticAt ℝ (fun y : ℝ => halfWeight γ (y : ℂ)) x₀ := by
  have h' : moebDen γ (x₀ : ℂ) ≠ 0 := by rw [← moebDen_ofReal]; exact ofReal_ne_zero.2 h
  exact (analyticAt_halfWeight γ (by simp) h').restrictScalars.comp (ofRealCLM.analyticAt x₀)

/-- A Möbius map of integer entries commutes with conjugation. -/
theorem conj_moeb (γ : SL(2, ℤ)) (z : ℂ) : conj (moeb γ z) = moeb γ (conj z) := by
  simp [moeb, moebDen]

/-- The operators of two matrices compose, up to the sign of the product of the two half-weight
factors, to an operator of the product matrix. -/
theorem IsTransform.mul {A B : SL(2, ℤ)} {LA LB : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)}
    (tA : IsTransform j u A LA) (tB : IsTransform j u B LB) {σ : ℂ} (hσ : σ = 1 ∨ σ = -1)
    (hmul : ∀ z : ℂ, z.im ≤ 0 → moebDen B z ≠ 0 → moebDen (A * B) z ≠ 0 →
      halfWeight (A * B) z = σ * (halfWeight A (moeb B z) * halfWeight B z)) :
    IsTransform j u (A * B) (σ • (LA ∘ₗ LB)) := by
  have hσc : conj σ = σ := by rcases hσ with rfl | rfl <;> simp
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  have hσpow : ∀ k : ℕ, σ ^ (2 * k + 1) = σ := fun k => by
    rw [pow_succ, pow_mul, sq, hσ2, one_pow, one_mul]
  refine ⟨fun ψ h => (space M j u).smul_mem _ (tA.mem _ (tB.mem _ h)), fun a b ψ => ?_,
    fun ψ hψ τ hτ => ?_, ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.comp_apply, tB.weyl_comm, tA.weyl_comm, map_smul,
      coe_mul_apply]
    congr 2
    congr 1 <;> ring
  · have hpos : ∀ γ : SL(2, ℤ), moebDen γ τ ≠ 0 := fun γ h => by
      have h1 := congr_arg Complex.im h
      rw [im_moebDen, zero_im, mul_eq_zero, or_iff_left hτ.ne'] at h1
      have hc : γ 1 0 = 0 := by exact_mod_cast h1
      have hdet := det_eq γ
      rw [moebDen, hc, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h
      rw [hc, h] at hdet
      simp at hdet
    have hτ' : 0 < (moeb B τ).im := by
      rw [im_moeb]
      exact div_pos hτ (normSq_pos.2 (hpos B))
    have hden : ∀ γ : SL(2, ℤ), moebDen γ (conj τ) ≠ 0 := fun γ h => hpos γ (by
      have := congr_arg conj h
      simpa [moebDen] using this)
    rw [LinearMap.smul_apply, series_smul, LinearMap.comp_apply, tB.theta ψ hψ τ hτ,
      tA.theta _ (tB.mem ψ hψ) _ hτ', ← moeb_mul A B τ (hpos B), conj_moeb,
      hmul (conj τ) (by simpa using hτ.le) (hden B) (hden (A * B)), map_mul, map_mul, hσc,
      mul_pow, mul_pow, hσpow]
    linear_combination (-(conj (halfWeight A (moeb B (conj τ))) ^ (2 * (1 - j) + 1) *
      conj (halfWeight B (conj τ)) ^ (2 * (1 - j) + 1) *
      series (1 - j) (LA (LB ψ)) (moeb (A * B) τ))) * hσ2
  · rw [LinearMap.det_smul, LinearMap.det_comp]
    refine (IsOfFinOrder.pow ?_).mul (tA.det_fin.mul tB.det_fin)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [sq, hσ2]⟩

/-- Composition. -/
theorem IsGood.mul (hj : j ≤ 1) (hM : Even M) (hu : (2 * M : ℤ) ∣ u ^ 2 - 1)
    {A B : SL(2, ℤ)} {x₀ : ℝ} (hA : IsGood M j u A (moeb B x₀)) (hB : IsGood M j u B x₀)
    (hdB : moebDen B x₀ ≠ 0) (hdA : moebDen A (moeb B x₀) ≠ 0) : IsGood M j u (A * B) x₀ := by
  obtain ⟨LA, tA, rA⟩ := hA
  obtain ⟨LB, tB, rB⟩ := hB
  obtain ⟨σ, hσ, hmul⟩ := exists_halfWeight_mul A B
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> ring
  have hσpow : ∀ k : ℕ, σ ^ (2 * k + 1) = σ := fun k => by
    rw [pow_succ, pow_mul, sq, hσ2, one_pow, one_mul]
  refine ⟨σ • (LA ∘ₗ LB), tA.mul tB hσ hmul, fun ψ hψ => ?_⟩
  · obtain ⟨gB, hgB, eB⟩ := rB ψ hψ
    obtain ⟨gA, hgA, eA⟩ := rA (LB ψ) (tB.mem ψ hψ)
    refine ⟨fun y => gB y + halfWeight B (y : ℂ) ^ (2 * j + 1) * gA (moeb B y),
      hgB.add (((analyticAt_halfWeight_real B hdB).pow _).mul
        (hgA.comp (analyticAt_moeb B hdB))), ?_⟩
    have hev := (analyticAt_moeb B hdB).continuousAt.eventually eA
    have hdB' : ∀ᶠ y : ℝ in 𝓝 x₀, moebDen B y ≠ 0 :=
      (ContinuousAt.eventually_ne (by unfold moebDen; fun_prop) hdB)
    have hdA' : ∀ᶠ y : ℝ in 𝓝 x₀, moebDen A (moeb B y) ≠ 0 :=
      (analyticAt_moeb B hdB).continuousAt.eventually (ContinuousAt.eventually_ne
        ((continuous_const.mul continuous_id).add continuous_const).continuousAt hdA)
    filter_upwards [eB, hev, hdB', hdA'] with y hyB hyA hyd hyd' x hxy
    have hxd : moebDen B x ≠ 0 := fun h => hyd (by rw [← hxy, ← moebDen_ratCast, h, Rat.cast_zero])
    have hc : moebDen B (y : ℂ) ≠ 0 := by rw [← moebDen_ofReal]; exact ofReal_ne_zero.2 hyd
    have hc' : moebDen (A * B) (y : ℂ) ≠ 0 := by
      rw [← moebDen_ofReal]
      exact ofReal_ne_zero.2 (by rw [moebDen_mul A B y hyd]; exact mul_ne_zero hyd' hyd)
    rw [← hyB x hxy, ← hyA (moeb B x) (by rw [moeb_ratCast, hxy]), ← moeb_mul A B x hxd,
      hmul (y : ℂ) (by simp) hc hc', LinearMap.smul_apply, LinearMap.comp_apply,
      radialValue_smul hj hM hu (tA.mem _ (tB.mem ψ hψ)), moeb_ofReal, mul_pow, mul_pow, hσpow]
    linear_combination (-(halfWeight A (moeb B (y : ℂ)) ^ (2 * j + 1) *
      halfWeight B (y : ℂ) ^ (2 * j + 1) *
      radialValue j (LA (LB ψ)) (moeb (A * B) x))) * hσ2

/-- A translation can be split off on the right. -/
theorem eq_T_zpow_mul (γ : SL(2, ℤ)) (n : ℤ) : γ = γ * T ^ (-n) * T ^ n := by
  rw [mul_assoc, ← _root_.zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- Every element of the modular group is good at every real point off its pole. -/
theorem exists_isTransform_isRegularAt (hj : j ≤ 1) (hM : Even M)
    (hu : (2 * M : ℤ) ∣ u ^ 2 - 1) :
    ∀ (γ : SL(2, ℤ)) (x₀ : ℝ), moebDen γ x₀ ≠ 0 → IsGood M j u γ x₀ := by
  -- `-1` off the origin
  have hnegS : ∀ y : ℝ, y ≠ 0 → IsGood M j u (S * S) y := fun y hy =>
    (isGood_S hj hM hu (x₀ := moeb S y)
      (by rw [moeb_S]; exact div_ne_zero (by norm_num) hy)).mul hj hM hu (isGood_S hj hM hu hy)
      (by rwa [moebDen_S]) (by rw [moebDen_S, moeb_S]; exact div_ne_zero (by norm_num) hy)
  suffices H : ∀ (c d : ℕ) (γ : SL(2, ℤ)), (γ 1 0).natAbs = c → (γ 1 1).natAbs = d →
      ∀ x₀ : ℝ, moebDen γ x₀ ≠ 0 → IsGood M j u γ x₀ from fun γ => H _ _ γ rfl rfl
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ihc =>
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ihd =>
      intro γ hc hd x₀ hx₀
      have hdet := det_eq γ
      by_cases hc0 : γ 1 0 = 0
      · rw [hc0, mul_zero, sub_zero] at hdet
        rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet with ha | ha
        · have hd1 : γ 1 1 = 1 := by rwa [ha, one_mul] at hdet
          have : γ = T ^ (γ 0 1) := by
            ext i k
            fin_cases i <;> fin_cases k <;> simp [coe_T_zpow, ha, hd1, hc0]
          rw [this]
          exact isGood_T_zpow hM hu _ x₀
        · have hd1 : γ 1 1 = -1 := by
            rw [ha] at hdet
            linarith
          have hγ : γ = S * S * T ^ (-(γ 0 1)) := by
            ext i k
            fin_cases i <;> fin_cases k <;>
              simp [coe_S, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two, ha, hd1, hc0]
          rcases eq_or_ne (x₀ + ((-(γ 0 1) : ℤ) : ℝ)) 0 with h0 | h0
          · have hγ' : γ = T ^ (-1 : ℤ) * (S * S) * T ^ (-(γ 0 1) + 1) := by
              rw [hγ]
              ext i k
              fin_cases i <;> fin_cases k <;>
                simp [coe_S, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two]
            have h1 : moeb (T ^ (-(γ 0 1) + 1)) x₀ = (1 : ℝ) := by
              rw [moeb_T_zpow]
              push_cast at h0 ⊢
              linarith
            rw [hγ']
            refine IsGood.mul hj hM hu ?_ (isGood_T_zpow hM hu _ x₀)
              (by rw [moebDen_T_zpow]; exact one_ne_zero) ?_ <;> rw [h1]
            · exact (isGood_T_zpow hM hu _ _).mul hj hM hu (hnegS 1 one_ne_zero)
                (by simp [moebDen, coe_S, Matrix.mul_apply, Fin.sum_univ_two])
                (by rw [moebDen_T_zpow]; exact one_ne_zero)
            · rw [moebDen_mul _ _ _ (by simp [moebDen, coe_S, Matrix.mul_apply, Fin.sum_univ_two]),
                moebDen_T_zpow, one_mul]
              simp [moebDen, coe_S, Matrix.mul_apply, Fin.sum_univ_two]
          · rw [hγ]
            refine IsGood.mul hj hM hu ?_ (isGood_T_zpow hM hu _ x₀)
              (by rw [moebDen_T_zpow]; exact one_ne_zero) ?_ <;> rw [moeb_T_zpow]
            · exact hnegS _ h0
            · simp [moebDen, coe_S, Matrix.mul_apply, Fin.sum_univ_two]
      -- a step by a right factor `g`, from `γ * g⁻¹` at `g x₀`
      have step : ∀ (g : SL(2, ℤ)), IsGood M j u g x₀ → moebDen g x₀ ≠ 0 →
          IsGood M j u (γ * g⁻¹) (moeb g x₀) → IsGood M j u γ x₀ := by
        intro g hg hgd hrest
        have hγg : γ = γ * g⁻¹ * g := (inv_mul_cancel_right γ g).symm
        have hd' := moebDen_mul (γ * g⁻¹) g x₀ hgd
        rw [← hγg] at hd'
        rw [hγg]
        exact hrest.mul hj hM hu hg hgd fun h => hx₀ (by rw [hd', h, zero_mul])
      have hnext : ∀ (g : SL(2, ℤ)), moebDen g x₀ ≠ 0 →
          moebDen (γ * g⁻¹) (moeb g x₀) ≠ 0 := by
        intro g hgd h
        have hd' := moebDen_mul (γ * g⁻¹) g x₀ hgd
        rw [inv_mul_cancel_right, h, zero_mul] at hd'
        exact hx₀ hd'
      by_cases hdc : (γ 1 0).natAbs ≤ (γ 1 1).natAbs
      · obtain ⟨n, hn⟩ : ∃ n : ℤ, (γ 1 1 - n * γ 1 0).natAbs < (γ 1 1).natAbs := by
          rcases le_or_gt 0 (γ 1 1) with h | h <;> rcases le_or_gt 0 (γ 1 0) with h' | h'
          · exact ⟨1, by rw [one_mul]; omega⟩
          · exact ⟨-1, by rw [neg_one_mul]; omega⟩
          · exact ⟨-1, by rw [neg_one_mul]; omega⟩
          · exact ⟨1, by rw [one_mul]; omega⟩
        refine step (T ^ n) (isGood_T_zpow hM hu n x₀) (by rw [moebDen_T_zpow]; exact one_ne_zero) ?_
        have e0 : (γ * (T ^ n)⁻¹) 1 0 = γ 1 0 := by
          simp [← zpow_neg, coe_mul_apply, coe_T_zpow]
        have e1 : (γ * (T ^ n)⁻¹) 1 1 = γ 1 1 - n * γ 1 0 := by
          simp [← zpow_neg, coe_mul_apply, coe_T_zpow]
          ring
        exact ihd _ (hd ▸ hn) _ (by rw [e0]; exact hc) (by rw [e1]) _
          (hnext _ (by rw [moebDen_T_zpow]; exact one_ne_zero))
      · push Not at hdc
        by_cases hx : x₀ = 0
        · have hd0 : γ 1 1 ≠ 0 := fun h => hx₀ (by simp [moebDen, hx, h])
          obtain ⟨m, hm, hlt⟩ : ∃ m : ℤ, (m = 1 ∨ m = -1) ∧
              (γ 1 0 * m - γ 1 1).natAbs < (γ 1 0).natAbs := by
            rcases lt_or_gt_of_ne hd0 with h | h <;> rcases lt_or_gt_of_ne hc0 with h' | h'
            · exact ⟨1, Or.inl rfl, by omega⟩
            · exact ⟨-1, Or.inr rfl, by omega⟩
            · exact ⟨-1, Or.inr rfl, by omega⟩
            · exact ⟨1, Or.inl rfl, by omega⟩
          subst hx
          have hm0 : (m : ℝ) ≠ 0 := by rcases hm with rfl | rfl <;> norm_num
          set g : SL(2, ℤ) := T ^ m * S * T ^ m
          have hmm : m * m = 1 := by rcases hm with rfl | rfl <;> rfl
          have hg1 : moeb (T ^ m) (0 : ℝ) = m := by rw [moeb_T_zpow, zero_add]
          have hSm : moebDen S (moeb (T ^ m) (0 : ℝ)) ≠ 0 := by rwa [hg1, moebDen_S]
          have hTS : IsGood M j u (T ^ m * S) (moeb (T ^ m) (0 : ℝ)) :=
            (isGood_T_zpow hM hu m _).mul hj hM hu (isGood_S hj hM hu (hg1 ▸ hm0)) hSm
              (by rw [moebDen_T_zpow]; exact one_ne_zero)
          have hT0 : moebDen (T ^ m) (0 : ℝ) ≠ 0 := by rw [moebDen_T_zpow]; exact one_ne_zero
          have hTSd : moebDen (T ^ m * S) (moeb (T ^ m) (0 : ℝ)) ≠ 0 := by
            rw [moebDen_mul _ _ _ hSm, moebDen_T_zpow, one_mul]
            exact hSm
          have hgd : moebDen g (0 : ℝ) ≠ 0 := by
            rw [moebDen_mul _ _ _ hT0]
            exact mul_ne_zero hTSd hT0
          refine step g (hTS.mul hj hM hu (isGood_T_zpow hM hu m 0) hT0 hTSd) hgd ?_
          have hinv : g⁻¹ = T ^ (-m) * S⁻¹ * T ^ (-m) := by
            simp only [g, _root_.mul_inv_rev, ← _root_.zpow_neg, mul_assoc]
          have e0 : (γ * g⁻¹) 1 0 = γ 1 0 * m - γ 1 1 := by
            simp [hinv, coe_mul_apply, coe_T_zpow, coe_S, adjugate_fin_two]
            rcases hm with rfl | rfl <;> ring
          exact ihc _ (hc ▸ hlt) _ _ (by rw [e0]) rfl _ (hnext _ hgd)
        · refine step S (isGood_S hj hM hu hx) (by rwa [moebDen_S]) ?_
          have e0 : (γ * S⁻¹) 1 0 = -γ 1 1 := by
            simp [coe_mul_apply, coe_S, adjugate_fin_two]
          exact ihc _ (hc ▸ hdc) _ _ (by rw [e0, Int.natAbs_neg]) rfl _
            (hnext S (by rwa [moebDen_S]))

/-- Two operators of `γ` agree on the space. -/
theorem IsTransform.eqOn {γ : SL(2, ℤ)} {L L' : (ZMod M → ℂ) →ₗ[ℂ] (ZMod M → ℂ)}
    (h : IsTransform j u γ L) (h' : IsTransform j u γ L') {ψ : ZMod M → ℂ}
    (hψ : ψ ∈ space M j u) : L ψ = L' ψ := by
  have hpos : ∀ (g : SL(2, ℤ)) (τ : ℂ), 0 < τ.im → moebDen g τ ≠ 0 := fun g τ hτ h => by
    have h1 := congr_arg Complex.im h
    rw [im_moebDen, zero_im, mul_eq_zero, or_iff_left hτ.ne'] at h1
    have hc : g 1 0 = 0 := by exact_mod_cast h1
    have hdet := det_eq g
    rw [moebDen, hc, Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h
    rw [hc, h] at hdet
    simp at hdet
  refine sub_eq_zero.1 (eq_zero_of_series_eq_zero (1 - j) _ fun t ht => ?_)
  have hw : 0 < ((t : ℂ) * I).im := by simpa using zero_lt_one.trans_le ht
  set τ := moeb γ⁻¹ ((t : ℂ) * I)
  have hτ : 0 < τ.im := by
    rw [im_moeb]
    exact div_pos hw (normSq_pos.2 (hpos _ _ hw))
  have hback : moeb γ τ = (t : ℂ) * I := by
    rw [← moeb_mul γ γ⁻¹ _ (hpos _ _ hw), mul_inv_cancel]
    simp [moeb, moebDen]
  have h1 := (h.theta ψ hψ τ hτ).symm.trans (h'.theta ψ hψ τ hτ)
  have hne : conj (halfWeight γ (conj τ)) ^ (2 * (1 - j) + 1) ≠ 0 := by
    refine pow_ne_zero _ ((map_ne_zero _).2 (halfWeight_ne_zero γ fun h => hpos γ τ hτ ?_))
    have := congr_arg conj h
    simpa [moebDen] using this
  have h2 := mul_left_cancel₀ hne h1
  rw [hback] at h2
  rw [series_sub (by simpa using zero_lt_one.trans_le ht), h2, sub_self]

end EichlerIntegral
