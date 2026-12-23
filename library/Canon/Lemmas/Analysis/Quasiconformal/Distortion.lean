import Canon.Lemmas.Analysis.Quasiconformal.Loewner
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Quasiconformal maps cannot separate two continua far

If two connected subsets of a convex domain of bounded eccentricity have diameters proportional to
its radius and a quasiconformal embedding sends one of them into a ball of radius `r` and the
other outside the concentric ball of radius `t`, then `t` is at most a multiple of `r` that
depends on the dimension, on the eccentricity bound almost everywhere and on the proportions only.
The gradient of the normalised logarithm of the distance to the centre has small `n`-th power
integral, against the capacity bound.

## Main result

* `Quasiconformal.exists_separation_bound`
-/

open Set Metric Filter MeasureTheory Module
open scoped Topology ENNReal NNReal

noncomputable section

namespace Quasiconformal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The logarithm of the distance, cut off below, is Lipschitz. -/
theorem lipschitzWith_log_max_dist (p : E) {r : ℝ} (hr : 0 < r) :
    LipschitzWith r.toNNReal⁻¹ fun y : E => Real.log (max (dist y p) r) := by
  refine LipschitzWith.of_le_add_mul _ fun a b => ?_
  have ha : 0 < max (dist a p) r := lt_max_of_lt_right hr
  have hb : 0 < max (dist b p) r := lt_max_of_lt_right hr
  rw [← sub_le_iff_le_add', ← Real.log_div ha.ne' hb.ne', NNReal.coe_inv, Real.coe_toNNReal _ hr.le]
  calc Real.log (max (dist a p) r / max (dist b p) r)
      ≤ max (dist a p) r / max (dist b p) r - 1 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    _ = (max (dist a p) r - max (dist b p) r) / max (dist b p) r := by field_simp
    _ ≤ dist a b / max (dist b p) r := by
        gcongr
        refine (le_abs_self _).trans ((abs_max_sub_max_le_abs _ _ _).trans ?_)
        exact abs_dist_sub_le _ _ _
    _ ≤ r⁻¹ * dist a b := by
        rw [div_eq_inv_mul]
        gcongr
        exact le_max_right _ _

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The gradient of the logarithm of the distance has norm at most the inverse distance. -/
theorem exists_hasFDerivAt_log_dist (p : E) {r : ℝ} {y : E} (hr : 0 < r) (hy : r < dist y p) :
    ∃ D : E →L[ℝ] ℝ, HasFDerivAt (fun z : E => Real.log (max (dist z p) r)) D y ∧
      ‖D‖ ≤ (dist y p)⁻¹ := by
  have hne : y - p ≠ 0 := by
    rw [sub_ne_zero]; rintro rfl; rw [dist_self] at hy; linarith
  have hd : DifferentiableAt ℝ (fun z : E => ‖z - p‖) y :=
    (differentiableAt_fun_id.sub_const p).norm ℝ hne
  have hlog := hd.hasFDerivAt.log (norm_ne_zero_iff.2 hne)
  refine ⟨_, hlog.congr_of_eventuallyEq ?_, ?_⟩
  · filter_upwards [(isOpen_lt continuous_const (by fun_prop : Continuous fun z : E => dist z p)).mem_nhds
      hy] with z hz
    rw [max_eq_left (le_of_lt hz), dist_eq_norm]
  · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, ← dist_eq_norm]
    refine mul_le_of_le_one_right (by positivity) ?_
    simpa using hd.hasFDerivAt.le_of_lipschitz
      (LipschitzWith.of_dist_le_mul (K := 1) fun a b => by
        simpa [Real.dist_eq, dist_eq_norm] using abs_norm_sub_norm_le (a - p) (b - p))

/-- The integral of the inverse `n`-th power of the distance over a dyadic annulus. -/
theorem lintegral_annulus_le [Nontrivial E] (p : E) {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (N : ℕ) :
    ∫⁻ y in {y | r < dist y p ∧ dist y p < 2 ^ N * r},
        ENNReal.ofReal (c * (dist y p)⁻¹) ^ finrank ℝ E ∂μ ≤
      ENNReal.ofReal (N * ((2 * c) ^ finrank ℝ E * μ.real (closedBall 0 1))) := by
  set n := finrank ℝ E
  induction N with
  | zero =>
      rw [setLIntegral_measure_zero]
      · positivity
      · refine measure_mono_null (fun y hy => ?_) measure_empty
        have := hy.1.trans hy.2
        simp at this
  | succ N ih =>
      have hsub : {y : E | r < dist y p ∧ dist y p < 2 ^ (N + 1) * r} ⊆
          {y | r < dist y p ∧ dist y p < 2 ^ N * r} ∪
            (closedBall p (2 ^ (N + 1) * r) ∩ {y | 2 ^ N * r ≤ dist y p}) := fun y hy => by
        rcases lt_or_ge (dist y p) (2 ^ N * r) with h | h
        · exact Or.inl ⟨hy.1, h⟩
        · exact Or.inr ⟨mem_closedBall.2 hy.2.le, h⟩
      refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
      rw [Nat.cast_succ, add_mul, one_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add ih ?_
      calc ∫⁻ y in closedBall p (2 ^ (N + 1) * r) ∩ {y | 2 ^ N * r ≤ dist y p},
            ENNReal.ofReal (c * (dist y p)⁻¹) ^ n ∂μ
          ≤ ∫⁻ _y in closedBall p (2 ^ (N + 1) * r) ∩ {y | 2 ^ N * r ≤ dist y p},
              ENNReal.ofReal ((c * (2 ^ N * r)⁻¹) ^ n) ∂μ := by
            refine setLIntegral_mono measurable_const fun y hy => ?_
            rw [ENNReal.ofReal_pow (by positivity)]
            gcongr
            exact hy.2
        _ ≤ ENNReal.ofReal ((c * (2 ^ N * r)⁻¹) ^ n) * μ (closedBall p (2 ^ (N + 1) * r)) := by
            rw [setLIntegral_const]
            gcongr
            exact inter_subset_left
        _ = _ := by
            rw [Measure.addHaar_closedBall' μ p (by positivity), ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (q := μ.real (closedBall 0 1))
              (by positivity), measureReal_def, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne,
              ← mul_pow]
            congr 2
            rw [pow_succ]
            field_simp

/-- **Separation bound.** A quasiconformal embedding with eccentricity at most `K` almost
everywhere cannot send two continua of diameter at least `δ R` of a convex domain of radius `R`
one into a ball of radius `r` and the other outside the concentric ball of radius `M r`. -/
theorem exists_separation_bound (hn : 2 ≤ finrank ℝ E) {θ δ : ℝ} (K : ℝ) (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) (hδ : 0 < δ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ {f : E → E} {U : Set E}, IsEmbeddingOn f U →
      (∀ᵐ x ∂μ, x ∈ U → DistortionAt f K x) → ∀ {D : Set E} {c : E} {R : ℝ}, IsOpen D →
      Convex ℝ D → D ⊆ U → ball c (θ * R) ⊆ D → D ⊆ ball c R →
      ∀ {S T : Set E}, S ⊆ D → T ⊆ D → IsPreconnected S → IsPreconnected T →
      (∃ a ∈ S, ∃ b ∈ S, δ * R ≤ dist a b) → (∃ a ∈ T, ∃ b ∈ T, δ * R ≤ dist a b) →
      ∀ {p : E} {r t : ℝ}, 0 < r → (∀ x ∈ S, dist (f x) p ≤ r) →
      (∀ x ∈ T, t ≤ dist (f x) p) → t < M * r := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨C, hC, hcap⟩ := exists_capacity_bound μ hθ hθ1
  set n := finrank ℝ E with hn'
  set ω := μ.real (closedBall (0 : E) 1)
  set K₀ := max K 1
  have hK₀ : 0 < K₀ := lt_max_of_lt_right one_pos
  set Q : ℝ := C * K₀ ^ n * (2 / Real.log 2) ^ n * ω / δ
  obtain ⟨N, hN⟩ := exists_nat_gt (max Q 1)
  have hN1 : (1 : ℝ) < N := (le_max_right _ _).trans_lt hN
  refine ⟨2 ^ N, one_le_pow₀ one_le_two,
    fun {f U} hf hfK {D c R} hDo hD hDU hin hout {S T} hS hT hSc hTc hSd hTd {p r t} hr hfS hfT => ?_⟩
  by_contra ht
  push Not at ht
  have hR : 0 < R := by
    obtain ⟨a, ha, -⟩ := hSd
    exact pos_of_mem_ball (hout (hS ha))
  set L : ℝ := N * Real.log 2
  have hL : 0 < L := mul_pos (by linarith) (Real.log_pos one_lt_two)
  set u : E → ℝ := fun y => (Real.log r + L - Real.log (max (dist y p) r)) / L
  have hu : LipschitzWith (L.toNNReal⁻¹ * r.toNNReal⁻¹) u := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h := (lipschitzWith_log_max_dist p hr).dist_le_mul a b
    rw [NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ hL.le, mul_assoc, Real.dist_eq]
    rw [Real.dist_eq, abs_sub_comm] at h
    rw [← sub_div, abs_div, abs_of_pos hL, sub_sub_sub_cancel_left, div_eq_inv_mul]
    gcongr
  set A : Set E := {y | r < dist y p ∧ dist y p < 2 ^ N * r}
  have hdist : Continuous fun y : E => dist y p := by fun_prop
  have hA : IsOpen A := (isOpen_lt continuous_const hdist).inter
    (isOpen_lt hdist continuous_const)
  set ρ : E → ℝ := fun y => L⁻¹ * (dist y p)⁻¹
  have hρ : ContinuousOn ρ A := continuousOn_const.mul
    (ContinuousOn.inv₀ (by fun_prop) fun y hy => (hr.trans hy.1).ne')
  have hd : ∀ y ∈ A, ∃ D : E →L[ℝ] ℝ, HasFDerivAt u D y ∧ ‖D‖ ≤ ρ y := fun y hy => by
    obtain ⟨D', hD', hDn⟩ := exists_hasFDerivAt_log_dist p hr hy.1
    refine ⟨L⁻¹ • -D', ?_, ?_⟩
    · simp only [u, div_eq_inv_mul]
      exact ((hD'.const_sub _).const_mul _)
    · rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL)]
      exact mul_le_mul_of_nonneg_left hDn (by positivity)
  have hlog : Real.log (2 ^ N * r) = Real.log r + L := by
    rw [Real.log_mul (by positivity) hr.ne', Real.log_pow]; ring
  have hone : ∀ y, dist y p ≤ r → u y = 1 := fun y hy => by
    simp only [u, max_eq_right hy, add_sub_cancel_left]
    exact div_self hL.ne'
  have hzero : ∀ y, 2 ^ N * r ≤ dist y p → u y ≤ 0 := fun y hy => by
    refine div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_) hL.le
    rw [← hlog]
    exact Real.log_le_log (by positivity) (hy.trans (le_max_left _ _))
  have h01 : ∀ y, u y ∈ Ioo (0 : ℝ) 1 → y ∈ A := fun y hy => by
    refine ⟨?_, ?_⟩
    · by_contra h; exact hy.2.ne (hone y (not_lt.1 h))
    · by_contra h; exact (hzero y (not_lt.1 h)).not_gt hy.1
  set g := pullbackGrad f U A ρ
  set w : E → ℝ := fun x => max 0 (min 1 (u (f x)))
  have hw : HasLineBound μ w D g := fun v => by
    filter_upwards [hf.ae_clamp_sub_le μ hn v hu hA hd h01] with x hx hseg
    exact hx fun s hs => hDU (hseg s hs)
  have key := hcap hDo hD hin hout (w := w)
    (continuousOn_const.sup (continuousOn_const.inf
      (hu.continuous.comp_continuousOn (hf.continuousOn.mono hDU))))
    (fun x _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    (hf.measurable_pullbackGrad hA hρ) hw hS hT hSc hTc
    (fun x hx => by simp [w, hone _ (hfS x hx)])
    (fun x hx => max_eq_left ((min_le_right _ _).trans (hzero _ (ht.trans (hfT x hx))))) hSd hTd
  have hint : ∫⁻ z in D, g z ^ n ∂μ ≤
      ENNReal.ofReal (K₀ ^ n * (N * ((2 * L⁻¹) ^ n * ω))) := by
    refine (setLIntegral_le_lintegral _ _).trans ((hf.lintegral_pullbackGrad_pow_le μ hK₀
      (hfK.mono fun x hx hxU => (hx hxU).mono (le_max_left _ _)) hA ρ).trans ?_)
    rw [ENNReal.ofReal_mul (p := K₀ ^ n) (by positivity)]
    exact mul_le_mul_right (lintegral_annulus_le μ p hr (by positivity) N) _
  have h2 := key.trans (mul_le_mul_right hint _)
  have hω : 0 ≤ ω := measureReal_nonneg
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  have hN2 : (N : ℝ) * ((2 * L⁻¹) ^ n * ω) ≤ (2 / Real.log 2) ^ n * ω / N := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
    have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hpow : (1 : ℝ) ≤ (N : ℝ) ^ k := one_le_pow₀ hN1.le
    have : (N : ℝ) * ((2 * L⁻¹) ^ n * ω) = (2 / Real.log 2) ^ n * ω / N / (N : ℝ) ^ k := by
      simp only [L, hk, pow_add, pow_two, div_pow, mul_pow, mul_inv]
      field_simp
      simp only [div_pow, one_pow]
      field_simp
    rw [this]
    exact div_le_self (by positivity) hpow
  have hQ : Q < N := (le_max_left _ _).trans_lt hN
  simp only [Q] at hQ
  rw [div_lt_iff₀ hδ] at hQ
  have h3 : δ * R ≤ C * R * (K₀ ^ n * ((2 / Real.log 2) ^ n * ω / N)) :=
    h2.trans (by gcongr)
  rw [mul_div_assoc', mul_div_assoc', le_div_iff₀ (by linarith)] at h3
  nlinarith

end Quasiconformal
