/-
Solutions over the thin parts of curves with a hole are nearly sections over a disc.
-/
import Canon.Lemmas.BareCurves.Neck.CommonPart
import Canon.Lemmas.BareCurves.Neck.HoleDiscs
import Canon.Lemmas.BareCurves.Neck.HoleSolutions

/-!
# Solutions over the thin parts of curves with a hole as sections over a disc

## Main definition

* `BareCurves.holeScale`: the factor by which transport scales normal vectors.

## Main results

* `BareCurves.SplitsHole.exists_parts`: the parts of a solution over an annulus.
* `BareCurves.Hole.Turns.exists_splits`: a solution over the thin part is near a section over the
  disc with a pole.
-/

open ComplexConjugate Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {N W : ℂ → (Fin 3 → ℂ) →L[ℂ] (Fin 3 → ℂ)}

/-- The factor by which transport to the curves with a hole scales normal vectors. -/
def holeScale (ε : ℝ) (a : ℂ) : ℂ :=
  1 + √5 * ε / a + ε ^ 2 / a ^ 2

/-- The factor is not zero off the boundary circle. -/
theorem holeScale_ne_zero {ε : ℝ} (hε : 0 < ε) {a : ℂ} (ha : 4 * ε ≤ ‖a‖) : holeScale ε a ≠ 0 := by
  have h0 : ‖(ε / a : ℂ)‖ ≤ 1 / 4 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.le, div_le_iff₀ (by linarith)]
    linarith
  have h1 : √5 ≤ 9 / 4 := Real.sqrt_le_iff.2 (by norm_num)
  have h2 : ‖(√5 * (ε / a) + (ε / a) ^ 2 : ℂ)‖ < 1 := by
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)]
    nlinarith [norm_nonneg (ε / a : ℂ), Real.sqrt_nonneg 5]
  intro h3
  have h4 : (√5 * (ε / a) + (ε / a) ^ 2 : ℂ) = -1 := by
    rw [holeScale] at h3
    linear_combination h3
  rw [h4, norm_neg, norm_one] at h2
  exact lt_irrefl _ h2

/-- The factor is nearly one. -/
theorem norm_holeScale_sub_one_le {ε ρ : ℝ} (hε : ε ∈ Icc (0 : ℝ) 1) (hρ : 0 < ρ) {a : ℂ}
    (ha : ρ / 2 ≤ ‖a‖) : ‖holeScale ε a - 1‖ ≤ (2 * √5 / ρ + 4 / ρ ^ 2) * ε := by
  have h0 : 0 < ρ / 2 := by positivity
  have h1 : holeScale ε a - 1 = √5 * ε / a + ε ^ 2 / a ^ 2 := by
    rw [holeScale]
    ring
  have h2 : ‖(√5 * ε / a : ℂ)‖ ≤ 2 * √5 / ρ * ε := by
    rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε.1,
      Real.norm_of_nonneg (Real.sqrt_nonneg 5)]
    refine (div_le_div_of_nonneg_left (mul_nonneg (Real.sqrt_nonneg 5) hε.1) h0 ha).trans_eq ?_
    field_simp
  have h3 : ‖(ε ^ 2 / a ^ 2 : ℂ)‖ ≤ 4 / ρ ^ 2 * ε := by
    rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.1]
    refine (div_le_div₀ hε.1 (pow_le_of_le_one hε.1 hε.2 two_ne_zero) (pow_pos h0 2)
      (pow_le_pow_left₀ h0.le ha 2)).trans_eq ?_
    field_simp
    ring
  rw [h1, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h2 h3)

theorem SplitsHole.exists_parts (hW : SplitsHole W) {ρ : ℝ} (hρ : 0 < ρ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ w : ℂ → Fin 3 → ℂ,
    ContinuousOn w {a | ε ≤ ‖a‖ ∧ ‖a‖ < ρ} →
    (∀ a : ℂ, ε < ‖a‖ → ‖a‖ < ρ → DifferentiableAt ℝ w a ∧ ∃ c : ℂ,
      antiDeriv w a + (t / ε : ℂ) • W (a / ε) (w a) = c • holeTangent (a / ε)) →
    (∀ a : ℂ, ‖a‖ = ε → (holeForm (ε ^ 2) a (w a)).im = 0 ∧ (w a 2).im = 0) →
    ∃ (x : ℝ) (f g : ℂ → ℂ), DifferentiableOn ℂ f (ball 0 ρ) ∧ DifferentiableOn ℂ g (ball 0 ρ) ∧
      ((∀ a : ℂ, 3 / 4 * ρ ≤ ‖a‖ → ‖a‖ < ρ → holeForm (ε ^ 2) a (w a) = 0 ∧ w a 2 = 0) →
        ∀ a : ℂ, ε ≤ ‖a‖ → ‖a‖ < ρ → holeForm (ε ^ 2) a (w a) = 0 ∧ w a 2 = 0) ∧
      ∀ c : ℝ, (∀ a : ℂ, 3 / 4 * ρ ≤ ‖a‖ → ‖a‖ < ρ →
          ‖holeForm (ε ^ 2) a (w a) / (a * holeScale ε a)‖ ≤ 2 * c ∧ ‖w a 2‖ ≤ 2 * c) →
        (∀ a : ℂ, ρ / 2 ≤ ‖a‖ → ‖a‖ < ρ →
          ‖holeForm (ε ^ 2) a (w a) / (a * holeScale ε a) - f a - x * a⁻¹‖ ≤ C * ε * c ∧
            ‖w a 2 - g a‖ ≤ C * ε * c) ∧
        |(g 0).im - t / ε * x| ≤ C * t * c ∧ |x| ≤ C * c ∧
          |(holeForm (ε ^ 2) ε (w ε)).re - x| ≤ C * ε * c := by
  obtain ⟨C₀, r₀, hr₀, h⟩ := hW ρ hρ
  set K := 2 * √5 / ρ + 4 / ρ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨3 * |C₀| + 6 * |C₀| * (1 + 2 / ρ) * K, by positivity, ?_⟩
  have hKε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), K * ε < 1 / 2 := by
    have h1 : Tendsto (fun ε : ℝ => K * ε) (𝓝 0) (𝓝 (K * 0)) := (continuous_const_mul K).tendsto 0
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually (gt_mem_nhds (by norm_num)))
  have hrε : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ^ 2 < r₀ := by
    have h1 : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
    rw [zero_pow two_ne_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually (gt_mem_nhds hr₀))
  filter_upwards [hKε, hrε, Ioo_mem_nhdsGT one_pos, Ioo_mem_nhdsGT (half_pos hρ)] with ε h1 h2 hε h3
    t ht w hw hw1 hw2
  have h4 := h (ε ^ 2) ⟨pow_pos hε.1 2, h2⟩ t ht w
  simp only [Real.sqrt_sq hε.1.le, ← holeForm_apply] at h4
  obtain ⟨x, f, g, hf, hg, h5, h6⟩ := h4 hw (fun a ha ha' => hw1 a ha' ha.2) fun a _ ha => hw2 a ha
  refine ⟨x, f, g, hf, hg, fun h7 a ha ha' => h5 (fun a ha ha' => h7 a ha' ha.2) a ⟨ha, ha'⟩,
    fun c hc => ?_⟩
  have hnorm {s : ℝ} (hs : 0 ≤ s) : ‖(s : ℂ)‖ = s := by
    rw [Complex.norm_real, Real.norm_of_nonneg hs]
  have hc0 : 0 ≤ c := by
    have h7 : ‖((7 / 8 * ρ : ℝ) : ℂ)‖ = 7 / 8 * ρ := hnorm (by positivity)
    have h8 := (norm_nonneg _).trans (hc (7 / 8 * ρ : ℝ) (by linarith) (by linarith)).2
    linarith
  have hq {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) : ‖holeScale ε a - 1‖ ≤ K * ε :=
    norm_holeScale_sub_one_le ⟨hε.1.le, hε.2.le⟩ hρ ha
  have hq1 {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) : ‖holeScale ε a‖ ≤ 3 / 2 ∧ 1 / 2 ≤ ‖holeScale ε a‖ := by
    have h7 := hq ha
    have h8 := norm_sub_norm_le (holeScale ε a) 1
    have h9 := norm_sub_norm_le 1 (holeScale ε a)
    rw [norm_sub_rev, norm_one] at h9
    rw [norm_one] at h8
    constructor <;> linarith
  have hq0 {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) : holeScale ε a ≠ 0 :=
    norm_pos_iff.1 (lt_of_lt_of_le (by norm_num) (hq1 ha).2)
  have ha0 {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) : a ≠ 0 := norm_pos_iff.1 ((half_pos hρ).trans_le ha)
  obtain ⟨h8, h9, h10, h11⟩ := h6 (3 * c) fun a ha ha' => by
    have h7 : ρ / 2 ≤ ‖a‖ := by linarith
    refine ⟨?_, (hc a ha' ha.2).2.trans (by linarith)⟩
    have h8 : holeForm (ε ^ 2) a (w a) / a =
        holeForm (ε ^ 2) a (w a) / (a * holeScale ε a) * holeScale ε a := by
      field_simp [hq0 h7, ha0 h7]
    rw [h8, norm_mul]
    exact (mul_le_mul (hc a ha' ha.2).1 (hq1 h7).1 (norm_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hC : 3 * |C₀| ≤ 3 * |C₀| + 6 * |C₀| * (1 + 2 / ρ) * K :=
    le_add_of_nonneg_right (by positivity)
  have hC0 {s : ℝ} (hs : 0 ≤ s) : C₀ * s * (3 * c) ≤ 3 * |C₀| * s * c := by
    have h7 := mul_le_mul_of_nonneg_right (le_abs_self C₀) (mul_nonneg hs hc0)
    linarith
  have hC1 {s : ℝ} (hs : 0 ≤ s) :
      C₀ * s * (3 * c) ≤ (3 * |C₀| + 6 * |C₀| * (1 + 2 / ρ) * K) * s * c :=
    (hC0 hs).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hs) hc0)
  have hx : |x| ≤ 3 * |C₀| * c := by
    have h7 := hC0 zero_le_one
    rw [mul_one, mul_one] at h7
    exact h10.trans h7
  refine ⟨fun a ha ha' => ⟨?_, ?_⟩, h9.trans (hC1 ht.1),
    hx.trans (mul_le_mul_of_nonneg_right hC hc0), ?_⟩
  · have h12 := (h8 a ⟨by linarith [h3.2], ha'⟩ ha).1.trans (hC0 hε.1.le)
    have h13 := (h11 a ⟨by linarith [h3.2], ha'⟩).trans (hC0 (norm_nonneg a))
    have h14 : ‖holeForm (ε ^ 2) a (w a) / a‖ ≤ 3 * |C₀| * c * (1 + 2 / ρ) := by
      rw [norm_div, div_le_iff₀ ((half_pos hρ).trans_le ha)]
      have h15 : 1 ≤ 2 / ρ * ‖a‖ := by
        rw [div_mul_eq_mul_div, one_le_div hρ]
        linarith
      have h16 : ‖holeForm (ε ^ 2) a (w a)‖ ≤ ‖holeForm (ε ^ 2) a (w a) - x‖ + |x| := by
        have h17 := norm_add_le (holeForm (ε ^ 2) a (w a) - x) (x : ℂ)
        rwa [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at h17
      have h17 := mul_le_mul_of_nonneg_left h15 (a := 3 * |C₀| * c) (by positivity)
      linarith
    have h15 : ‖(1 - holeScale ε a) / holeScale ε a‖ ≤ 2 * K * ε := by
      rw [norm_div, norm_sub_rev]
      exact (div_le_div₀ (mul_nonneg hK0 hε.1.le) (hq ha) (by norm_num) (hq1 ha).2).trans_eq
        (by ring)
    have h16 : holeForm (ε ^ 2) a (w a) / (a * holeScale ε a) - f a - x * a⁻¹ =
        holeForm (ε ^ 2) a (w a) / a - (x / a + f a) +
          holeForm (ε ^ 2) a (w a) / a * ((1 - holeScale ε a) / holeScale ε a) := by
      field_simp [hq0 ha, ha0 ha]
      ring
    have h17 := norm_add_le (holeForm (ε ^ 2) a (w a) / a - (x / a + f a))
      (holeForm (ε ^ 2) a (w a) / a * ((1 - holeScale ε a) / holeScale ε a))
    rw [norm_mul] at h17
    have h18 := mul_le_mul h14 h15 (norm_nonneg _) (by positivity)
    rw [h16]
    linarith
  · exact (h8 a ⟨by linarith [h3.2], ha'⟩ ha).2.trans (hC1 hε.1.le)
  · have h12 := (h11 ε ⟨(hnorm hε.1.le).ge, by rw [hnorm hε.1.le]; linarith [h3.2]⟩).trans
      (hC1 (norm_nonneg _))
    rw [hnorm hε.1.le] at h12
    refine le_trans ?_ h12
    have h13 := Complex.abs_re_le_norm (holeForm (ε ^ 2) ε (w ε) - x)
    rwa [Complex.sub_re, Complex.ofReal_re] at h13

/-- Tangent vectors are the vectors whose coordinates are zero. -/
theorem exists_eq_smul_holeTangent {ε : ℝ} {a : ℂ} (ha : a ≠ 0) {z : Fin 3 → ℂ}
    (h : holeForm (ε ^ 2) a z = 0) (h2 : z 2 = 0) : ∃ c : ℂ, z = c • holeTangent (a / ε) := by
  have h1 : ((a / ε) ^ 2)⁻¹ = ε ^ 2 / a ^ 2 := by rw [div_pow, inv_div]
  refine ⟨(z 0 + Complex.I * z 1) / 2, funext fun k => ?_⟩
  rw [holeForm_apply, Complex.ofReal_pow] at h
  have h3 : (z 0 - Complex.I * z 1) / 2 =
      -(ε ^ 2 / a ^ 2 * ((z 0 + Complex.I * z 1) / 2)) := by
    field_simp at h ⊢
    linear_combination h
  fin_cases k
  · change z 0 = (z 0 + Complex.I * z 1) / 2 * (1 - ((a / ε) ^ 2)⁻¹)
    rw [h1]
    linear_combination h3
  · change z 1 = (z 0 + Complex.I * z 1) / 2 * (-Complex.I * (1 + ((a / ε) ^ 2)⁻¹))
    rw [h1]
    linear_combination Complex.I * h3 + z 1 * Complex.I_mul_I
  · change z 2 = (z 0 + Complex.I * z 1) / 2 * 0
    rw [h2, mul_zero]

/-- Transport of vectors to the curves with a hole in the coordinates. -/
theorem holeForm_transport (ε : ℝ) {a : ℂ} (ha : a ≠ 0) (z : Fin 3 → ℂ) :
    let y : Fin 3 → ℂ := ((z 0 + Complex.I * z 1) / 2) •
          (![1, -Complex.I, 0] - (ε ^ 2 / a ^ 2 : ℂ) • ![1, Complex.I, 0]) +
        ((z 0 - Complex.I * z 1) / 2 * (1 + √5 * ε / a + ε ^ 2 / a ^ 2)) • ![1, Complex.I, 0] +
        z 2 • ![0, 0, 1]
    holeForm (ε ^ 2) a y = a * holeScale ε a * Hole.normalForm z ∧ y 2 = z 2 := by
  intro y
  have h0 : y 0 = (z 0 + Complex.I * z 1) / 2 * (1 - ε ^ 2 / a ^ 2) +
      (z 0 - Complex.I * z 1) / 2 * holeScale ε a := by
    simp [y, holeScale]
  have h1 : y 1 = (z 0 + Complex.I * z 1) / 2 * (-Complex.I - ε ^ 2 / a ^ 2 * Complex.I) +
      (z 0 - Complex.I * z 1) / 2 * holeScale ε a * Complex.I := by
    simp [y, holeScale]
  refine ⟨?_, by simp [y]⟩
  rw [holeForm_apply, h0, h1, Hole.normalForm_apply, Complex.ofReal_pow]
  have h2 : (ε : ℂ) ^ 2 / a = a * (ε ^ 2 / a ^ 2) := by field_simp
  rw [h2]
  linear_combination a * (ε ^ 2 / a ^ 2 - 1) / 2 * ((z 0 - Complex.I * z 1) / 2 * holeScale ε a -
    (z 0 + Complex.I * z 1) / 2 * (1 + ε ^ 2 / a ^ 2)) * Complex.I_mul_I

variable {e : ℂ → Fin 3 → ℂ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {J' : ℝ → EndoField E X} {i : M → X}
  {t₀ : ℝ} {u : BareMap (range i)} {B : Hole J' i t₀ u}

/-- **Solutions over the thin parts** of the curves with a hole are near sections over the disc with
a simple pole. -/
theorem Hole.Turns.exists_splits (T : B.Turns N W) (hN : IsHoleModel N W e) (hW : SplitsHole W)
    (hu : IsBorderedCurve (J' t₀) i u.toFun)
    (hB : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsBorderedCurve (J' (B.time (ε ^ 2))) i (B.curve (ε ^ 2)).toFun)
    {ρ : ℝ} (hρ : ρ ∈ Ioo 0 T.size) {β : u.carrier → ℝ} (hβ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ β)
    (hβs : tsupport β ⊆ B.disc '' ball 0 (5 / 8 * ρ))
    (hβ1 : ∀ p ∈ B.disc '' closedBall 0 (ρ / 2), β =ᶠ[𝓝 p] 1)
    {ψ : ∀ ε : ℝ, (B.curve (ε ^ 2)).carrier → u.carrier}
    (hψ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsCommonPart (J' t₀) (J' (B.time (ε ^ 2))) i u.toFun
      (B.curve (ε ^ 2)).toFun (B.disc '' ball 0 (ρ / 2))ᶜ (B.map (ε ^ 2)) (ψ ε) (T.transport ε)
      (T.transportInv ε) T.limit (T.turn ε))
    {L : Fin 4 → u.carrier → E →L[ℝ] ℝ}
    (hL : ∀ p ∈ B.disc '' ball 0 ρ, ∀ (v : E) (c : ℝ), (∀ k, |L k p v| ≤ c) →
      ‖normalForm (chartVector (E := E) (B.chart 0) (u.toFun p) v)‖ ≤ 2 * c ∧
        ‖chartVector (E := E) (B.chart 0) (u.toFun p) v 2‖ ≤ 2 * c) :
    ∃ C : ℝ, ∀ κ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ w ∈ normalSections (B.curve (ε ^ 2)).toFun i (T.turn ε),
      (∀ p ∉ B.map (ε ^ 2) '' (B.disc '' ball 0 ρ)ᶜ,
        bundleOperator (J' (B.time (ε ^ 2))) (B.curve (ε ^ 2)).toFun
          (fun p => -(T.turn ε p).comp (T.turn ε p)) (fun p => t • T.term ε p) w p = 0) →
      ∃ z ∈ normalSections u.toFun i T.limit, ∃ (x : ℝ) (a : Fin 4 → u.carrier → ℝ),
        (∀ p ∉ B.disc '' closedBall 0 (5 / 8 * ρ),
          z p = T.transportInv ε p (w (B.map (ε ^ 2) p))) ∧
        (∀ p ∈ B.disc '' ball 0 ρ, normalOperator (J' t₀) u.toFun T.limit 0 z p +
            x • flatForm (B.chart 0) u.toFun β (fun q => (B.coord q)⁻¹ • ![1, Complex.I, 0]) p =
          ∑ j, a j p • flatForm (B.chart 0) u.toFun β (fun _ => flatFrame ![1, Complex.I, 0] j) p) ∧
        (z = 0 → w = 0) ∧
        ∀ c : ℝ, (∀ k, ∀ p ∈ B.disc '' ball 0 ρ \ B.disc '' closedBall 0 (5 / 8 * ρ),
            |L k p (z p)| ≤ c) →
          (∀ j p, |a j p| ≤ κ * c) ∧ |x| ≤ C * c ∧
            |(chartVector (E := E) (B.chart 0) (u.toFun (B.disc 0)) (z (B.disc 0)) 2).im -
              t * ε⁻¹ * x| ≤ κ * (1 + t * ε⁻¹) * c ∧
            |(holeForm (ε ^ 2) ε (B.thinField (ε ^ 2) w ε)).re - x| ≤ κ * c := by
  obtain ⟨C, hC0, hC⟩ := hW.exists_parts hρ.1
  refine ⟨C, fun κ hκ => ?_⟩
  have hCκ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε < κ := by
    have h1 : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 (C * 0)) := (continuous_const_mul C).tendsto 0
    rw [mul_zero] at h1
    exact nhdsWithin_le_nhds (h1.eventually (gt_mem_nhds hκ))
  filter_upwards [hC, hCκ, T.eventually_thinField hN hB ⟨hρ.1, hρ.2.le⟩, hψ,
    nhdsWithin_le_nhds T.transport_disc, Ioo_mem_nhdsGT (show 0 < ρ / 8 by linarith [hρ.1])]
    with ε h1 h2 h3 h4 h5 hε t ht w hw h0
  obtain ⟨h6, h7, h8, h9, h10⟩ := h3 t w hw h0
  obtain ⟨x, f, g, hf, hg, h11, h12⟩ := h1 t ht _ h6 h8 h9
  set z : ℂ → Fin 3 → ℂ := B.thinField (ε ^ 2) w with hz
  let z' (p : u.carrier) : E := T.transportInv ε p (w (B.map (ε ^ 2) p))
  have hρB : ρ < B.radius := hρ.2.trans T.size_lt
  have hr : ε ^ 2 ∈ Ioo 0 (B.radius ^ 2) :=
    ⟨pow_pos hε.1 2, pow_lt_pow_left₀ (by linarith [hε.2, hρ.1]) hε.1.le two_ne_zero⟩
  have hball {a : ℂ} (ha : ‖a‖ < ρ) : a ∈ ball 0 B.radius := mem_ball_zero_iff.2 (ha.trans hρB)
  have hflat := T.isFlatPart.mono (image_mono (ball_subset_ball hρ.2.le))
    (B.isOpen_image_disc isOpen_ball (ball_subset_ball hρB.le))
  have hK {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) (ha' : ‖a‖ < ρ) :
      B.disc a ∈ (B.disc '' ball 0 (ρ / 2))ᶜ := by
    rw [mem_compl_iff, B.disc_mem_image_iff (ball_subset_ball (by linarith [hρ.1])) (hball ha'),
      mem_ball_zero_iff]
    exact ha.not_gt
  have ha0 {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) : a ≠ 0 :=
    norm_pos_iff.1 ((half_pos hρ.1).trans_le ha)
  have hq {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) : holeScale ε a ≠ 0 :=
    holeScale_ne_zero hε.1 (by linarith [hε.2])
  -- the section off the node in coordinates
  let m (a : ℂ) : ℂ := holeForm (ε ^ 2) a (z a) / (a * holeScale ε a)
  have hz' {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) (ha' : ‖a‖ < ρ) :
      normalForm (chartVector (E := E) (B.chart 0) (u.toFun (B.disc a)) (z' (B.disc a))) = m a ∧
        chartVector (E := E) (B.chart 0) (u.toFun (B.disc a)) (z' (B.disc a)) 2 = z a 2 := by
    have h13 := h5 a (mem_ball_zero_iff.2 (ha'.trans hρ.2)) (ha0 ha) (by
      nlinarith [hε.1, hε.2, hρ.1, hρ.2]) (z' (B.disc a))
    rw [(h4.symm_apply _ (hK ha ha') _).2, (B.chart_curve hr (ha'.trans hρB)
      (pow_le_pow_left₀ hε.1.le (by linarith [hε.2]) 2)).1] at h13
    obtain ⟨h14, h15⟩ := holeForm_transport ε (ha0 ha)
      (chartVector (E := E) (B.chart 0) (u.toFun (B.disc a)) (z' (B.disc a)))
    rw [← h13] at h14 h15
    refine ⟨?_, h15.symm⟩
    change _ = holeForm (ε ^ 2) a (z a) / (a * holeScale ε a)
    rw [eq_div_iff (mul_ne_zero (ha0 ha) (hq ha)), mul_comm]
    exact h14.symm
  have hzn {p : u.carrier} (hp : p ∈ (B.disc '' ball 0 (ρ / 2))ᶜ) :
      T.limit p (T.limit p (z' p)) = -z' p := by
    simp only [z']
    rw [← h4.symm_turn hp, ← h4.symm_turn hp, hw.2.1, map_neg]
  have hzc {a : ℂ} (ha : ρ / 2 ≤ ‖a‖) (ha' : ‖a‖ < ρ) :
      chartVector (E := E) (B.chart 0) (u.toFun (B.disc a)) (z' (B.disc a)) =
        m a • ![1, Complex.I, 0] + z a 2 • ![0, 0, 1] := by
    have h13 := hflat.chartVector_normal (p := B.disc a) ⟨a, mem_ball_zero_iff.2 ha', rfl⟩
      (z' (B.disc a))
    rwa [hzn (hK ha ha'), neg_neg, (hz' ha ha').1, (hz' ha ha').2] at h13
  -- holomorphic functions of the coordinate
  have hDT {p : u.carrier} (hp : p ∈ B.disc '' ball 0 ρ) : p ∈ B.disc '' ball 0 T.size :=
    image_mono (ball_subset_ball hρ.2.le) hp
  have hF {F F' : ℂ → ℂ} {p : u.carrier} (hp : p ∈ B.disc '' ball 0 ρ)
      (h : DifferentiableAt ℂ F (B.coord p)) (h' : DifferentiableAt ℂ F' (B.coord p)) :
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) (fun q => F (B.coord q) • ![1, Complex.I, 0] +
          F' (B.coord q) • ![0, 0, 1]) p ∧
        dbar (fun q => F (B.coord q) • ![1, Complex.I, 0] + F' (B.coord q) • ![0, 0, 1]) p = 0 :=
    T.dbar_comp_coord hu (hDT hp) ((h.smul_const _).add (h'.smul_const _))
  let G (p : u.carrier) : Fin 3 → ℂ :=
    f (B.coord p) • ![1, Complex.I, 0] + g (B.coord p) • ![0, 0, 1]
  have hcD {p : u.carrier} (hp : p ∈ B.disc '' ball 0 ρ) : B.coord p ∈ ball 0 ρ := by
    obtain ⟨a, ha, rfl⟩ := hp
    rwa [B.coord_disc (hball (mem_ball_zero_iff.1 ha))]
  have hG (p) (hp : p ∈ B.disc '' ball 0 ρ) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ) ∞ G p := by
    have h13 {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 ρ)) : ContDiffAt ℝ ∞ F (B.coord p) :=
      ((hF.contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (hcD hp))).restrict_scalars ℝ
    exact T.contMDiffAt_comp_coord hu (hDT hp) (((h13 hf).smul contDiffAt_const).add
      ((h13 hg).smul contDiffAt_const))
  have hfc {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 ρ)) {p : u.carrier}
      (hp : p ∈ B.disc '' ball 0 ρ) : DifferentiableAt ℂ F (B.coord p) :=
    hF.differentiableAt (isOpen_ball.mem_nhds (hcD hp))
  have hβD : tsupport β ⊆ B.disc '' ball 0 ρ :=
    hβs.trans (image_mono (ball_subset_ball (by linarith [hρ.1])))
  have hsec : (fun p => (1 - β p) • z' p) ∈ normalSections u.toFun i T.limit := by
    refine h4.smul_mem_normalSections hu hw (contMDiff_const.sub hβ) fun p hp hpd => ?_
    obtain ⟨a, ha, rfl⟩ := hpd
    exact notMem_tsupport_iff_eventuallyEq.2 ((hβ1 _ ⟨a, ball_subset_closedBall ha, rfl⟩).mono
      fun q hq => by simp [hq]) hp
  let A : Set u.carrier := B.disc '' {a | ρ / 2 ≤ ‖a‖ ∧ ‖a‖ < ρ}
  have hAK {p : u.carrier} (hp : p ∈ A) : p ∈ (B.disc '' ball 0 (ρ / 2))ᶜ := by
    obtain ⟨a, ha, rfl⟩ := hp
    exact hK ha.1 ha.2
  have hβA (p) (hp : p ∈ B.disc '' ball 0 ρ \ A) : ∃ c, β =ᶠ[𝓝 p] fun _ => c := by
    obtain ⟨⟨a, ha, rfl⟩, hpA⟩ := hp
    refine ⟨1, hβ1 _ ⟨a, mem_closedBall_zero_iff.2 (not_lt.1 fun h => hpA ?_), rfl⟩⟩
    exact ⟨a, ⟨h.le, mem_ball_zero_iff.1 ha⟩, rfl⟩
  have hz0 (p) (hp : p ∈ B.disc '' ball 0 ρ) : β =ᶠ[𝓝 p] 1 ∨
      MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, Fin 3 → ℂ)
        (fun q => chartVector (B.chart 0) (u.toFun q) (z' q)) p ∧
      dbar (fun q => chartVector (B.chart 0) (u.toFun q) (z' q)) p = 0 := by
    have hp' := hp
    obtain ⟨a, ha, rfl⟩ := hp'
    have ha' := mem_ball_zero_iff.1 ha
    by_cases ha2 : ‖a‖ ≤ ρ / 2
    · exact .inl (hβ1 _ ⟨a, mem_closedBall_zero_iff.2 ha2, rfl⟩)
    · replace ha2 := not_le.1 ha2
      have h13 : (fun q => chartVector (E := E) (B.chart 0) (u.toFun q) (z' q)) =ᶠ[𝓝 (B.disc a)]
          fun q => m (B.coord q) • ![1, Complex.I, 0] + z (B.coord q) 2 • ![0, 0, 1] := by
        have h14 : IsOpen {b : ℂ | ρ / 2 < ‖b‖ ∧ ‖b‖ < ρ} :=
          (isOpen_lt continuous_const continuous_norm).inter
            (isOpen_lt continuous_norm continuous_const)
        filter_upwards [(B.isOpen_image_disc h14 fun b hb => hball hb.2).mem_nhds
          ⟨a, ⟨ha2, ha'⟩, rfl⟩]
        rintro _ ⟨b, hb, rfl⟩
        rw [B.coord_disc (hball hb.2)]
        exact hzc hb.1.le hb.2
      have h14 := h10 a (by linarith [hε.2]) ha'
      have h15 : DifferentiableAt ℂ m a := by
        refine h14.1.div ?_ (mul_ne_zero (ha0 ha2.le) (hq ha2.le))
        have := ha0 ha2.le
        unfold holeScale
        fun_prop (disch := simpa using this)
      rw [← B.coord_disc (hball ha')] at h14 h15
      obtain ⟨h16, h17⟩ := hF hp h15 h14.2
      refine .inr ⟨h16.congr_of_eventuallyEq h13, ?_⟩
      rw [dbar, h13.mfderiv_eq]
      exact h17
  obtain ⟨z₁, hz₁, a, h13, h14, h15, h16⟩ := hflat.exists_near_section hu hβ hβD hsec (G := G)
    (fun p hp => ⟨hG p hp, ⟨_, _, rfl⟩, fun hpb => absurd (hflat.im_eq_zero p hp hpb 1) (by simp)⟩)
    (fun p hp => (hF hp (hfc hf hp) (hfc hg hp)).2) (A := A)
    (image_mono fun a ha => mem_ball_zero_iff.2 ha.2) hβA (fun p hp => hzn (hAK hp)) hz0
    (fun p => (B.coord p)⁻¹) x
  have hz₁' {p : u.carrier} (hp : p ∉ B.disc '' closedBall 0 (5 / 8 * ρ)) : z₁ p = z' p :=
    h13 p (image_eq_zero_of_notMem_tsupport fun h =>
      hp (hβs.trans (image_mono ball_subset_closedBall) h))
  have hout {a : ℂ} (ha : 3 / 4 * ρ ≤ ‖a‖) (ha' : ‖a‖ < ρ) :
      B.disc a ∉ B.disc '' closedBall 0 (5 / 8 * ρ) := by
    rw [B.disc_mem_image_iff (closedBall_subset_ball (by linarith [hρ.1])) (hball ha'),
      mem_closedBall_zero_iff]
    linarith [hρ.1]
  refine ⟨z₁, hz₁, x, a, fun p hp => hz₁' hp, h15, fun h17 => ?_, fun c hc => ?_⟩
  · have h18 := h11 fun a ha ha' => by
      have h19 : ρ / 2 ≤ ‖a‖ := by linarith [hρ.1]
      have h20 := hz' h19 ha'
      rw [← hz₁' (hout ha ha'), h17, Pi.zero_apply, map_zero, map_zero] at h20
      refine ⟨?_, h20.2.symm⟩
      exact (div_eq_zero_iff.1 h20.1.symm).resolve_right (mul_ne_zero (ha0 h19) (hq h19))
    funext y
    obtain ⟨x, hx, rfl⟩ := (B.bijOn_map _ hr).surjOn (mem_univ y)
    by_cases hxD : x ∈ B.disc '' ball 0 ρ
    · obtain ⟨a, ha, rfl⟩ := hxD
      have ha' := mem_ball_zero_iff.1 ha
      have haε : ε ≤ ‖a‖ := by
        by_contra h
        exact hx ⟨a, pow_lt_pow_left₀ (not_le.1 h) (norm_nonneg a) two_ne_zero, rfl⟩
      obtain ⟨h19, h20⟩ := h18 a haε ha'
      have h21 := h7 a haε ha'
      have h22 : a / ε ∈ {s : ℂ | 9 / 10 < ‖s‖} := by
        change 9 / 10 < ‖a / ε‖
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hε.1.le]
        exact lt_of_lt_of_le (by norm_num) ((one_le_div hε.1).2 haε)
      rw [(hN.1.turn_eq_zero_iff _ h22 _).2 (exists_eq_smul_holeTangent
        (norm_pos_iff.1 (hε.1.trans_le haε)) h19 h20), map_zero] at h21
      exact B.isFlatChart.injective_mfderiv _ (B.chart_curve hr (ha'.trans hρB)
        (pow_le_pow_left₀ hε.1.le haε 2)).2.1 ((neg_eq_zero.1 h21.symm).trans (map_zero _).symm)
    · have hxK : x ∈ (B.disc '' ball 0 (ρ / 2))ᶜ :=
        fun h => hxD (image_mono (ball_subset_ball (by linarith [hρ.1])) h)
      have h19 := hz₁' fun h => hxD (image_mono (closedBall_subset_ball (by linarith [hρ.1])) h)
      rw [h17] at h19
      rw [← (h4.symm_apply x hxK (w (B.map (ε ^ 2) x))).2]
      exact (congrArg _ h19.symm).trans (map_zero _)
  · have hc' (a : ℂ) (ha : 3 / 4 * ρ ≤ ‖a‖) (ha' : ‖a‖ < ρ) :
        ‖m a‖ ≤ 2 * c ∧ ‖z a 2‖ ≤ 2 * c := by
      have h17 := hL (B.disc a) ⟨a, mem_ball_zero_iff.2 ha', rfl⟩ (z₁ (B.disc a)) c fun k =>
        hc k _ ⟨⟨a, mem_ball_zero_iff.2 ha', rfl⟩, hout ha ha'⟩
      have h18 := hz' (by linarith [hρ.1]) ha'
      rwa [hz₁' (hout ha ha'), h18.1, h18.2] at h17
    obtain ⟨h17, h18, h19, h20⟩ := h12 c hc'
    have hc0 : 0 ≤ c := by
      have h21 : ‖((7 / 8 * ρ : ℝ) : ℂ)‖ = 7 / 8 * ρ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hρ.1])]
      have h22 := (norm_nonneg _).trans (hc' (7 / 8 * ρ : ℝ) (by linarith [hρ.1])
        (by linarith [hρ.1])).1
      linarith
    have hCc : C * ε * c ≤ κ * c := mul_le_mul_of_nonneg_right h2.le hc0
    have hGb {b : ℂ} (hb : ‖b‖ < ρ) : normalForm (G (B.disc b)) = f b ∧ G (B.disc b) 2 = g b := by
      have h21 := hflat.form_apply (B.disc b) ⟨b, mem_ball_zero_iff.2 hb, rfl⟩
      simp only [G, B.coord_disc (hball hb), map_add, map_smul, h21.1, h21.2]
      simp
    refine ⟨fun j p => ?_, h19, ?_, h20.trans hCc⟩
    · rcases h16 j p with h21 | ⟨⟨b, hb, rfl⟩, h21⟩
      · rw [h21, abs_zero]
        exact mul_nonneg hκ.le hc0
      · refine h21.trans (max_le ?_ ?_)
        · rw [map_sub, (hz' hb.1 hb.2).1, (hGb hb.2).1, B.coord_disc (hball hb.2)]
          exact (h17 b hb.1 hb.2).1.trans hCc
        · rw [Pi.sub_apply, (hz' hb.1 hb.2).2, (hGb hb.2).2]
          exact (h17 b hb.1 hb.2).2.trans hCc
    · have h0' : ‖(0 : ℂ)‖ < ρ := norm_zero.trans_lt hρ.1
      rw [h14 _ ⟨0, mem_ball_self hρ.1, rfl⟩
        (hβ1 _ ⟨0, mem_closedBall_self (half_pos hρ.1).le, rfl⟩).eq_of_nhds, (hGb h0').2]
      rw [div_eq_mul_inv] at h18
      refine h18.trans (mul_le_mul_of_nonneg_right ?_ hc0)
      have h21 : C * t = C * ε * (t * ε⁻¹) := by
        field_simp [hε.1.ne']
      have h22 : 0 ≤ t * ε⁻¹ := mul_nonneg ht.1 (inv_nonneg.2 hε.1.le)
      rw [h21]
      exact mul_le_mul h2.le (by linarith) h22 hκ.le

end BareCurves
