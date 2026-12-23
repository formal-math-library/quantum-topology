/-
The mean square of the difference from a disc near an edge of the strip.
-/
import Canon.Lemmas.FloerAnalysis.GenericCurves.StripTuples
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Coordinates
import Canon.Lemmas.FloerAnalysis.NearbyStrips.RealEnd
import Canon.Lemmas.FloerAnalysis.NearbyStrips.Tube

/-!
# No concentration at the edges

The difference of a nearby holomorphic map of a narrower strip from a holomorphic disc is
controlled, in the mean square over a line near an edge, by a line further inside and the imaginary
part at the edge.

## Main result

* `FloerAnalysis.NearbyStrips.exists_edge_le`
-/

open Complex Filter FloerAnalysis.TR HeegaardFloer MeasureTheory Metric Set Topology
open FloerAnalysis.GenericCurves (contMDiffAt_stripForm)
open scoped ContDiff ENNReal Manifold

noncomputable section

namespace FloerAnalysis.NearbyStrips

section Vectors

variable {g : ℕ} {v w : Fin g → ℂ} {L : (Fin g → ℂ) →L[ℝ] (Fin g → ℂ)} {K ε : ℝ}

/-- A vector that is nearly the image of another one under a linear isomorphism. -/
private theorem norm_sq_le_and_le (hK : 0 ≤ K) (hε : 0 ≤ ε) (hε1 : 2 * (K + 1) * ε ≤ 1)
    (hL : ∀ v, ‖v‖ ≤ K * ‖L v‖ ∧ ‖L v‖ ≤ K * ‖v‖) (hw : ‖w - L v‖ ≤ ε * ‖v‖) :
    ‖w‖ ^ 2 ≤ 4 * (K + 1) ^ 2 * ‖v‖ ^ 2 ∧ ‖v‖ ^ 2 ≤ 4 * (K + 1) ^ 2 * ‖w‖ ^ 2 := by
  have h0 : 0 ≤ K * ε := mul_nonneg hK hε
  have h1 : ‖w‖ ≤ ‖w - L v‖ + ‖L v‖ := by simpa using norm_add_le (w - L v) (L v)
  have h2 : ‖L v‖ ≤ ‖w‖ + ‖w - L v‖ := by simpa using norm_sub_le w (w - L v)
  have h3 : ‖w‖ ≤ 2 * (K + 1) * ‖v‖ := by nlinarith [(hL v).2, norm_nonneg v]
  have h4 : ‖v‖ ≤ 2 * (K + 1) * ‖w‖ := by
    nlinarith [(hL v).1, norm_nonneg v, norm_nonneg w, mul_le_mul_of_nonneg_left h2 hK,
      mul_le_mul_of_nonneg_left hw hK]
  have h5 : 4 * (K + 1) ^ 2 = (2 * (K + 1)) ^ 2 := by ring
  rw [h5, ← mul_pow, ← mul_pow]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) h3 2, pow_le_pow_left₀ (norm_nonneg _) h4 2⟩

/-- The imaginary part of a vector that is nearly the image of another one under a linear map that
is one on the real vectors. -/
private theorem im_sq_le (hK : 0 ≤ K) (hL : ∀ v, ‖L v‖ ≤ K * ‖v‖)
    (hL1 : ∀ v ∈ realVectors g, L v = v) (hw : ‖w - L v‖ ≤ ε * ‖v‖) (k : Fin g) :
    (w k).im ^ 2 ≤ 4 * (K + 1) ^ 2 * ‖TorusChart.coordIm g v‖ ^ 2 + 2 * ε ^ 2 * ‖v‖ ^ 2 := by
  set r : Fin g → ℂ := fun k => (v k).re
  have h1 : ‖v - r‖ ≤ ‖TorusChart.coordIm g v‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => ?_
    have h2 : (v - r) k = (v k).im * I := by
      rw [Pi.sub_apply, sub_eq_iff_eq_add', re_add_im]
    rw [h2, norm_mul, norm_I, mul_one, norm_real]
    exact norm_le_pi_norm (TorusChart.coordIm g v) k
  have h2 : w k = (w - L v) k + L (v - r) k + r k := by
    rw [map_sub, hL1 r fun k => ofReal_im _]
    simp only [Pi.sub_apply]
    ring
  have h3 : |(w k).im| ≤ ε * ‖v‖ + K * ‖TorusChart.coordIm g v‖ := by
    rw [h2, add_im, add_im, ofReal_im, add_zero]
    exact (abs_add_le _ _).trans (add_le_add ((abs_im_le_norm _).trans
      ((norm_le_pi_norm _ k).trans hw)) ((abs_im_le_norm _).trans ((norm_le_pi_norm _ k).trans
        ((hL _).trans (mul_le_mul_of_nonneg_left h1 hK)))))
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) h3 2).trans ?_
  have h4 : K ^ 2 ≤ 2 * (K + 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (ε * ‖v‖ - K * ‖TorusChart.coordIm g v‖),
    mul_le_mul_of_nonneg_right h4 (sq_nonneg ‖TorusChart.coordIm g v‖)]

end Vectors

/-! ### The disc -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [CompactSpace X] [T2Space X]
  {Tα Tβ : Set X} {x y : X} {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {u : C(closedBall (0 : ℂ) 1, X)} {ξ : StripSections d p} (hp : 2 < p) (hp' : p ≠ ⊤)
  (h : IsDiscChart Tα Tβ x y Φ Ψ V W ρ R)
  (hΦ : IsStripCoeff (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ (R + 1)
    (chartLead Φ fun _ => complexStructurePath _) (chartZero Φ fun _ => complexStructurePath _))
  (hhol : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) (complexStructurePath _) u) (hξ : IsSectionOf Φ ρ ξ u)

include hp hp' h hΦ hhol hξ

/-- The difference of a nearby map from the disc in holomorphic coordinates near a point of an
edge. -/
private theorem exists_difference : ∃ K ≥ 0, ∀ η > 0, ∃ κ > 0,
    ∃ O ∈ 𝓝ˢ (diagonal X), ∀ μ > 0, ∀ U : ℂ → X,
      IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U →
      ContinuousOn (gap Ψ (CR.rep ξ) U) {ζ | ζ.re ∈ Icc μ (1 - μ)} ∧
        ∀ j t₀ : ℝ, j = 0 ∨ j = 1 → ∃ h : ℂ → Fin d → ℂ, ∀ ζ : ℂ, ζ.re ∈ Icc μ (1 - μ) →
          |ζ.re - j| ≤ κ → |ζ.im - t₀| ≤ κ → (∀ k, AnalyticAt ℂ (fun z => h z k) ζ) ∧
            ‖h ζ‖ ^ 2 ≤ K * ‖gap Ψ (CR.rep ξ) U ζ‖ ^ 2 ∧
            ‖gap Ψ (CR.rep ξ) U ζ‖ ^ 2 ≤ K * ‖h ζ‖ ^ 2 ∧ ∀ k, (h ζ k).im ^ 2 ≤
              K * ‖TorusChart.coordIm d (gap Ψ (CR.rep ξ) U ζ)‖ ^ 2 +
                η * ‖gap Ψ (CR.rep ξ) U ζ‖ ^ 2 := by
  obtain ⟨K₀, h1⟩ := exists_coordinates hp hp' h hΦ hξ
  refine ⟨4 * (|K₀| + 1) ^ 2, by positivity, fun η hη => ?_⟩
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, 2 * (|K₀| + 1) * ε ≤ 1 ∧ 2 * ε ^ 2 ≤ η := by
    refine ⟨min (2 * (|K₀| + 1))⁻¹ (min 1 (η / 2)), by positivity, ?_, ?_⟩
    · rw [← le_inv_mul_iff₀ (by positivity), mul_one]
      exact min_le_left _ _
    · have h2 := min_le_right (2 * (|K₀| + 1))⁻¹ (min 1 (η / 2))
      have h3 : 0 < min (2 * (|K₀| + 1))⁻¹ (min 1 (η / 2)) := by positivity
      nlinarith [h2.trans (min_le_left _ _), h2.trans (min_le_right _ _)]
  obtain ⟨δ, hδ, O, hO, h2⟩ := h1 ε hε
  refine ⟨δ, hδ, O, hO, fun μ hμ U hU => ⟨hU.continuousOn_gap h ξ (fun q hq z hz => ?_) hμ.le,
    fun j t₀ hj => ?_⟩⟩
  · obtain ⟨N, F, L, -, -, -, -, h3⟩ := h2 q hq
    exact (h3 q hq ((dist_self q).trans_le hδ.le) z hz).2.2.1
  · obtain ⟨N, F, L, hN, hF, hL, hL1, h3⟩ := h2 (j, t₀)
      ⟨by rcases hj with rfl | rfl <;> simp, mem_univ _⟩
    refine ⟨fun ζ => F (U ζ) - F (stripForm u (ζ.re, ζ.im)), fun ζ hζ hζj hζt => ?_⟩
    have h4 := h3 (ζ.re, ζ.im) ⟨⟨hμ.le.trans hζ.1, by linarith [hζ.2]⟩, mem_univ _⟩
      (max_le hζj hζt) (U ζ) (hU.mem ζ hζ)
    have hL' (v : Fin d → ℂ) : ‖v‖ ≤ |K₀| * ‖L v‖ ∧ ‖L v‖ ≤ |K₀| * ‖v‖ :=
      ⟨(hL v).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)),
        (hL v).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))⟩
    have h5 := norm_sq_le_and_le (abs_nonneg _) hε.le hε1 hL' h4.2.2.2
    refine ⟨fun k => ?_, h5.1, h5.2, fun k => (im_sq_le (abs_nonneg _) (fun v => (hL' v).2) (hL1 hj)
      h4.2.2.2 k).trans (add_le_add_right (mul_le_mul_of_nonneg_right hε2 (sq_nonneg _)) _)⟩
    have h6 := ((hF.contMDiffAt (hN.mem_nhds h4.2.1)).comp ζ (hU.contMDiffAt ζ hζ)).contDiffAt.sub
      ((hF.contMDiffAt (hN.mem_nhds h4.1)).comp (f := fun ζ : ℂ => stripForm u (ζ.re, ζ.im)) ζ
        (contMDiffAt_stripForm hhol ⟨hμ.trans_le hζ.1, by linarith [hζ.2]⟩)).contDiffAt
    exact analyticAt_pi_iff.1 h6.analyticAt k

/-- The mean square of the difference over a short piece of a line near an edge. -/
private theorem exists_piece_le : ∃ C κ : ℝ, 0 < κ ∧
    ∃ O ∈ 𝓝ˢ (diagonal X), ∀ μ > 0, ∀ U : ℂ → X,
      IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U →
      ContinuousOn (gap Ψ (CR.rep ξ) U) {ζ | ζ.re ∈ Icc μ (1 - μ)} ∧
        ∀ j s₁ s₂ e e' : ℝ, j = 0 ∨ j = 1 → s₁ ≤ s₂ → (e = s₁ ∧ e' = s₂ ∨ e = s₂ ∧ e' = s₁) →
          e = μ ∨ e = 1 - μ → (∀ s ∈ Icc s₁ s₂, |s - j| ≤ κ ∧ s ∈ Icc μ (1 - μ)) →
          ∀ T, ∀ t₀ ∈ Icc T (T + 1), ∀ τ ∈ Icc 0 κ, ∀ s ∈ Icc s₁ s₂,
            ∫ t in t₀..(t₀ + τ), ‖gap Ψ (CR.rep ξ) U ⟨s, t⟩‖ ^ 2 ≤
              C * ((∫ t in (T - 1)..(T + 2), ‖gap Ψ (CR.rep ξ) U ⟨e', t⟩‖ ^ 2 +
                edgeGap Ψ (CR.rep ξ) U μ t) + ∫ s in s₁..s₂, ∫ t in (T - 1)..(T + 2),
                  ‖gap Ψ (CR.rep ξ) U ⟨s, t⟩‖ ^ 2) := by
  obtain ⟨K, hK, h1⟩ := exists_difference hp hp' h hΦ hhol hξ
  have hη : 0 < (4 * d * K + 1)⁻¹ := by positivity
  obtain ⟨δ, hδ, O, hO, h2⟩ := h1 _ hη
  obtain ⟨κ, hκ, hκδ, hκ1⟩ : ∃ κ > 0, 2 * κ ≤ δ ∧ 4 * κ ≤ 1 :=
    ⟨min (δ / 2) (1 / 4), by positivity, by linarith [min_le_left (δ / 2) (1 / 4)],
      by linarith [min_le_right (δ / 2) (1 / 4)]⟩
  obtain ⟨M, hM⟩ := exists_cutoff hκ
  refine ⟨5 * d * K ^ 2 * (M + 1), κ, hκ, O, hO, fun μ hμ U hU => ?_⟩
  obtain ⟨hc, h3⟩ := h2 μ hμ U hU
  refine ⟨hc, fun j s₁ s₂ e e' hj hs he hμe hsj T t₀ ht₀ τ hτ s hs' => ?_⟩
  obtain ⟨χ, hχ, hχc, hχt, hχ1, hχ2, hM1, hM2⟩ := hM t₀
  obtain ⟨f, hf⟩ := h3 j t₀ hj
  have he1 : e ∈ Icc s₁ s₂ := by
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [left_mem_Icc.2 hs, right_mem_Icc.2 hs]
  have hμ1 : μ ≤ 1 - μ := (hsj s hs').2.1.trans (hsj s hs').2.2
  have hf' (z : ℂ) (hz : z.re ∈ Icc s₁ s₂) (hz' : z.im ∈ tsupport χ) :=
    hf z (hsj _ hz).2 ((hsj _ hz).1.trans (by linarith)) ((abs_sub_le_iff.2
      ⟨by linarith [(hχt hz').2], by linarith [(hχt hz').1]⟩ : _ ≤ 2 * κ).trans hκδ)
  have hN : ContinuousOn (fun z => ‖gap Ψ (CR.rep ξ) U z‖ ^ 2) {z | z.re ∈ Icc s₁ s₂} :=
    ((hc.mono fun z hz => (hsj _ hz).2).norm.pow 2)
  have hI : Continuous (edgeGap Ψ (CR.rep ξ) U μ) :=
    (((TorusChart.coordIm d).continuous.comp (hc.comp_continuous (continuous_line μ) fun _ =>
      ⟨le_rfl, hμ1⟩)).norm.pow 2).add (((TorusChart.coordIm d).continuous.comp
        (hc.comp_continuous (continuous_line (1 - μ)) fun _ => ⟨hμ1, le_rfl⟩)).norm.pow 2)
  have h4 := integral_le_of_real_end hs (by linarith : T - 1 ≤ T + 2) he hχ hχc (fun t ht =>
    ⟨by linarith [(hχt ht).1, ht₀.1], by linarith [(hχt ht).2, ht₀.2]⟩) hχ2 hM1
    (fun k z hz hz' => (hf' z hz hz').1 k) hN (fun z => sq_nonneg _) hK
    (fun z hz hz' => (hf' z hz hz').2.1) (fun z hz hz' => (hf' z hz hz').2.2.1) hI
    (fun t => by rw [edgeGap]; positivity) hη.le ?_ (fun t ht k => ?_) ?_ hM2 hs'
  · refine le_trans ?_ h4
    have h5 : ∫ t in t₀..(t₀ + τ), ‖gap Ψ (CR.rep ξ) U ⟨s, t⟩‖ ^ 2 =
        ∫ t in Ioc t₀ (t₀ + τ), χ t ^ 2 * ‖gap Ψ (CR.rep ξ) U ⟨s, t⟩‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith [hτ.1])]
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [hχ1 t ⟨by linarith [ht.1], by linarith [ht.2, hτ.2]⟩, one_pow, one_mul]
    rw [h5]
    exact setIntegral_le_integral (integrable_sq_smul hχ.continuous hχc fun t _ =>
      (hN.comp_continuous (continuous_line s) fun _ => hs').continuousAt)
        (.of_forall fun t => by positivity)
  · rw [mul_right_comm, mul_inv_le_iff₀ (by positivity)]
    linarith
  · refine ((hf' ⟨e, t⟩ he1 ht).2.2.2 k).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left ?_ hK) _)
    rw [edgeGap]
    rcases hμe with rfl | rfl
    exacts [le_add_of_nonneg_right (sq_nonneg _), le_add_of_nonneg_left (sq_nonneg _)]
  · linarith [(hsj s₁ (left_mem_Icc.2 hs)).2.1, (hsj s₂ (right_mem_Icc.2 hs)).2.2]

/-- **No concentration at the edges**: near an edge the mean square of the difference over a line is
controlled by a line further inside and the imaginary part at the edge. -/
theorem exists_edge_le : ∃ C ℓ : ℝ, 0 < ℓ ∧ ∃ O ∈ 𝓝ˢ (diagonal X),
    ∀ μ > 0, ∀ U : ℂ → X,
      IsNearbyStrip d (fun ζ => stripForm u (ζ.re, ζ.im)) O μ U → ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        ∀ T : ℝ, ∀ r₁ ∈ Ioc μ ℓ, ∀ r ∈ Icc μ r₁,
          let D (r t : ℝ) : ℝ := ‖gap Ψ (CR.rep ξ) U ⟨1 / 2 + σ * (1 / 2 - r), t⟩‖ ^ 2
          ∫ t in T..(T + 1), D r t ≤ C * ((∫ t in (T - 1)..(T + 2), D r₁ t +
            edgeGap Ψ (CR.rep ξ) U μ t) + ∫ r in μ..r₁, ∫ t in (T - 1)..(T + 2), D r t) := by
  obtain ⟨C, κ, hκ, O, hO, h1⟩ := exists_piece_le hp hp' h hΦ hhol hξ
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hκ
  refine ⟨(n + 1 : ℕ) * C, min κ (1 / 2), by positivity, O, hO,
    fun μ hμ U hU σ hσ T r₁ hr₁ r hr => ?_⟩
  intro D
  obtain ⟨hc, h2⟩ := h1 μ hμ U hU
  have hκ1 := hr₁.2.trans (min_le_left _ _)
  have hκ2 := hr₁.2.trans (min_le_right _ _)
  have h3 (t₀ : ℝ) (ht₀ : t₀ ∈ Icc T (T + 1)) (τ : ℝ) (hτ : τ ∈ Icc 0 κ) :
      ∫ t in t₀..(t₀ + τ), D r t ≤ C * ((∫ t in (T - 1)..(T + 2), D r₁ t +
        edgeGap Ψ (CR.rep ξ) U μ t) + ∫ r in μ..r₁, ∫ t in (T - 1)..(T + 2), D r t) := by
    rcases hσ with rfl | rfl
    · have h4 (r : ℝ) : 1 / 2 + 1 * (1 / 2 - r) = 1 - r := by ring
      have h5 := h2 1 (1 - r₁) (1 - μ) (1 - μ) (1 - r₁) (.inr rfl) (by linarith [hr₁.1])
        (.inr ⟨rfl, rfl⟩) (.inr rfl) (fun s hs => ⟨abs_sub_le_iff.2 ⟨by linarith [hs.2],
          by linarith [hs.1]⟩, by linarith [hs.1, hr₁.1], hs.2⟩) T t₀ ht₀ τ hτ (1 - r)
          ⟨by linarith [hr.2], by linarith [hr.1]⟩
      rw [← intervalIntegral.integral_comp_sub_left] at h5
      simpa only [D, h4] using h5
    · have h4 (r : ℝ) : 1 / 2 + -1 * (1 / 2 - r) = r := by ring
      simpa only [D, h4] using h2 0 μ r₁ μ r₁ (.inl rfl) hr₁.1.le (.inl ⟨rfl, rfl⟩) (.inl rfl)
        (fun s hs => ⟨abs_sub_le_iff.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩, hs.1,
          by linarith [hs.2, hr₁.1]⟩) T t₀ ht₀ τ hτ r hr
  have hD : Continuous (D r) := (hc.comp_continuous (continuous_line _) fun t => by
    rcases hσ with rfl | rfl <;> constructor <;> linarith [hr.1, hr.2]).norm.pow 2
  have h4 := intervalIntegral.sum_integral_adjacent_intervals (f := D r) (μ := volume)
    (a := fun i : ℕ => T + i * (1 / (n + 1))) (n := n + 1) fun k _ => hD.intervalIntegrable _ _
  have h5 : T + (n + 1 : ℕ) * (1 / (n + 1 : ℝ)) = T + 1 := by
    rw [Nat.cast_add_one, mul_one_div_cancel (by positivity)]
  rw [h5, Nat.cast_zero, zero_mul, add_zero] at h4
  rw [← h4, mul_assoc, ← nsmul_eq_mul]
  refine (Finset.sum_le_card_nsmul _ _ _ fun k hk => ?_).trans_eq (by rw [Finset.card_range])
  have h6 : (k : ℝ) * (1 / (n + 1)) ≤ (n + 1 : ℕ) * (1 / (n + 1)) := by
    gcongr
    exact (Finset.mem_range.1 hk).le
  have h7 : 0 ≤ (k : ℝ) * (1 / (n + 1)) := by positivity
  rw [Nat.cast_add_one k, add_one_mul, ← add_assoc]
  exact h3 _ ⟨by linarith, by linarith⟩ _ ⟨by positivity, hn.le⟩

end FloerAnalysis.NearbyStrips
