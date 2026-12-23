/-
The type of the two-forms of thin curves.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Volume

/-!
# The type of thin curves

The two-form of a thick curve of width `ε` is invariant under the almost complex structure, up to a
multiple of `1 / ε`. Its support has a volume of the size `ε ^ 2`. So in the mean it is invariant up
to a multiple of `ε`.

## Main result

* `EmbeddedContact.tendsto_setIntegral_abs_sub`
-/

open Filter MeasureTheory Metric Set Topology

namespace EmbeddedContact

/-- The integral of a bounded function with its support in a set that need not be measurable. -/
theorem norm_setIntegral_le_of_support {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {B Z : Set α} (hB : MeasurableSet B) (hμ : μ B ≠ ⊤) {f : α → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ q ∈ B, |f q| ≤ c) (h0 : ∀ q ∈ B, q ∉ Z → f q = 0) :
    ‖∫ q in B, f q ∂μ‖ ≤ c * μ.real (Z ∩ B) := by
  have h1 : ∫⁻ q in B, ENNReal.ofReal ‖f q‖ ∂μ ≤ ENNReal.ofReal c * μ (Z ∩ B) := by
    rw [← Measure.restrict_apply' hB]
    refine (setLIntegral_mono' hB fun q hq => ?_).trans (lintegral_indicator_const_le Z _)
    by_cases hZ : q ∈ Z
    · rw [indicator_of_mem hZ]
      exact ENNReal.ofReal_le_ofReal (hf q hq)
    · simp [h0 q hq hZ]
  have h2 : μ (Z ∩ B) ≠ ⊤ := ne_top_of_le_ne_top hμ (measure_mono inter_subset_right)
  refine (norm_integral_le_lintegral_norm f).trans ((ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2) h1).trans_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]
  rfl

/-- **Thin curves** are of type `(1, 1)` in the mean. -/
theorem tendsto_setIntegral_abs_sub {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {K s ρ : ℝ} {p : ℂ × ℂ}
    {ε : ℕ → ℝ} {Z : ℕ → Set (ℂ × ℂ)} {τ : ℕ → ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} (hs : s < ρ)
    (hε : ∀ᶠ n in atTop, 0 < ε n) (hε0 : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, IsThickCurve J K (ε n) (ball p ρ) (Z n) (τ n) ∧
      ∫ q in ball p ρ, ‖τ n q‖ ≤ K) (x y : ℂ × ℂ) :
    Tendsto (fun n => ∫ q in ball p s, |τ n q ![J q x, J q y] - τ n q ![x, y]|) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := exists_volume_le K
  rcases lt_or_ge s 0 with hs0 | hs0
  · simp [ball_eq_empty.2 hs0.le]
  have h1 : Tendsto (fun n => |K| * ‖x‖ * ‖y‖ * (|C| * |K|) * ε n) atTop (𝓝 0) := by
    simpa using hε0.const_mul (|K| * ‖x‖ * ‖y‖ * (|C| * |K|))
  have h2 : Tendsto (fun n => s + C * ε n) atTop (𝓝 s) := by
    simpa using (hε0.const_mul C).const_add s
  refine squeeze_zero' (.of_forall fun n => integral_nonneg fun q => abs_nonneg _) ?_ h1
  filter_upwards [hε, h, h2.eventually_lt_const hs] with n hn ⟨hτ, hK⟩ hsn
  have h3 := hC J (ε n) _ (Z n) (τ n) hn hτ p s hs0 (closedBall_subset_ball hsn)
  have h4 : IntegrableOn (fun q => ‖τ n q‖) (ball p ρ) := (IntegrableOn.of_bound
    measure_ball_lt_top (hτ.contDiffOn.continuousOn.aestronglyMeasurable measurableSet_ball) _
      (ae_restrict_of_forall_mem measurableSet_ball hτ.norm_le)).norm
  have h5 := (setIntegral_mono_set h4 (.of_forall fun _ => norm_nonneg _)
    (ball_subset_ball hsn.le).eventuallyLE).trans hK
  have h6 := norm_setIntegral_le_of_support (μ := volume) (Z := Z n) measurableSet_ball
    (measure_ball_lt_top (x := p) (r := s)).ne
    (f := fun q => |τ n q ![J q x, J q y] - τ n q ![x, y]|) (c := |K| / ε n * ‖x‖ * ‖y‖)
    (by positivity) (fun q hq => ?_) fun q hq hZ => ?_
  · refine (le_abs_self _).trans (h6.trans ?_)
    have h7 : volume.real (Z n ∩ ball p s) ≤ |C| * ε n ^ 2 * |K| :=
      h3.trans (mul_le_mul (by gcongr; exact le_abs_self C) (h5.trans (le_abs_self K))
        (integral_nonneg fun _ => norm_nonneg _) (by positivity))
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
    field_simp
  · rw [abs_abs]
    refine (hτ.abs_sub_le q (ball_subset_ball hs.le hq) x y).trans ?_
    gcongr
    exact le_abs_self K
  · simp [hτ.eq_zero q (ball_subset_ball hs.le hq) hZ]

end EmbeddedContact
