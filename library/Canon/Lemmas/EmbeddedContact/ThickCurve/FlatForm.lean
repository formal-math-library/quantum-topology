/-
Closed two-forms near horizontal discs which are flat at all larger scales.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.FirstMoment
import Canon.Lemmas.EmbeddedContact.ThickCurve.NearlyHolomorphic
import Canon.Lemmas.EmbeddedContact.ThickCurve.SlopeEnergy

/-!
# One step of flatness for closed forms

A closed two-form over a disc is nearly positive, its integrals over the fibres are one, its
integrals over small discs across its support are integers, and the support lies in a cone. Then at
the scale `t` it lies near a horizontal disc. The first moment in the fibres is a nearly holomorphic
function, so it is nearly constant, and most of the mass is near this constant, because the
integrals are integers. So the slope has little energy, and each point of the support needs its
share of the mass.

## Main definition

* `EmbeddedContact.IsFlatForm`: these forms.

## Main results

* `EmbeddedContact.IsFlatForm.exists_center`: the first moment is nearly constant.
* `EmbeddedContact.exists_flatForm`: the support is near a horizontal disc.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real

noncomputable section

namespace EmbeddedContact

open StableMappingClass.Moduli

variable {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {r δ : ℝ}

namespace IsStripForm

/-- The first moment is nearly holomorphic, in the mean. -/
theorem setIntegral_norm_wirtingerBar_le (hτ : IsStripForm τ r δ) {e : ℂ × ℂ → ℝ} {s : ℝ}
    (hs : s ≤ r) (he : IntegrableOn e (ball 0 s ×ˢ univ))
    (hp : ∀ p : ℂ × ℂ, ‖p.1‖ < r → IsNearlyPositive (τ p) (e p)) :
    ∫ w in ball 0 s, ‖wirtingerBar (fibreMoment τ) w‖ ≤ ∫ p in ball 0 s ×ˢ univ, e p := by
  obtain ⟨h1, h2, h3⟩ := setIntegral_strip he
  rw [h3]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) h2 ?_
  filter_upwards [h1, ae_restrict_mem measurableSet_ball] with w hw hws
  have hwr := ball_subset_ball hs hws
  exact hτ.norm_wirtingerBar_fibreMoment_le hwr hw fun z x y =>
    (hp (w, z) (mem_ball_zero_iff.1 hwr)).abs_sub_le x y

/-- The size of the first moment, in the mean. -/
theorem setIntegral_norm_fibreMoment_le (hτ : IsStripForm τ r δ) {s D : ℝ} (hs : s < r)
    (hD : ∀ p : ℂ × ℂ, ‖p.1‖ < s → D < ‖p.2‖ → τ p = 0) :
    ∫ w in ball 0 s, ‖fibreMoment τ w‖ ≤ D * ∫ p in ball 0 s ×ˢ univ, ‖τ p‖ := by
  obtain ⟨h1, h2, h3⟩ := setIntegral_strip (hτ.integrableOn hs).norm
  rw [h3, ← integral_const_mul]
  refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (h2.const_mul D) ?_
  filter_upwards [h1, ae_restrict_mem measurableSet_ball] with w hw hws
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.const_mul D) (.of_forall fun z => ?_)
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  rcases lt_or_ge D ‖z‖ with h | h
  · simp [hD (w, z) (mem_ball_zero_iff.1 hws) h]
  · rw [mul_comm D]
    refine mul_le_mul ?_ h (norm_nonneg _) (norm_nonneg _)
    simpa using abs_twoForm_le (τ (w, z)) (0, 1) (0, I)

end IsStripForm

/-- A closed form over a disc which is flat at all scales larger than `t`, with bounds for its
mass and its errors. -/
structure IsFlatForm (τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ) (e : ℂ × ℂ → ℝ) (Z : Set (ℂ × ℂ))
    (B r η δ ε t : ℝ) : Prop extends IsStripForm τ r δ where
  integral_eq_one : ∫ z, τ (0, z) ![(0, 1), (0, I)] = 1
  integrableOn_error {s : ℝ} (hs : s < r) : IntegrableOn e (ball 0 s ×ˢ univ)
  isNearlyPositive (p : ℂ × ℂ) (hp : ‖p.1‖ < r) : IsNearlyPositive (τ p) (e p)
  eq_zero_of_notMem {p : ℂ × ℂ} (hp : ‖p.1‖ < r) (hpZ : p ∉ Z) : τ p = 0 ∧ e p = 0
  norm_le {p : ℂ × ℂ} (hpZ : p ∈ Z) (hp : ‖p.1‖ < r) : ‖p.2‖ ≤ η * max t ‖p.1‖
  mass_le {s : ℝ} (hs : t ≤ s) (hsr : s ≤ r / B) : ∫ p in ball 0 s ×ˢ univ, ‖τ p‖ ≤ B * s ^ 2
  error_le {s : ℝ} (hs : t ≤ s) (hsr : s ≤ r / B) : ∫ p in ball 0 s ×ˢ univ, e p ≤ B * s ^ 3
  sq_le {p : ℂ × ℂ} (hpZ : p ∈ Z) (hp : ‖p.1‖ < r / 2) {s : ℝ} (hs : B * ε ≤ s) (hsr : s ≤ r / B) :
    s ^ 2 ≤ B * ∫ q in ball p s, ‖τ q‖
  exists_int {w a : ℂ} {s : ℝ} (hw : ‖w‖ < r / 2) (hs : 0 ≤ s) (ha : ‖a‖ + s < r / 2)
    (hZ : ∀ z, ‖z - a‖ = s → (w, z) ∉ Z) : ∃ k : ℤ, ∫ z in ball a s, τ (w, z) ![(0, 1), (0, I)] = k

namespace IsFlatForm

variable {e : ℂ × ℂ → ℝ} {Z : Set (ℂ × ℂ)} {B η ε t : ℝ}

/-- The form vanishes far away. -/
theorem eq_zero_of_lt (h : IsFlatForm τ e Z B r η δ ε t) (ht : 0 < t) (htr : 2 * t ≤ r)
    (hη : 0 < η) {p : ℂ × ℂ} (hp : ‖p.1‖ < 2 * t) (hpη : 2 * η * t < ‖p.2‖) :
    τ p = 0 ∧ e p = 0 := by
  refine h.eq_zero_of_notMem (by linarith) fun hpZ =>
    hpη.not_ge ((h.norm_le hpZ (by linarith)).trans ?_)
  have h2 : max t ‖p.1‖ ≤ 2 * t := max_le (by linarith) hp.le
  nlinarith

end IsFlatForm

/-- **The first moment is nearly constant.** -/
theorem IsFlatForm.exists_center : ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {e : ℂ × ℂ → ℝ} {Z : Set (ℂ × ℂ)} {B r η δ ε t R θ : ℝ}, IsFlatForm τ e Z B r η δ ε t → 1 ≤ B →
      0 < t → 0 < η → 0 ≤ δ → 8 * t ≤ R → 2 * B * R ≤ r → C * B * (R + δ / R) ≤ θ → θ ≤ 1 →
        ∃ c, ‖c‖ ≤ (8 * η * B + 1) * t ∧
          ∫ w in ball 0 (2 * t), ‖fibreMoment τ w - c‖ ≤ θ * t ^ 3 := by
  obtain ⟨C₁, hC₁, hhol⟩ := exists_setIntegral_norm_sub_le
  refine ⟨C₁, hC₁, fun {τ e Z B r η δ ε t R θ} h hB ht hη hδ ht8 hRr hθ hθ1 => ?_⟩
  have hB0 : 0 < B := by linarith
  have hR0 : 0 < R := by linarith
  have hRr' : 2 * R ≤ r := by nlinarith
  have hRB : R ≤ r / B := by
    rw [le_div_iff₀ hB0]
    nlinarith
  have hfR : ∫ w in ball 0 R, ‖fibreMoment τ w‖ ≤ δ * (B * R ^ 2) :=
    (h.setIntegral_norm_fibreMoment_le (by linarith) fun p _ h' => h.eq_zero h').trans
      (mul_le_mul_of_nonneg_left (h.mass_le (by linarith) hRB) hδ)
  have hf2 : ∫ w in ball 0 (2 * t), ‖fibreMoment τ w‖ ≤ 2 * η * t * (B * (2 * t) ^ 2) :=
    (h.setIntegral_norm_fibreMoment_le (by linarith) fun p hpt h' =>
      (h.eq_zero_of_lt ht (by linarith) hη hpt h').1).trans
        (mul_le_mul_of_nonneg_left (h.mass_le (by linarith) (by linarith)) (by positivity))
  obtain ⟨c, hc⟩ := hhol (f := fibreMoment τ) (a := B) ht ht8
    (h.contDiffOn_fibreMoment.mono (ball_subset_ball hRr')) fun T hT =>
      (h.setIntegral_norm_wirtingerBar_le (by linarith [hT.2])
        (h.integrableOn_error (by linarith [hT.2])) h.isNearlyPositive).trans
          (h.error_le hT.1 (hT.2.trans hRB))
  have hcθ : ∫ w in ball 0 (2 * t), ‖fibreMoment τ w - c‖ ≤ θ * t ^ 3 := by
    refine hc.trans ?_
    have h2 : (∫ w in ball 0 R, ‖fibreMoment τ w‖) / R ^ 3 ≤ B * (δ / R) := by
      rw [div_le_iff₀ (by positivity)]
      refine hfR.trans_eq ?_
      field_simp
    calc _ ≤ C₁ * t ^ 3 * (B * R + B * (δ / R)) := by gcongr
      _ = C₁ * B * (R + δ / R) * t ^ 3 := by ring
      _ ≤ _ := by gcongr
  refine ⟨c, ?_, hcθ⟩
  have h3 : IntegrableOn (fibreMoment τ) (ball 0 (2 * t)) :=
    ((h.contDiffOn_fibreMoment.continuousOn.mono (closedBall_subset_ball
      (by linarith))).integrableOn_compact (isCompact_closedBall 0 (2 * t))).mono_set
        ball_subset_closedBall
  have h4 : IntegrableOn (fun _ : ℂ => c) (ball 0 (2 * t)) :=
    integrableOn_const measure_ball_lt_top.ne
  have h5 : ∫ _ in ball (0 : ℂ) (2 * t), ‖c‖ ≤ (∫ w in ball 0 (2 * t), ‖fibreMoment τ w‖) +
      ∫ w in ball 0 (2 * t), ‖fibreMoment τ w - c‖ := by
    have h6 : IntegrableOn (fun w => ‖fibreMoment τ w - c‖) (ball 0 (2 * t)) := (h3.sub h4).norm
    rw [← integral_add h3.norm h6]
    refine integral_mono h4.norm (h3.norm.add h6) fun w => ?_
    exact (norm_le_norm_add_norm_sub' c (fibreMoment τ w)).trans_eq (by rw [norm_sub_rev c])
  have h6 : volume.real (ball (0 : ℂ) (2 * t)) = 4 * π * t ^ 2 := by
    rw [Measure.real, Complex.volume_ball]
    simp [mul_pow, ht.le]
    ring
  rw [setIntegral_const, h6, smul_eq_mul] at h5
  have h7 : t ^ 2 * ‖c‖ ≤ t ^ 2 * ((8 * η * B + 1) * t) := by
    have h8 : t ^ 2 * ‖c‖ ≤ 4 * π * t ^ 2 * ‖c‖ := by
      have := Real.two_le_pi
      have : 0 ≤ t ^ 2 * ‖c‖ := by positivity
      nlinarith
    have h9 : θ * t ^ 3 ≤ 1 * t ^ 3 := by gcongr
    linarith
  exact le_of_mul_le_mul_left h7 (by positivity)

/-- **The first absolute moment is small.** -/
theorem IsFlatForm.setIntegral_norm_sub_mul_le {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {e : ℂ × ℂ → ℝ} {Z : Set (ℂ × ℂ)} {B r η δ ε t : ℝ} (h : IsFlatForm τ e Z B r η δ ε t)
    (hB : 1 ≤ B) (hε : 0 < ε) (ht : 0 < t) (hη : 0 < η) {c : ℂ} {A₀ σ θ : ℝ} {n : ℕ}
    (hA₀ : A₀ = 10 * η * B + 1) (hc : ‖c‖ ≤ (8 * η * B + 1) * t)
    (hcθ : ∫ w in ball 0 (2 * t), ‖fibreMoment τ w - c‖ ≤ θ * t ^ 3) (hσ : 0 < σ) (hn : 0 < n)
    (hεn : 2 * (B * ε) * n ≤ σ * t) (hεt : B * ε ≤ t) (htB : 4 * t ≤ r / B)
    (hA : A₀ ^ 2 * t ≤ 2 * (r / 8) * σ) (hσr : 2 * σ * t ≤ r / 8) (hA₀r : A₀ * t ≤ r / 8) :
    ∫ p in ball 0 (2 * t) ×ˢ univ, ‖p.2 - c‖ * (τ p ![(0, 1), (0, I)] + e p) ≤
      (20 * π * σ + (5 * σ + 5 * A₀ + 8 * A₀ ^ 2 / σ) * (8 * B) * t + 9 * π * A₀ * B ^ 2 / n +
        4 * A₀ / σ * θ) * t ^ 3 := by
  have hB0 : 0 < B := by linarith
  have hA₀0 : 0 < A₀ := by rw [hA₀]; positivity
  have hr0 : r / B ≤ r := div_le_self (by nlinarith [mul_pos hσ ht]) hB
  have hηB : η ≤ η * B := le_mul_of_one_le_right hη.le hB
  refine (h.toIsStripForm.setIntegral_norm_sub_mul_le h.integral_eq_one ht (by linarith)
    (h.integrableOn_error (by linarith)) (fun p hp => h.isNearlyPositive p (by linarith))
    (c := c) (A := A₀ * t) (R := r / 8) (s := σ * t) (by positivity) (fun p hp hpc => ?_)
    (by positivity) (by linarith) (by nlinarith) (Z := Z) (d := B * ε) (m := B * ε ^ 2) (n := n)
    (by positivity) hεt (by positivity) hn hεn (fun p hpZ hp => ?_)
    fun w a ρ hw ha hρ hρ' haZ => ?_).trans ?_
  · refine h.eq_zero_of_lt ht (by linarith) hη hp ?_
    have h1 := norm_sub_le p.2 c
    rw [hA₀] at hpc
    nlinarith
  · have h1 := h.sq_le hpZ (by linarith) le_rfl (by linarith)
    have h2 : B * (B * ε ^ 2) ≤ B * ∫ q in ball p (B * ε), ‖τ q‖ := by linarith
    exact le_of_mul_le_mul_left h2 hB0
  · refine h.exists_int (by linarith) (by linarith) ?_ haZ
    have h1 := norm_le_norm_add_norm_sub' a c
    have h2 : 0 < σ * t := by positivity
    have h3 : (8 * η * B + 1) * t ≤ A₀ * t := by
      rw [hA₀]
      gcongr
      norm_num
    linarith
  · have h1 := h.error_le (s := 2 * t) (by linarith) (by linarith)
    have h2 := h.mass_le (s := 3 * t) (by linarith) (by linarith)
    calc _ ≤ 20 * π * (σ * t) * t ^ 2 + (5 * (σ * t) + 5 * (A₀ * t) + 8 * (A₀ * t) ^ 2 / (σ * t)) *
          (B * (2 * t) ^ 3) + A₀ * t * π * (B * ε) ^ 2 / (n * (B * ε ^ 2)) * (B * (3 * t) ^ 2) +
            4 * (A₀ * t) / (σ * t) * (θ * t ^ 3) := by gcongr
      _ = _ := by
        have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        field_simp
        ring

/-- **A form with a small first absolute moment is flat.** -/
theorem IsFlatForm.exists_norm_sub_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
    {e : ℂ × ℂ → ℝ} {Z : Set (ℂ × ℂ)} {B r η δ ε t A₀ l x k : ℝ} {c : ℂ},
    IsFlatForm τ e Z B r η δ ε t → 1 ≤ B → 0 < t → t ≤ 1 → 0 < η → A₀ = 10 * η * B + 1 →
    ‖c‖ ≤ (8 * η * B + 1) * t → 0 < l → 0 < k → k ≤ 1 / 2 → B * ε ≤ k * t → 4 * t ≤ r / B →
    ∫ p in ball 0 (2 * t) ×ˢ univ, ‖p.2 - c‖ * (τ p ![(0, 1), (0, I)] + e p) ≤ x * t ^ 3 →
    B * (10 * x / k + 10 * (C * (12 * A₀ * l * B + x / l + 8 * A₀ * B * t) + 8 * B * t) +
      480 * B * t) < k ^ 2 → ∀ p ∈ Z, ‖p.1‖ ≤ t → ‖p.2 - c‖ ≤ 2 * k * t := by
  obtain ⟨C, hC, hen⟩ := IsStripForm.exists_setIntegral_energy_le
  refine ⟨C, hC, fun {τ e Z B r η δ ε t A₀ l x k c} h hB ht ht1 hη hA₀ hc hl hk hk2 hεk htB hx hlt
    p hpZ hp => not_lt.1 fun hpc => ?_⟩
  have hB0 : 0 < B := by linarith
  have hA₀0 : 0 < A₀ := by rw [hA₀]; positivity
  have hηB : η ≤ η * B := le_mul_of_one_le_right hη.le hB
  have hrB : 0 < r / B := by linarith
  have hr0 : 0 < r := by
    have := mul_pos hrB hB0
    rwa [div_mul_cancel₀ _ hB0.ne'] at this
  have hr : r / B ≤ r := div_le_self hr0.le hB
  set D := ball (0 : ℂ) (2 * t) ×ˢ (univ : Set ℂ) with hD
  have hDm : MeasurableSet D := measurableSet_ball.prod .univ
  have hpos {q : ℂ × ℂ} (hq : q ∈ D) : IsNearlyPositive (τ q) (e q) :=
    h.isNearlyPositive q (by linarith [mem_ball_zero_iff.1 hq.1])
  have he : IntegrableOn e D := h.integrableOn_error (by linarith)
  have hτi : IntegrableOn τ D := h.integrableOn (by linarith)
  have hμ : IntegrableOn (fun q => τ q ![(0, 1), (0, I)] + e q) D :=
    (h.integrableOn_apply (by linarith) _ _).add he
  have hν : IntegrableOn (fun q => τ q ![(1, 0), (I, 0)] + e q) D :=
    (h.integrableOn_apply (by linarith) _ _).add he
  have hA {q : ℂ × ℂ} (hq : ‖q.1‖ < 2 * t) (hqc : A₀ * t < ‖q.2 - c‖) : τ q = 0 ∧ e q = 0 := by
    refine h.eq_zero_of_lt ht (by linarith) hη hq ?_
    have h1 := norm_sub_le q.2 c
    rw [hA₀] at hqc
    nlinarith
  have hX : IntegrableOn (fun q => ‖q.2 - c‖ * (τ q ![(0, 1), (0, I)] + e q)) D := by
    refine (hμ.norm.const_mul (A₀ * t)).mono' ((by fun_prop : AEStronglyMeasurable
      (fun q : ℂ × ℂ => ‖q.2 - c‖) (volume.restrict D)).mul hμ.aestronglyMeasurable)
      ((ae_restrict_iff' hDm).2 (.of_forall fun q hq => ?_))
    rw [norm_mul, norm_norm]
    rcases lt_or_ge (A₀ * t) ‖q.2 - c‖ with h1 | h1
    · obtain ⟨h2, h3⟩ := hA (mem_ball_zero_iff.1 hq.1) h1
      simp [h2, h3]
    · exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have he2 : ∫ q in D, e q ≤ B * (2 * t) ^ 3 := h.error_le (by linarith) (by linarith)
  -- the energy of the slope
  have hE : ∫ q in ball 0 (3 / 2 * t) ×ˢ univ, (τ q ![(1, 0), (I, 0)] + e q) ≤
      (C * (12 * A₀ * l * B + x / l + 8 * A₀ * B * t) + 8 * B * t) * t ^ 2 := by
    have h1 : ∫ q in D, (τ q ![(1, 0), (I, 0)] + e q) ≤ 12 * B * t ^ 2 := by
      have h2 : ∫ q in D, (τ q ![(1, 0), (I, 0)] + e q) ≤ ∫ q in D, (‖τ q‖ + e q) :=
        integral_mono hν (hτi.norm.add he) fun q => by
          have := (le_abs_self _).trans (abs_twoForm_le (τ q) (1, 0) (I, 0))
          simp at this
          simpa using this
      have h3 := h.mass_le (s := 2 * t) (by linarith) (by linarith)
      rw [integral_add hτi.norm he] at h2
      have h4 : B * (2 * t) ^ 3 ≤ B * (8 * t ^ 2) := by
        gcongr
        nlinarith [sq_nonneg t]
      linarith
    refine (hen h.toIsStripForm ht (by linarith) hl he (fun q hq => h.isNearlyPositive q
      (by linarith)) fun q hq hqc => hA hq hqc).trans ?_
    calc _ ≤ C / t * (A₀ * t * l * (12 * B * t ^ 2) + l⁻¹ * (x * t ^ 3) +
          A₀ * t * (B * (2 * t) ^ 3)) + B * (2 * t) ^ 3 := by gcongr
      _ = _ := by
        field_simp
        ring
  -- the mass near the point
  have hS : ball p (k * t) ⊆ ball 0 (3 / 2 * t) ×ˢ univ := fun q hq => by
    refine ⟨?_, mem_univ _⟩
    have h1 := (norm_fst_le (q - p)).trans_lt (mem_ball_iff_norm.1 hq)
    rw [mem_ball_zero_iff]
    have h2 := norm_le_norm_add_norm_sub' q.1 p.1
    have h3 : k * t ≤ 1 / 2 * t := by gcongr
    exact lt_of_le_of_lt h2 (by simp only [Prod.fst_sub] at h1; linarith)
  have hD1 : ball (0 : ℂ) (3 / 2 * t) ×ˢ (univ : Set ℂ) ⊆ D :=
    prod_mono (ball_subset_ball (by linarith)) subset_rfl
  have hSD := hS.trans hD1
  have hmono {f : ℂ × ℂ → ℝ} {A : Set (ℂ × ℂ)} (hAm : MeasurableSet A) (hAD : A ⊆ D)
      (hSA : ball p (k * t) ⊆ A) (hf : IntegrableOn f D) (h0 : ∀ q ∈ D, 0 ≤ f q) :
      ∫ q in ball p (k * t), f q ≤ ∫ q in A, f q :=
    setIntegral_mono_set (hf.mono_set hAD) ((ae_restrict_iff' hAm).2
      (.of_forall fun q hq => h0 q (hAD hq))) (.of_forall hSA)
  have h1 := h.sq_le hpZ (by linarith) hεk (by nlinarith)
  have hXS : IntegrableOn (fun q => 10 / (k * t) * (‖q.2 - c‖ * (τ q ![(0, 1), (0, I)] + e q)))
    (ball p (k * t)) := (hX.mono_set hSD).const_mul _
  have hνS : IntegrableOn (fun q => 10 * (τ q ![(1, 0), (I, 0)] + e q)) (ball p (k * t)) :=
    (hν.mono_set hSD).const_mul _
  have heS : IntegrableOn (fun q => 60 * e q) (ball p (k * t)) := (he.mono_set hSD).const_mul _
  have h2 : ∫ q in ball p (k * t), ‖τ q‖ ≤ ∫ q in ball p (k * t),
      (10 / (k * t) * (‖q.2 - c‖ * (τ q ![(0, 1), (0, I)] + e q)) +
        10 * (τ q ![(1, 0), (I, 0)] + e q) + 60 * e q) := by
    refine setIntegral_mono_on (hτi.mono_set hSD).norm ((hXS.add hνS).add heS)
      measurableSet_ball fun q hq => ?_
    have h3 := hpos (hSD hq)
    have h4 : k * t ≤ ‖q.2 - c‖ := by
      have h5 := (norm_snd_le (q - p)).trans_lt (mem_ball_iff_norm.1 hq)
      rw [Prod.snd_sub, norm_sub_rev] at h5
      have h6 := norm_sub_le_norm_sub_add_norm_sub p.2 q.2 c
      linarith
    have h5 : τ q ![(0, 1), (0, I)] + e q ≤
        (k * t)⁻¹ * (‖q.2 - c‖ * (τ q ![(0, 1), (0, I)] + e q)) := by
      rw [← mul_assoc]
      refine le_mul_of_one_le_left h3.vertical_nonneg ?_
      rwa [inv_mul_eq_div, one_le_div (by positivity)]
    have h6 := h3.norm_le
    have h7 := h3.nonneg
    rw [div_eq_mul_inv, mul_assoc]
    linarith
  replace h2 := h2.trans_eq ((integral_add (hXS.add hνS) heS).trans
    (congrArg (· + _) (integral_add hXS hνS)))
  rw [integral_const_mul, integral_const_mul, integral_const_mul] at h2
  have h3 := (hmono hDm subset_rfl hSD hX fun q hq =>
    mul_nonneg (norm_nonneg _) (hpos hq).vertical_nonneg).trans hx
  have h4 := (hmono (measurableSet_ball.prod .univ) hD1 hS hν fun q hq =>
    (hpos hq).horizontal_nonneg).trans hE
  have h5 := (hmono hDm subset_rfl hSD he fun q hq => (hpos hq).nonneg).trans he2
  have h6 : (k * t) ^ 2 ≤ B * (10 / (k * t) * (x * t ^ 3) +
      10 * ((C * (12 * A₀ * l * B + x / l + 8 * A₀ * B * t) + 8 * B * t) * t ^ 2) +
        60 * (B * (2 * t) ^ 3)) := h1.trans (by gcongr; exact h2.trans (by gcongr))
  have h7 : B * (10 / (k * t) * (x * t ^ 3) +
      10 * ((C * (12 * A₀ * l * B + x / l + 8 * A₀ * B * t) + 8 * B * t) * t ^ 2) +
        60 * (B * (2 * t) ^ 3)) = B * (10 * x / k + 10 * (C * (12 * A₀ * l * B + x / l +
          8 * A₀ * B * t) + 8 * B * t) + 480 * B * t) * t ^ 2 := by
    field_simp
    ring
  rw [h7, mul_pow] at h6
  exact (le_of_mul_le_mul_right h6 (by positivity)).not_gt hlt

/-- **Forms which are flat at all larger scales are flat.** -/
theorem exists_flatForm {B r η κ : ℝ} (hB : 1 ≤ B) (hr : 0 < r) (hη : 0 < η) (hκ : 0 < κ) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ {τ : ℂ × ℂ → (ℂ × ℂ) [⋀^Fin 2]→L[ℝ] ℝ} {e : ℂ × ℂ → ℝ}
      {Z : Set (ℂ × ℂ)} {ε t : ℝ}, IsFlatForm τ e Z B r η δ ε t → 0 < ε → L * ε ≤ t → t ≤ δ →
        ∃ c, ∀ p ∈ Z, ‖p.1‖ ≤ t → ‖p.2 - c‖ ≤ κ * η * t := by
  obtain ⟨C₁, hC₁, hcen⟩ := IsFlatForm.exists_center
  obtain ⟨C₂, hC₂, hflat⟩ := IsFlatForm.exists_norm_sub_le
  have hB0 : 0 < B := by linarith
  have ev (a : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] (0 : ℝ), a * x ≤ b :=
    (((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const hb).filter_mono
      nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  set A₀ := 10 * η * B + 1 with hA₀
  have hA₀0 : 0 < A₀ := by positivity
  set k := min (κ * η) 1 / 2 with hkdef
  have hk0 : 0 < k := by positivity
  obtain ⟨l, hl, hl0⟩ := ((ev (120 * C₂ * A₀ * B ^ 2) (b := k ^ 2 / 4) (by positivity)).and
    hpos).exists
  obtain ⟨x, hx, hx0⟩ := ((ev (10 * B / k + 10 * B * C₂ / l) (b := k ^ 2 / 4)
    (by positivity)).and hpos).exists
  obtain ⟨σ, hσ, hσ0⟩ := ((ev (20 * π) (b := x / 4) (by positivity)).and hpos).exists
  obtain ⟨n, hn⟩ := exists_nat_gt (36 * π * A₀ * B ^ 2 / x)
  have hn0 : 0 < (n : ℝ) := lt_trans (by positivity) hn
  set θ := min 1 (x * σ / (16 * A₀)) with hθ
  have hθ0 : 0 < θ := by positivity
  obtain ⟨R, hR1, hR2, hR0⟩ := ((ev (C₁ * B) (b := θ / 2) (by positivity)).and
    ((ev (2 * B) hr).and hpos)).exists
  obtain ⟨δ, hδ1, hδ2, hδ3, hδ4, hδ5, hδ6, hδ7, hδ8, hδ0⟩ :=
    ((ev (C₁ * B / R) (b := θ / 2) (by positivity)).and ((ev 8 hR0).and
      ((ev ((5 * σ + 5 * A₀ + 8 * A₀ ^ 2 / σ) * (8 * B)) (b := x / 4) (by positivity)).and
        ((ev (B * (80 * C₂ * A₀ * B + 560 * B)) (b := k ^ 2 / 4) (by positivity)).and
          ((ev (A₀ ^ 2) (b := 2 * (r / 8) * σ) (by positivity)).and
            ((ev (2 * σ) (b := r / 8) (by positivity)).and
              ((ev A₀ (b := r / 8) (by positivity)).and ((ev 1 one_pos).and hpos)))))))).exists
  refine ⟨δ, 2 * B * n / σ + B / k + B, hδ0, by positivity, ?_⟩
  intro τ e Z ε t h hε hεt htδ
  have hL1 : 0 ≤ 2 * B * n / σ * ε := by positivity
  have hL2 : 0 ≤ B / k * ε := by positivity
  have hL3 : 0 < B * ε := by positivity
  have ht0 : 0 < t := by linarith
  have hεn : 2 * (B * ε) * n ≤ σ * t := by
    have h2 : 2 * B * n / σ * ε ≤ t := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hσ0] at h2
    linarith
  have hεk : B * ε ≤ k * t := by
    have h2 : B / k * ε ≤ t := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hk0] at h2
    linarith
  have hεB : B * ε ≤ t := by linarith
  have htB : 4 * t ≤ r / B := by
    rw [le_div_iff₀ hB0]
    nlinarith
  have hmt {a b : ℝ} (ha : 0 ≤ a) (hb : a * δ ≤ b) : a * t ≤ b :=
    (mul_le_mul_of_nonneg_left htδ ha).trans hb
  obtain ⟨c, hc, hcθ⟩ := hcen (θ := θ) (R := R) h hB ht0 hη hδ0.le (by linarith) hR2 (by
    calc C₁ * B * (R + δ / R) = C₁ * B * R + C₁ * B / R * δ := by ring
      _ ≤ θ := by linarith) (min_le_left _ _)
  have hX := h.setIntegral_norm_sub_mul_le hB hε ht0 hη hA₀ hc hcθ hσ0 (by exact_mod_cast hn0) hεn
    hεB htB (hmt (by positivity) hδ5) (hmt (by positivity) hδ6) (hmt hA₀0.le hδ7)
  have hX2 : 20 * π * σ + (5 * σ + 5 * A₀ + 8 * A₀ ^ 2 / σ) * (8 * B) * t +
      9 * π * A₀ * B ^ 2 / n + 4 * A₀ / σ * θ ≤ x := by
    have h1 := hmt (by positivity) hδ3
    have h2 : 9 * π * A₀ * B ^ 2 / n ≤ x / 4 := by
      rw [div_lt_iff₀ hx0] at hn
      rw [div_le_iff₀ hn0]
      linarith
    have h3 : 4 * A₀ / σ * θ ≤ x / 4 := by
      calc _ ≤ 4 * A₀ / σ * (x * σ / (16 * A₀)) := by
            gcongr
            exact min_le_right _ _
        _ = _ := by
          field_simp
          norm_num
    linarith
  refine ⟨c, fun p hpZ hp => (hflat h hB ht0 (by linarith) hη hA₀ hc hl0 hk0 ?_ hεk htB (hX.trans
    (mul_le_mul_of_nonneg_right hX2 (by positivity))) ?_ p hpZ hp).trans ?_⟩
  · rw [hkdef]
    linarith [min_le_right (κ * η) 1]
  · have h1 := hmt (by positivity) hδ4
    calc B * (10 * x / k + 10 * (C₂ * (12 * A₀ * l * B + x / l + 8 * A₀ * B * t) + 8 * B * t) +
          480 * B * t) = 120 * C₂ * A₀ * B ^ 2 * l + (10 * B / k + 10 * B * C₂ / l) * x +
            B * (80 * C₂ * A₀ * B + 560 * B) * t := by ring
      _ < k ^ 2 := by
        have : 0 < k ^ 2 := by positivity
        linarith
  · have h1 : 2 * k ≤ κ * η := by
      rw [hkdef]
      linarith [min_le_left (κ * η) 1]
    gcongr

end EmbeddedContact
