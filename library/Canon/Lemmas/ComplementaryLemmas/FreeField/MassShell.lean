import Canon.Lemmas.ComplementaryLemmas.FreeField.Cone
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# The Lorentz invariant measure on the mass shell

The region of the forward cone below the mass shell `⟨p, p⟩ = m²` is Lorentz invariant, and so is
Lebesgue measure on it. Pushed to the mass shell along the rays from the origin it gives the
Lorentz invariant measure of the mass shell, a multiple of `d^{n-1}p / p₀`.
-/

open MeasureTheory
open scoped Pointwise

noncomputable section

namespace ComplementaryLemmas.FreeField

variable {n : ℕ}

/-- The Minkowski form is continuous. -/
theorem continuous_form : Continuous (Lorentz.minkowskiForm n) := by
  have : (Lorentz.minkowskiForm n : (Fin n → ℝ) → ℝ) = fun v =>
      ∑ i : Fin n, (if (i : ℕ) = 0 then (1 : ℝ) else -1) * (v i * v i) := by
    funext v
    rw [← pairing_self, pairing_apply]
  rw [this]
  fun_prop

/-- The forward cone is measurable. -/
theorem measurableSet_futureCone : MeasurableSet (Lorentz.futureCone n) := by
  cases n with
  | zero =>
    have : Lorentz.futureCone 0 = ∅ := Set.eq_empty_of_forall_notMem fun v hv =>
      absurd hv.1 (by simp [← pairing_self, pairing_apply])
    simp [this]
  | succ n =>
    have : Lorentz.futureCone (n + 1) = {v | √(∑ i : Fin n, v i.succ ^ 2) < v 0} :=
      Set.ext mem_futureCone_succ
    rw [this]
    exact (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet

/-- The region of the forward cone below the mass shell `⟨q, q⟩ = m²`. -/
def belowShell (n : ℕ) (m : ℝ) : Set (Fin n → ℝ) :=
  {q ∈ Lorentz.futureCone n | Lorentz.minkowskiForm n q ≤ m ^ 2}

/-- The point in which the ray through `q` meets the mass shell `⟨p, p⟩ = m²`. -/
def toShell (m : ℝ) (q : Fin n → ℝ) : Fin n → ℝ := (m / √(Lorentz.minkowskiForm n q)) • q

/-- The Lorentz invariant measure on the mass shell `⟨p, p⟩ = m²`, `p₀ > 0`: the image of Lebesgue
measure below the mass shell along the rays from the origin. -/
def shellMeasure (n : ℕ) (m : ℝ) : Measure (Fin n → ℝ) :=
  (volume.restrict (belowShell n m)).map (toShell m)

/-- The region below the mass shell is measurable. -/
theorem measurableSet_belowShell (m : ℝ) : MeasurableSet (belowShell n m) :=
  measurableSet_futureCone.inter (isClosed_le continuous_form continuous_const).measurableSet

/-- The projection to the mass shell is measurable. -/
theorem measurable_toShell (m : ℝ) : Measurable (toShell m : (Fin n → ℝ) → _) :=
  (measurable_const.div continuous_form.measurable.sqrt).smul measurable_id

/-- The projection to the mass shell does not shorten the vectors below it. -/
theorem norm_le_norm_toShell {m : ℝ} {q : Fin n → ℝ} (hq : q ∈ belowShell n m) :
    ‖q‖ ≤ ‖toShell m q‖ := by
  have h : 0 < √(Lorentz.minkowskiForm n q) := Real.sqrt_pos.2 hq.1.1
  have h₁ : 1 ≤ ‖m / √(Lorentz.minkowskiForm n q)‖ := by
    rw [norm_div, Real.norm_of_nonneg h.le, one_le_div h, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hq.2
  rw [toShell, norm_smul]
  exact le_mul_of_one_le_left (norm_nonneg q) h₁

/-- The projection of the region below the mass shell lands on the mass shell. -/
theorem toShell_mem {m : ℝ} (hm : 0 < m) {q : Fin n → ℝ} (hq : q ∈ belowShell n m) :
    toShell m q ∈ Lorentz.futureCone n ∧ Lorentz.minkowskiForm n (toShell m q) = m ^ 2 := by
  have h : 0 < √(Lorentz.minkowskiForm n q) := Real.sqrt_pos.2 hq.1.1
  have h₁ : Lorentz.minkowskiForm n (toShell m q) = m ^ 2 := by
    rw [toShell, QuadraticMap.map_smul, smul_eq_mul, div_mul_div_comm, Real.mul_self_sqrt hq.1.1.le,
      div_mul_cancel₀ _ hq.1.1.ne', sq]
  exact ⟨⟨h₁ ▸ by positivity, fun i hi => mul_pos (div_pos hm h) (hq.1.2 i hi)⟩, h₁⟩

/-- The measure on the mass shell is carried by the mass shell. -/
theorem ae_shellMeasure {m : ℝ} (hm : 0 < m) : ∀ᵐ p ∂shellMeasure n m,
    p ∈ Lorentz.futureCone n ∧ Lorentz.minkowskiForm n p = m ^ 2 := by
  have h : MeasurableSet {p : Fin n → ℝ |
      p ∈ Lorentz.futureCone n ∧ Lorentz.minkowskiForm n p = m ^ 2} :=
    measurableSet_futureCone.inter (isClosed_eq continuous_form continuous_const).measurableSet
  rw [shellMeasure, ae_map_iff (measurable_toShell m).aemeasurable h]
  exact (ae_restrict_mem (measurableSet_belowShell m)).mono fun q hq => toShell_mem hm hq

/-- Orthochronous Lorentz transformations preserve the measure on the mass shell. -/
theorem measurePreserving_shellMeasure (m : ℝ) {L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
    (hL : L ∈ Lorentz.orthochronousGroup n) :
    MeasurePreserving L (shellMeasure n m) (shellMeasure n m) := by
  have hO : L ∈ Lorentz.orthogonalGroup n := hL.1
  have hc : L • Lorentz.futureCone n = Lorentz.futureCone n := hL.2
  have hmem (q : Fin n → ℝ) : L q ∈ Lorentz.futureCone n ↔ q ∈ Lorentz.futureCone n := by
    conv_lhs => rw [← hc]
    exact Set.smul_mem_smul_set_iff (a := L)
  have hQ (q : Fin n → ℝ) : Lorentz.minkowskiForm n (L q) = Lorentz.minkowskiForm n q := hO q
  have hpre : L ⁻¹' belowShell n m = belowShell n m := by
    ext q
    simp [belowShell, hmem, hQ]
  have h₁ := (measurePreserving hO).restrict_preimage (measurableSet_belowShell (n := n) m)
  rw [hpre] at h₁
  refine ⟨(measurePreserving hO).measurable, ?_⟩
  have hcomp : L ∘ toShell m = toShell m ∘ L := by
    funext q
    simp [toShell, hQ]
  rw [shellMeasure, Measure.map_map (measurePreserving hO).measurable (measurable_toShell m), hcomp,
    ← Measure.map_map (measurable_toShell m) (measurePreserving hO).measurable, h₁.map_eq]

/-- The measure on the mass shell has temperate growth. -/
instance (m : ℝ) : (shellMeasure n m).HasTemperateGrowth := by
  obtain ⟨N, hN⟩ := (inferInstance : (volume : Measure (Fin n → ℝ)).HasTemperateGrowth)
  have hc : Continuous fun p : Fin n → ℝ => (1 + ‖p‖) ^ (-(N : ℝ)) :=
    (continuous_const.add continuous_norm).rpow_const fun p => Or.inl
      (add_pos_of_pos_of_nonneg one_pos (norm_nonneg p)).ne'
  refine ⟨N, ?_⟩
  rw [shellMeasure, integrable_map_measure hc.aestronglyMeasurable
    (measurable_toShell m).aemeasurable]
  refine (hN.restrict (s := belowShell n m)).mono'
    (hc.measurable.comp (measurable_toShell m)).aestronglyMeasurable ?_
  refine (ae_restrict_mem (measurableSet_belowShell m)).mono fun q hq => ?_
  rw [Function.comp_apply, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [norm_le_norm_toShell hq])
    (by simp)

/-- The measure on the mass shell is locally finite. -/
instance (m : ℝ) : IsLocallyFiniteMeasure (shellMeasure n m) := by
  refine ⟨fun p => ⟨Metric.ball 0 (‖p‖ + 1), Metric.isOpen_ball.mem_nhds (by simp), ?_⟩⟩
  rw [shellMeasure, Measure.map_apply (measurable_toShell m) Metric.isOpen_ball.measurableSet,
    Measure.restrict_apply' (measurableSet_belowShell m)]
  refine (measure_mono fun q hq => ?_).trans_lt
    (measure_ball_lt_top (μ := volume) (x := (0 : Fin n → ℝ)) (r := ‖p‖ + 1))
  have := hq.1
  simp only [Set.mem_preimage, mem_ball_zero_iff] at this ⊢
  exact (norm_le_norm_toShell hq.2).trans_lt this

end ComplementaryLemmas.FreeField
