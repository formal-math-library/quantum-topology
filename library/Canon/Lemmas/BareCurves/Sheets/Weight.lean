/-
Weighted areas of bare maps.
-/
import Canon.Lemmas.BareCurves.Sheets.MapKernel

/-!
# Weighted areas

## Main result

* `BareCurves.HasLimits.exists_weight`: areas with a weight from the target, made at most `1`,
  depend continuously on the map.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X}
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {μ : ℝ → ∀ u : BareMap L, Measure u.carrier}

/-- **Areas with a weight** from the target, made at most `1`, depend continuously on the map. -/
theorem HasLimits.exists_weight (hμ : HasLimits σ J μ) {κ : X → ℝ} (hκ : Continuous κ)
    (hκ' : ∀ x, κ x ∈ Icc (0 : ℝ) 1) :
    ∃ ν : ℝ → ∀ u : BareMap L, Measure u.carrier, HasLimits σ J ν ∧
      ∀ t v, (ν t v).real univ ≤ 1 ∧ (∀ᵐ z ∂ν t v, κ (v.toFun z) ≠ 0) ∧
        ∀ S, (∀ z ∈ S, κ (v.toFun z) ≠ 0) → ν t v S = 0 → μ t v S = 0 := by
  have hfin := hμ.1
  have hκv (v : BareMap L) : Continuous fun z => κ (v.toFun z) := hκ.comp v.continuous_toFun
  set T : ℝ → BareMap L → ℝ := fun t v => ∫ z, κ (v.toFun z) ∂μ t v with hT
  have hT0 (t v) : 0 < (1 + T t v)⁻¹ :=
    inv_pos.2 (add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun z => (hκ' _).1))
  set ν : ℝ → ∀ v : BareMap L, Measure v.carrier := fun t v =>
    ENNReal.ofReal (1 + T t v)⁻¹ • (μ t v).withDensity fun z => ENNReal.ofReal (κ (v.toFun z))
  have hd (v : BareMap L) : Measurable fun z => ENNReal.ofReal (κ (v.toFun z)) :=
    (hκv v).measurable.ennreal_ofReal
  have hint (t : ℝ) (v : BareMap L) (f : v.carrier → ℝ) :
      ∫ z, f z ∂ν t v = (1 + T t v)⁻¹ * ∫ z, κ (v.toFun z) * f z ∂μ t v := by
    rw [integral_smul_measure, integral_withDensity_eq_integral_toReal_smul (hd v)
      (.of_forall fun _ => ENNReal.ofReal_lt_top), ENNReal.toReal_ofReal (hT0 t v).le, smul_eq_mul]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hκ' _).1]
  have hνf (t : ℝ) (v : BareMap L) : IsFiniteMeasure (ν t v) := by
    have := isFiniteMeasure_withDensity_ofReal
      ((hκv v).integrable_of_hasCompactSupport (μ := μ t v) (.of_compactSpace _)).2
    exact Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ⟨ν, ⟨hνf, fun t u P ι l a ha f g B hf hfB hgB hg h => ?_⟩, fun t v => ⟨?_, ?_,
    fun S hS h => ?_⟩⟩
  · -- the weights converge
    have h1 (O : Set u.carrier) (hO : IsOpen O) (hP : ↑P ⊆ O) (ε : ℝ) (hε : 0 < ε) :
        ∀ᶠ k in l, ∀ p ∉ O, |κ ((a k).2.1.toFun ((a k).2.2 p)) - κ (u.toFun p)| ≤ ε :=
      (ha.eventually (Sheets.eventually_isNear hκ hO hP hε)).mono fun k hk => hk.abs_sub_le
    have hκ1 (x : X) : |κ x| ≤ 1 := abs_le.2 ⟨by linarith [(hκ' x).1], (hκ' x).2⟩
    have h2 := hμ.2 t u P ha (fun k x => κ ((a k).2.1.toFun x)) (fun p => κ (u.toFun p)) 1
      (fun k => (hκv _).measurable) (fun _ _ => hκ1 _) (fun _ => hκ1 _) (hκv u).continuousOn h1
    have h3 := hμ.2 t u P ha (fun k x => κ ((a k).2.1.toFun x) * f k x)
      (fun p => κ (u.toFun p) * g p) B (fun k => (hκv _).measurable.mul (hf k)) (fun k x => ?_)
      (fun p => ?_) ((hκv u).continuousOn.mul hg) fun O hO hP ε hε => ?_
    · simp only [hint]
      exact ((h2.const_add 1).inv₀ (inv_pos.1 (hT0 t u)).ne').mul h3
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hκ1 _)).trans (hfB k x)
    · rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hκ1 _)).trans (hgB p)
    · filter_upwards [h1 O hO hP (ε / 2 / (|B| + 1)) (by positivity), h O hO hP (ε / 2)
        (half_pos hε)] with k h4 h5 p hp
      rw [show ∀ x y x' y' : ℝ, x' * y' - x * y = x' * (y' - y) + (x' - x) * y by intros; ring]
      refine (abs_add_le _ _).trans ((add_le_add ?_ ?_).trans_eq (add_halves ε))
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hκ1 _)).trans (h5 p hp)
      · rw [abs_mul, ← div_mul_cancel₀ (ε / 2) (by positivity : |B| + 1 ≠ 0)]
        exact mul_le_mul (h4 p hp) ((hgB p).trans ((le_abs_self B).trans (by linarith)))
          (abs_nonneg _) (by positivity)
  · have h1 := hint t v fun _ => 1
    have h2 := hT0 t v
    simp only [integral_const, smul_eq_mul, mul_one] at h1
    rw [h1]
    exact inv_mul_le_one_of_le₀ (by linarith) (inv_pos.1 h2).le
  · refine Measure.ae_smul_measure ((ae_withDensity_iff (hd v)).2 (.of_forall fun z hz h => ?_)) _
    exact hz (by rw [h, ENNReal.ofReal_zero])
  · have h1 := (mul_eq_zero.1 h).resolve_left (ENNReal.ofReal_pos.2 (hT0 t v)).ne'
    have h2 := (withDensity_apply_eq_zero (hd v)).1 h1
    refine measure_mono_null (subset_inter (fun z hz => ?_) subset_rfl) h2
    exact (ENNReal.ofReal_pos.2 ((hκ' _).1.lt_of_ne' (hS z hz))).ne'

end BareCurves
