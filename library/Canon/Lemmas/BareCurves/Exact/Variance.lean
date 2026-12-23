/-
Means over classes are near.
-/
import Canon.Lemmas.BareCurves.Exact.SheetMean

/-!
# Means over classes are near

The points of a compact set fall into finitely many classes. A function whose values at two points
of one class are near, except at few points, is near its means over the classes.

## Main result

* `BareCurves.Sheets.exists_forall_integral_sq_le`
-/

open MeasureTheory Set

noncomputable section

namespace BareCurves.Sheets

/-- An integral is not negative if the integrals over the classes of the points are not. -/
theorem integral_nonneg_of_classes {S : Type*} [MeasurableSpace S] {μ : Measure S} {D : S → Set S}
    {F : Finset S} {G : S → ℝ} (hG : Integrable G μ) (hD : ∀ p, MeasurableSet (D p))
    (hF : ∀ p ∈ F, ∀ q ∈ F, D p = D q ∨ Disjoint (D p) (D q)) (h0 : ∀ p ∈ F, 0 ≤ ∫ z in D p, G z ∂μ)
    (h : ∀ z, G z ≠ 0 → ∃ p ∈ F, z ∈ D p) : 0 ≤ ∫ z, G z ∂μ := by
  classical
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ⋃ A ∈ F.image D, A),
    integral_biUnion_finset]
  · refine Finset.sum_nonneg fun A hA => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
    exact h0 p hp
  · intro A hA
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
    exact hD p
  · intro A hA B hB hAB
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hB
    exact (hF p hp q hq).resolve_left hAB
  · exact fun A hA => hG.integrableOn
  · intro z hz
    by_contra hGz
    obtain ⟨p, hp, hz'⟩ := h z hGz
    exact hz (mem_biUnion (Finset.mem_image_of_mem D hp) hz')

/-- **The mean** is the constant of least square distance. -/
theorem setIntegral_sq_le {S : Type*} [MeasurableSpace S] {μ : Measure S} {D : Set S}
    {ζ f : S → ℝ} {m a : ℝ} (h0 : Integrable ζ μ) (h1 : Integrable (fun z => ζ z * f z) μ)
    (h2 : Integrable (fun z => ζ z * f z ^ 2) μ) (hζ : ∀ z, 0 ≤ ζ z)
    (hm : ∫ z in D, ζ z * f z ∂μ = m * ∫ z in D, ζ z ∂μ) :
    ∫ z in D, ζ z * (m - f z) ^ 2 ∂μ ≤ ∫ z in D, ζ z * (a - f z) ^ 2 ∂μ := by
  have h3 (x : ℝ) : ∫ z in D, ζ z * (x - f z) ^ 2 ∂μ = x ^ 2 * ∫ z in D, ζ z ∂μ -
      2 * x * (m * ∫ z in D, ζ z ∂μ) + ∫ z in D, ζ z * f z ^ 2 ∂μ := by
    rw [← hm, ← integral_const_mul, ← integral_const_mul, ← integral_sub, ← integral_add]
    · exact integral_congr_ae (.of_forall fun z => by ring)
    · exact ((h0.const_mul _).sub (h1.const_mul _)).integrableOn
    · exact h2.integrableOn
    · exact (h0.const_mul _).integrableOn
    · exact (h1.const_mul _).integrableOn
  have h4 : 0 ≤ (m - a) ^ 2 * ∫ z in D, ζ z ∂μ :=
    mul_nonneg (sq_nonneg _) (integral_nonneg hζ)
  rw [h3, h3]
  linarith

/-- **Means over classes are near.** -/
theorem exists_forall_integral_sq_le {S : Type*} [TopologicalSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {K : S → S → ℝ} (hK : Continuous fun x : S × S => K x.1 x.2) {C : Set S} (hC : IsClosed C)
    {c : ℝ} (hc : 0 < c) (h1 : ∀ p ∈ C, ∀ z ∈ C, K p z = 0 ∨ c ≤ K p z) (h2 : ∀ p ∈ C, K p p ≠ 0)
    (h3 : ∀ p ∈ C, ∀ z ∈ C, K p z = K z p)
    (h4 : ∀ p ∈ C, ∀ z ∈ C, ∀ x ∈ C, K p z ≠ 0 → K x z ≠ 0 → K p x ≠ 0) {ζ : S → ℝ}
    (hζ : Continuous ζ) (hζ0 : ∀ p, 0 ≤ ζ p) (hζC : ∀ p, ζ p ≠ 0 → p ∈ C) :
    ∃ c₀ > 0, ∀ c' ∈ Ioc 0 c₀, ∀ (f : S → ℝ) (B η : ℝ) (Z : Set S), Continuous f →
      (∀ p, |f p| ≤ B) → MeasurableSet Z →
      (∀ p ∉ Z, ∀ z ∉ Z, ζ p ≠ 0 → ζ z ≠ 0 → K p z ≠ 0 → |f p - f z| ≤ η) →
        let m p := (∫ z, step c' (K p z) * (ζ z * f z) ∂μ) *
          inverse c' (∫ z, step c' (K p z) * ζ z ∂μ)
        ∫ p, ζ p * (m p - f p) ^ 2 ∂μ ≤ η ^ 2 * ∫ p, ζ p ∂μ + 8 * B ^ 2 * ∫ p in Z, ζ p ∂μ := by
  have hi {g : S → ℝ} (hg : Continuous g) : Integrable g μ :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  -- the classes
  have hO (p : S) : IsOpen {z | K p z ≠ 0} :=
    isOpen_ne_fun (hK.comp (.prodMk_right p)) continuous_const
  let D (p : S) : Set S := C ∩ {z | K p z ≠ 0}
  have hD (p : S) : MeasurableSet (D p) := hC.measurableSet.inter (hO p).measurableSet
  have hDD {p q : S} (hp : p ∈ C) (hq : q ∈ C) (h : K p q ≠ 0) : D p = D q :=
    Set.ext fun z => and_congr_right fun hz =>
      ⟨fun hpz => h4 q hq p hp z hz (h3 p hp q hq ▸ h) (h3 p hp z hz ▸ hpz),
        fun hqz => h4 p hp q hq z hz h (h3 q hq z hz ▸ hqz)⟩
  obtain ⟨F, hF, hCF⟩ := hC.isCompact.elim_nhds_subcover (fun p => {z | K p z ≠ 0})
    fun p hp => (hO p).mem_nhds (h2 p hp)
  -- their masses
  obtain ⟨c₀, ⟨hc₀, hF'⟩, h0⟩ : ∃ c₀ : ℝ, (c₀ ≤ c ∧ ∀ p ∈ F, ∫ z in D p, ζ z ∂μ = 0 ∨
      c₀ ≤ ∫ z in D p, ζ z ∂μ) ∧ 0 < c₀ := by
    refine (((eventually_le_nhds hc).and ((Filter.eventually_all_finset F).2 fun p _ => ?_)
      ).filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    rcases (integral_nonneg hζ0 : 0 ≤ ∫ z in D p, ζ z ∂μ).eq_or_lt with h | h
    · exact .of_forall fun _ => .inl h.symm
    · exact (eventually_le_nhds h).mono fun _ => .inr
  refine ⟨c₀, h0, fun c' hc' f B η Z hf hB hZ h => ?_⟩
  intro m
  have h5 (p : S) (hp : p ∈ C) (g : S → ℝ) (hg : ∀ z, g z ≠ 0 → z ∈ C) :
      ∫ z, step c' (K p z) * g z ∂μ = ∫ z in D p, g z ∂μ := by
    rw [← integral_indicator (hD p)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    by_cases hz : g z = 0
    · simp [indicator, hz]
    · rcases h1 p hp z (hg z hz) with h | h
      · simp [h, D, step_eq_zero hc'.1 (by linarith [hc'.1] : (0 : ℝ) ≤ c' / 4)]
      · have h6 : z ∈ D p := ⟨hg z hz, (hc.trans_le h).ne'⟩
        simp only [indicator_of_mem h6, step_eq_one hc'.1 (by linarith [hc'.1, hc'.2] :
          c' / 2 ≤ K p z), one_mul]
  have hf1 := hζ.mul hf
  have hmD {p q : S} (hp : p ∈ F) (hq : q ∈ D p) :
      m q = (∫ z in D p, ζ z * f z ∂μ) * inverse c' (∫ z in D p, ζ z ∂μ) := by
    have h6 : D q = D p := (hDD (hF p hp) hq.1 hq.2).symm
    simp only [m]
    rw [h5 q hq.1 _ fun z hz => hζC z (left_ne_zero_of_mul hz), h5 q hq.1 _ hζC, h6]
  have hH : Integrable (fun p => η ^ 2 * ζ p + 8 * B ^ 2 * Z.indicator ζ p) μ :=
    ((hi hζ).const_mul _).add (((hi hζ).indicator hZ).const_mul _)
  have h7 : ∫ p, (η ^ 2 * ζ p + 8 * B ^ 2 * Z.indicator ζ p) ∂μ =
      η ^ 2 * ∫ p, ζ p ∂μ + 8 * B ^ 2 * ∫ p in Z, ζ p ∂μ := by
    rw [integral_add ((hi hζ).const_mul _) (((hi hζ).indicator hZ).const_mul _),
      integral_const_mul, integral_const_mul, integral_indicator hZ]
  rw [← h7]
  by_cases hm : Integrable (fun p => ζ p * (m p - f p) ^ 2) μ
  · rw [← sub_nonneg, ← integral_sub hH hm]
    refine integral_nonneg_of_classes (D := D) (F := F) (hH.sub hm) hD (fun p hp q hq => ?_)
      (fun p hp => ?_) fun z hz => ?_
    · refine or_iff_not_imp_right.2 fun h8 => ?_
      obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h8
      exact hDD (hF p hp) (hF q hq) (h4 p (hF p hp) z hz.1 q (hF q hq) hz.2 hz'.2)
    · obtain ⟨a, ha, ha'⟩ : ∃ a, |a| ≤ B ∧ ∀ z ∈ D p, z ∉ Z → ζ z ≠ 0 → |a - f z| ≤ η := by
        by_cases h8 : ∃ q ∈ D p, q ∉ Z ∧ ζ q ≠ 0
        · obtain ⟨q, hq, hqZ, hqζ⟩ := h8
          refine ⟨f q, hB q, fun z hz hzZ hzζ => h q hqZ z hzZ hqζ hzζ ?_⟩
          rw [hDD (hF p hp) hq.1 hq.2] at hz
          exact hz.2
        · exact ⟨0, by simpa using (abs_nonneg _).trans (hB p),
            fun z hz hzZ hzζ => (h8 ⟨z, hz, hzZ, hzζ⟩).elim⟩
      rw [integral_sub hH.integrableOn hm.integrableOn, sub_nonneg,
        setIntegral_congr_fun (hD p) fun z hz => by rw [hmD hp hz]]
      refine (setIntegral_sq_le (hi hζ) (hi hf1) (hi (hζ.mul (hf.pow 2))) hζ0 ?_ (a := a)).trans
        (setIntegral_mono_on (hi (by fun_prop)).integrableOn hH.integrableOn (hD p) fun z hz => ?_)
      · rcases hF' p hp with h8 | h8
        · rw [h8, mul_zero, ← norm_le_zero_iff]
          refine (norm_integral_le_of_norm_le ((hi hζ).const_mul B).integrableOn
            (.of_forall fun z => ?_)).trans_eq (by rw [integral_const_mul, h8, mul_zero])
          rw [norm_mul, Real.norm_of_nonneg (hζ0 z), mul_comm]
          exact mul_le_mul_of_nonneg_right (hB z) (hζ0 z)
        · rw [inverse, step_eq_one hc'.1 (by linarith [hc'.1, hc'.2]), mul_assoc,
            div_mul_cancel₀ _ (h0.trans_le h8).ne', mul_one]
      · have h8 := hζ0 z
        by_cases hzZ : z ∈ Z
        · have h9 := abs_le.1 ha
          have h10 := abs_le.1 (hB z)
          have h11 : (a - f z) ^ 2 ≤ (2 * B) ^ 2 := sq_le_sq' (by linarith) (by linarith)
          rw [indicator_of_mem hzZ]
          nlinarith
        · rw [indicator_of_notMem hzZ, mul_zero, add_zero, mul_comm]
          rcases eq_or_ne (ζ z) 0 with h9 | h9
          · simp [h9]
          · exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (ha' z hz hzZ h9)).1
              (abs_le.1 (ha' z hz hzZ h9)).2) h8
    · have hz' : z ∈ C := hζC z fun h8 => hz (by simp [h8, indicator])
      obtain ⟨p, hp, hpz⟩ := mem_iUnion₂.1 (hCF hz')
      exact ⟨p, hp, hz', hpz⟩
  · rw [integral_undef hm]
    exact integral_nonneg fun p => by
      have := hζ0 p
      have := indicator_nonneg (fun p _ => hζ0 p) p (s := Z)
      positivity

end BareCurves.Sheets
