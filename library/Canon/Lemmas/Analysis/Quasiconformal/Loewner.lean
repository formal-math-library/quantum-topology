import Canon.Lemmas.Analysis.Quasiconformal.Lines
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Integral.Average

/-!
# A capacity bound for two continua in a convex domain

A function on a bounded convex domain whose oscillation along almost every segment is bounded by
the integral of a function `g`, and which is `1` on one connected set and `0` on another, has
`∫ g ^ n` bounded below in terms of the diameters of the two sets. The proof compares averages
over shrinking balls (Poincaré inequality) and covers one of the sets by Vitali's lemma.

## Main result

* `Quasiconformal.exists_capacity_bound`
-/

open Set Metric Filter MeasureTheory Module
open scoped Topology ENNReal

noncomputable section

namespace Quasiconformal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The oscillation of `w` along almost every segment in `D` is bounded by the integral of `g`. -/
def HasLineBound (w : E → ℝ) (D : Set E) (g : E → ℝ≥0∞) : Prop :=
  ∀ v : E, ∀ᵐ x ∂μ, (∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ D) →
    ENNReal.ofReal |w (x + v) - w x| ≤
      ENNReal.ofReal ‖v‖ * ∫⁻ t in Icc (0 : ℝ) 1, g (x + t • v)

/-- The Poincaré inequality for two subsets of a small convex set. -/
theorem HasLineBound.lintegral_pair_le {w : E → ℝ} {D : Set E} {g : E → ℝ≥0∞}
    (hw : HasLineBound μ w D g) (hwm : Measurable w) (hg : Measurable g) {T : Set E}
    (hT : Convex ℝ T) (hTm : MeasurableSet T) (hTD : T ⊆ D) {x₀ : E} {r : ℝ}
    (hTr : T ⊆ closedBall x₀ r) {A B : Set E} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAT : A ⊆ T) (hBT : B ⊆ T) :
    ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal |w x - w y| ∂μ ∂μ ≤
      ENNReal.ofReal (2 * r) * μ (closedBall 0 (2 * r)) * ∫⁻ z in T, g z ∂μ := by
  set F : E → E → ℝ≥0∞ := fun x y =>
    A.indicator 1 x * B.indicator 1 y * ENNReal.ofReal |w x - w y|
  have hFm : Measurable (Function.uncurry F) := by
    refine ((((measurable_one.indicator hA).comp measurable_fst).mul
      ((measurable_one.indicator hB).comp measurable_snd)).mul ?_)
    exact ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hwm.comp measurable_fst).sub (hwm.comp measurable_snd)))
  have e1 : ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal |w x - w y| ∂μ ∂μ =
      ∫⁻ x, ∫⁻ v, F x (x + v) ∂μ ∂μ := by
    rw [← lintegral_indicator hA]
    refine lintegral_congr fun x => ?_
    rw [lintegral_add_left_eq_self (F x) x]
    by_cases hx : x ∈ A
    · rw [indicator_of_mem hx, ← lintegral_indicator hB]
      refine lintegral_congr fun y => ?_
      by_cases hy : y ∈ B <;> simp [F, hx, hy]
    · simp [F, hx]
  have hF' : Measurable (Function.uncurry fun x v => F x (x + v)) :=
    hFm.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  rw [e1, lintegral_lintegral_swap hF'.aemeasurable]
  calc ∫⁻ v, ∫⁻ x, F x (x + v) ∂μ ∂μ
      ≤ ∫⁻ v, (closedBall (0 : E) (2 * r)).indicator
          (fun _ => ENNReal.ofReal (2 * r) * ∫⁻ z in T, g z ∂μ) v ∂μ := by
        refine lintegral_mono fun v => ?_
        by_cases hv : v ∈ closedBall (0 : E) (2 * r)
        swap
        · rw [indicator_of_notMem hv]
          refine le_of_eq (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x => ?_))
          by_cases hx : x ∈ A
          · by_cases hy : x + v ∈ B
            · refine absurd ?_ hv
              rw [mem_closedBall_zero_iff, show ‖v‖ = dist (x + v) x by simp [dist_eq_norm]]
              linarith [dist_triangle_right (x + v) x x₀, mem_closedBall.1 (hTr (hBT hy)),
                mem_closedBall.1 (hTr (hAT hx))]
            · simp [F, hy]
          · simp [F, hx]
        rw [indicator_of_mem hv]
        have hae : (fun x => F x (x + v)) ≤ᵐ[μ] fun x =>
            ENNReal.ofReal (2 * r) * ∫⁻ t in Icc (0 : ℝ) 1, T.indicator g (x + t • v) := by
          filter_upwards [hw v] with x hx
          by_cases hxA : x ∈ A
          swap
          · simp [F, hxA]
          by_cases hxB : x + v ∈ B
          swap
          · simp [F, hxB]
          have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • v ∈ T := fun t ht =>
            hT.add_smul_mem (hAT hxA) (hBT hxB) ht
          have h2 : ∫⁻ t in Icc (0 : ℝ) 1, T.indicator g (x + t • v) =
              ∫⁻ t in Icc (0 : ℝ) 1, g (x + t • v) :=
            setLIntegral_congr_fun measurableSet_Icc fun t ht => indicator_of_mem (hseg t ht) g
          rw [h2]
          simp only [F, indicator_of_mem hxA, indicator_of_mem hxB, Pi.one_apply, one_mul,
            abs_sub_comm (w x)]
          refine (hx fun t ht => hTD (hseg t ht)).trans ?_
          gcongr
          exact mem_closedBall_zero_iff.1 hv
        refine (lintegral_mono_ae hae).trans ?_
        have hTg : Measurable (Function.uncurry fun (a : E) (t : ℝ) => T.indicator g (a + t • v)) :=
          (hg.indicator hTm).comp
            (Continuous.measurable (by fun_prop : Continuous fun p : E × ℝ => p.1 + p.2 • v))
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_lintegral_swap hTg.aemeasurable]
        gcongr
        calc ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x, T.indicator g (x + t • v) ∂μ
            = ∫⁻ _t in Icc (0 : ℝ) 1, ∫⁻ z in T, g z ∂μ := by
              refine lintegral_congr fun t => ?_
              rw [lintegral_add_right_eq_self (T.indicator g) (t • v), lintegral_indicator hTm]
          _ ≤ ∫⁻ z in T, g z ∂μ := by simp
    _ = _ := by
        rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
        ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- The difference of two averages is bounded by the double integral of the oscillation. -/
theorem enorm_setAverage_sub_mul_le {w : E → ℝ} {A B : Set E} (hA : IntegrableOn w A μ)
    (hB : IntegrableOn w B μ) (hA' : μ A ≠ ∞) (hB' : μ B ≠ ∞) :
    ENNReal.ofReal |(⨍ x in A, w x ∂μ) - ⨍ x in B, w x ∂μ| * μ A * μ B ≤
      ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal |w x - w y| ∂μ ∂μ := by
  have hinner : ∀ x, ∫ y in B, (w x - w y) ∂μ = μ.real B * (w x - ⨍ y in B, w y ∂μ) := fun x => by
    rw [integral_sub (show IntegrableOn (fun _ => w x) B μ from integrableOn_const hB') hB,
      setIntegral_const, smul_eq_mul, mul_sub,
      ← measure_smul_setAverage _ hB', smul_eq_mul]
  have houter : ∫ x in A, ∫ y in B, (w x - w y) ∂μ ∂μ =
      μ.real A * μ.real B * ((⨍ x in A, w x ∂μ) - ⨍ y in B, w y ∂μ) := by
    simp_rw [hinner]
    rw [integral_const_mul,
      integral_sub hA
        (show IntegrableOn (fun _ => ⨍ y in B, w y ∂μ) A μ from integrableOn_const hA'),
      setIntegral_const, smul_eq_mul, ← measure_smul_setAverage _ hA', smul_eq_mul]
    ring
  calc ENNReal.ofReal |(⨍ x in A, w x ∂μ) - ⨍ x in B, w x ∂μ| * μ A * μ B
      = ‖∫ x in A, ∫ y in B, (w x - w y) ∂μ ∂μ‖ₑ := by
        rw [houter, Real.enorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
          abs_of_nonneg measureReal_nonneg, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
          ENNReal.ofReal_toReal hA', ENNReal.ofReal_toReal hB']
        ring
    _ ≤ ∫⁻ x in A, ‖∫ y in B, (w x - w y) ∂μ‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ x in A, ∫⁻ y in B, ENNReal.ofReal |w x - w y| ∂μ ∂μ := by
        refine lintegral_mono fun x => (enorm_integral_le_lintegral_enorm _).trans_eq ?_
        simp [Real.enorm_eq_ofReal_abs]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A convex set contains a ball of proportional radius near each of its points. -/
theorem ball_subset_convex {D : Set E} (hD : Convex ℝ D) {c x : E} {θ R r : ℝ}
    (hθ : θ ≤ 1) (hin : ball c (θ * R) ⊆ D) (hout : D ⊆ ball c R) (hx : x ∈ D)
    (hr : 0 < r) (hrR : r ≤ 2 * R) :
    ball ((1 - r / (2 * R)) • x + (r / (2 * R)) • c) (θ * r / 2) ⊆ D ∩ ball x r := by
  set s := r / (2 * R)
  have hR : 0 < R := by linarith
  have hs : 0 < s := by positivity
  have hs1 : s ≤ 1 := (div_le_one (by linarith)).2 hrR
  have hsR : s * R = r / 2 := by simp only [s]; field_simp
  intro z hz
  set u := z - ((1 - s) • x + s • c) with hu
  rw [mem_ball, dist_eq_norm, ← hu] at hz
  have hc' : c + s⁻¹ • u ∈ D := hin (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_eq_abs,
      abs_of_pos hs, ← div_eq_inv_mul, div_lt_iff₀ hs]
    nlinarith)
  have hz' : z = (1 - s) • x + s • (c + s⁻¹ • u) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul, hu]; abel
  refine ⟨hz' ▸ hD hx hc' (by linarith) hs.le (by ring), ?_⟩
  rw [mem_ball, dist_eq_norm, hz',
    show (1 - s) • x + s • (c + s⁻¹ • u) - x = s • (c + s⁻¹ • u - x) by module, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs]
  have h1 := mem_ball.1 (hout hc')
  have h2 := mem_ball.1 (hout hx)
  rw [← dist_eq_norm]
  nlinarith [dist_triangle_right (c + s⁻¹ • u) x c]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
  [μ.IsAddHaarMeasure] in
/-- A measurable function with values in the unit interval is integrable on sets of finite
measure. -/
theorem integrableOn_of_mem_Icc {w : E → ℝ} (hwm : Measurable w)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ 1) {A : Set E} (hA : μ A ≠ ∞) : IntegrableOn w A μ :=
  Measure.integrableOn_of_bounded (M := 1) hA hwm.aestronglyMeasurable (Eventually.of_forall
    fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hw x).1]; exact (hw x).2)

omit [NormedAddCommGroup E] [BorelSpace E] [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E]
  [NormedSpace ℝ E] in
/-- The integral of a function is bounded by the integral of its `n`-th power. -/
theorem setLIntegral_le_add_pow (g : E → ℝ≥0∞) (T : Set E) {l : ℝ} (hl : 0 < l) {n : ℕ}
    (hn : 1 ≤ n) : ∫⁻ z in T, g z ∂μ ≤
      ENNReal.ofReal l * μ T + (ENNReal.ofReal (l ^ (n - 1)))⁻¹ * ∫⁻ z in T, g z ^ n ∂μ := by
  have hl0 : ENNReal.ofReal (l ^ (n - 1)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  calc ∫⁻ z in T, g z ∂μ
      ≤ ∫⁻ z in T, (ENNReal.ofReal l + (ENNReal.ofReal (l ^ (n - 1)))⁻¹ * g z ^ n) ∂μ := by
        refine lintegral_mono fun z => ?_
        rcases le_total (g z) (ENNReal.ofReal l) with h | h
        · exact le_add_right h
        · refine le_add_left ?_
          rw [mul_comm, ← div_eq_mul_inv,
            ENNReal.le_div_iff_mul_le (.inl hl0) (.inl ENNReal.ofReal_ne_top),
            ENNReal.ofReal_pow hl.le]
          calc g z * ENNReal.ofReal l ^ (n - 1) ≤ g z * g z ^ (n - 1) := by gcongr
            _ = g z ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn]
    _ = _ := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hl0)]

/-- Halving the radius moves the average by little when the energy in the larger ball is small. -/
theorem HasLineBound.abs_setAverage_sub_le [Nontrivial E] {w : E → ℝ} {D : Set E}
    {g : E → ℝ≥0∞} (hw : HasLineBound μ w D g) (hwm : Measurable w)
    (hw01 : ∀ x, 0 ≤ w x ∧ w x ≤ 1) (hg : Measurable g) (hDo : IsOpen D) (hD : Convex ℝ D)
    {c x : E} {θ R r l B : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hin : ball c (θ * R) ⊆ D)
    (hout : D ⊆ ball c R) (hx : x ∈ D) (hr : 0 < r) (hrR : r ≤ 2 * R) (hl : 0 < l) (hB : 0 ≤ B)
    (hG : ∫⁻ z in D ∩ closedBall x r, g z ^ finrank ℝ E ∂μ ≤ ENNReal.ofReal B) :
    |(⨍ z in D ∩ ball x (r / 2), w z ∂μ) - ⨍ z in D ∩ ball x r, w z ∂μ| ≤
      2 * (16 / θ ^ 2) ^ finrank ℝ E * r *
        (l + B / (l ^ (finrank ℝ E - 1) * r ^ finrank ℝ E * μ.real (closedBall 0 1))) := by
  set n := finrank ℝ E
  set ω := μ.real (closedBall (0 : E) 1)
  have hn : 1 ≤ n := Module.finrank_pos (R := ℝ)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne'
    measure_closedBall_lt_top.ne
  have hω' : ENNReal.ofReal ω = μ (closedBall 0 1) :=
    ENNReal.ofReal_toReal measure_closedBall_lt_top.ne
  have hlow : ∀ s, 0 < s → s ≤ 2 * R →
      ENNReal.ofReal ((θ * s / 2) ^ n * ω) ≤ μ (D ∩ ball x s) := fun s hs hsR => by
    refine le_trans (le_of_eq ?_) (measure_mono (ball_subset_convex hD hθ1 hin hout hx hs hsR))
    rw [ENNReal.ofReal_mul (by positivity), hω', Measure.addHaar_ball μ _ (by positivity),
      Measure.addHaar_unitClosedBall_eq_addHaar_unitBall]
  have hfin : ∀ s, μ (D ∩ ball x s) ≠ ∞ := fun s =>
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  set T := D ∩ closedBall x r
  have hs2 : D ∩ ball x (r / 2) ⊆ T := fun z hz =>
    ⟨hz.1, mem_closedBall.2 (by linarith [mem_ball.1 hz.2])⟩
  have h1 := (enorm_setAverage_sub_mul_le μ (integrableOn_of_mem_Icc μ hwm hw01 (hfin (r / 2)))
    (integrableOn_of_mem_Icc μ hwm hw01 (hfin r)) (hfin _) (hfin _)).trans
    (hw.lintegral_pair_le μ hwm hg (hD.inter (convex_closedBall x r))
      (hDo.measurableSet.inter measurableSet_closedBall) inter_subset_left inter_subset_right
      (hDo.measurableSet.inter measurableSet_ball) (hDo.measurableSet.inter measurableSet_ball)
      hs2 (inter_subset_inter_right _ ball_subset_closedBall))
  have h2 : ∫⁻ z in T, g z ∂μ ≤ ENNReal.ofReal (l * (r ^ n * ω) + B / l ^ (n - 1)) := by
    refine (setLIntegral_le_add_pow μ g T hl hn).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hl.le,
      ENNReal.ofReal_mul (p := r ^ n) (by positivity), hω', ← Measure.addHaar_closedBall' μ x hr.le,
      div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity)]
    exact add_le_add (mul_le_mul_right (measure_mono inter_subset_right) _)
      (mul_le_mul_right hG _)
  have h3 : ENNReal.ofReal (|(⨍ z in D ∩ ball x (r / 2), w z ∂μ) - ⨍ z in D ∩ ball x r, w z ∂μ| *
      ((θ * (r / 2) / 2) ^ n * ω) * ((θ * r / 2) ^ n * ω)) ≤
      ENNReal.ofReal (2 * r * ((2 * r) ^ n * ω) * (l * (r ^ n * ω) + B / l ^ (n - 1))) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.ofReal_mul (p := 2 * r * ((2 * r) ^ n * ω)) (by positivity),
      ENNReal.ofReal_mul (p := 2 * r) (by positivity),
      ENNReal.ofReal_mul (p := (2 * r) ^ n) (by positivity), hω',
      ← Measure.addHaar_closedBall' μ 0 (show 0 ≤ 2 * r by positivity)]
    refine (mul_le_mul' (mul_le_mul_right (hlow _ (half_pos hr) (by linarith)) _)
      (hlow r hr hrR)).trans (h1.trans (mul_le_mul_right h2 _))
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  refine le_of_mul_le_mul_right (a := (θ * (r / 2) / 2) ^ n * ω * ((θ * r / 2) ^ n * ω)) ?_
    (by positivity)
  rw [← mul_assoc]
  refine h3.trans_eq ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
  simp only [hk, Nat.add_sub_cancel_left, pow_add, pow_one, div_pow, mul_pow]
  field_simp
  ring_nf
  simp only [pow_mul]
  rw [show (16 : ℝ) ^ k = (2 ^ k) ^ 4 by rw [← pow_mul, mul_comm k, pow_mul]; norm_num]

/-- A point at which the function is far from its average has a ball of large energy about it. -/
theorem exists_energy_lower_bound [Nontrivial E] {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ {D : Set E} {c : E} {R : ℝ}, IsOpen D → Convex ℝ D →
      ball c (θ * R) ⊆ D → D ⊆ ball c R → ∀ {w : E → ℝ}, Measurable w → ContinuousOn w D →
      (∀ x, 0 ≤ w x ∧ w x ≤ 1) → ∀ {g : E → ℝ≥0∞}, Measurable g → HasLineBound μ w D g →
      ∀ x ∈ D, 1 / 2 ≤ |w x - ⨍ z in D, w z ∂μ| → ∃ j : ℕ, ENNReal.ofReal (η * (1 / 2) ^ j) <
        ∫⁻ z in D ∩ closedBall x (2 * R * (1 / 2) ^ j), g z ^ finrank ℝ E ∂μ := by
  set n := finrank ℝ E
  have hn : 1 ≤ n := Module.finrank_pos (R := ℝ)
  set ω := μ.real (closedBall (0 : E) 1)
  have hω : 0 < ω := ENNReal.toReal_pos (measure_closedBall_pos μ _ one_pos).ne'
    measure_closedBall_lt_top.ne
  set q : ℝ := 1 - 1 / (2 * n)
  have hn0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq : (1 : ℝ) / 2 ≤ q := by
    simp only [q]; linarith [one_div_le_one_div_of_le two_pos (by linarith : (2 : ℝ) ≤ 2 * n)]
  have hq1 : q < 1 := by simp only [q]; linarith [show (0 : ℝ) < 1 / (2 * n) by positivity]
  have hqn : (1 : ℝ) / 2 ≤ q ^ n := by
    have h := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by linarith) n
    simp only [q]
    refine le_trans (le_of_eq ?_) h
    field_simp
    ring
  set C₁ : ℝ := 2 * (16 / θ ^ 2) ^ n
  have hC₁ : 0 < C₁ := by positivity
  set σ : ℝ := (1 - q) / (16 * C₁)
  have hσ : 0 < σ := div_pos (by linarith) (by positivity)
  set η : ℝ := σ ^ n * ω
  refine ⟨η, by positivity,
    fun {D c R} hDo hD hin hout {w} hwm hwc hw01 {g} hg hw x hx hxm => ?_⟩
  by_contra hcon
  push Not at hcon
  have hR : 0 < R := pos_of_mem_ball (hout hx)
  set r : ℕ → ℝ := fun j => 2 * R * (1 / 2) ^ j
  have hr : ∀ j, 0 < r j := fun j => by positivity
  have hrR : ∀ j, r j ≤ 2 * R := fun j =>
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  set M : ℕ → ℝ := fun j => ⨍ z in D ∩ ball x (r j), w z ∂μ
  have hstep : ∀ j, |M (j + 1) - M j| ≤ 2 * C₁ * σ * q ^ j := fun j => by
    have hq0 : 0 < q := by linarith
    have hrs : r (j + 1) = r j / 2 := by simp only [r, pow_succ]; ring
    have hle := hw.abs_setAverage_sub_le μ hwm hw01 hg hDo hD hθ hθ1 hin hout hx (hr j) (hrR j)
      (l := σ * q ^ j / r j) (by positivity [hr j]) (B := η * (1 / 2) ^ j) (by positivity) (hcon j)
    simp only [M, hrs]
    refine hle.trans ?_
    have hB : η * (1 / 2) ^ j ≤ σ ^ n * ω * (q ^ j) ^ n := by
      rw [← pow_mul, mul_comm j n, pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hqn j) (by positivity)
    calc 2 * (16 / θ ^ 2) ^ n * r j * (σ * q ^ j / r j +
          η * (1 / 2) ^ j / ((σ * q ^ j / r j) ^ (n - 1) * r j ^ n * ω))
        ≤ C₁ * r j * (σ * q ^ j / r j +
          σ ^ n * ω * (q ^ j) ^ n / ((σ * q ^ j / r j) ^ (n - 1) * r j ^ n * ω)) := by
          have := hr j
          gcongr
      _ = 2 * C₁ * σ * q ^ j := by
          have := (hr j).ne'
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
          simp only [hk, Nat.add_sub_cancel_left, div_pow, mul_pow, pow_add, pow_one]
          field_simp
          ring
  have hsum : ∀ N, |M N - M 0| ≤ 1 / 8 := fun N => by
    have h1 := dist_le_range_sum_dist M N
    rw [Real.dist_eq, abs_sub_comm] at h1
    refine h1.trans ((Finset.sum_le_sum (g := fun j => 2 * C₁ * σ * q ^ j) fun j _ => ?_).trans ?_)
    · rw [Real.dist_eq, abs_sub_comm]; exact hstep j
    rw [← Finset.mul_sum]
    calc 2 * C₁ * σ * ∑ j ∈ Finset.range N, q ^ j ≤ 2 * C₁ * σ * (1 / (1 - q)) := by
          gcongr
          rw [geom_sum_eq hq1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
          gcongr
          linarith [pow_nonneg (by linarith : (0 : ℝ) ≤ q) N]
      _ = 1 / 8 := by
          simp only [σ]
          field_simp [(by linarith : (1 : ℝ) - q ≠ 0)]
          norm_num
  have hM0 : M 0 = ⨍ z in D, w z ∂μ := by
    have : D ∩ ball x (r 0) = D := inter_eq_left.2 fun z hz => mem_ball.2 (by
      simp only [r, pow_zero, mul_one]
      linarith [dist_triangle_right z x c, mem_ball.1 (hout hz), mem_ball.1 (hout hx)])
    simp only [M, this]
  obtain ⟨ε, hε, hεw⟩ := Metric.continuousAt_iff.1
    (hwc.continuousAt (hDo.mem_nhds hx)) (1 / 8) (by norm_num)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by positivity : (0 : ℝ) < 2 * R))
    (show (1 / 2 : ℝ) < 1 by norm_num)
  rw [lt_div_iff₀ (by positivity), mul_comm] at hN
  have hfin : μ (D ∩ ball x (r N)) ≠ ∞ :=
    ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hpos : 0 < μ.real (D ∩ ball x (r N)) := ENNReal.toReal_pos
    ((hDo.inter isOpen_ball).measure_pos μ ⟨x, hx, mem_ball_self (hr N)⟩).ne' hfin
  have hMN : |M N - w x| ≤ 1 / 8 := by
    have h1 : ‖∫ z in D ∩ ball x (r N), (w z - w x) ∂μ‖ ≤ 1 / 8 * μ.real (D ∩ ball x (r N)) := by
      refine norm_setIntegral_le_of_norm_le_const hfin.lt_top fun z hz => ?_
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact (hεw ((mem_ball.1 hz.2).trans hN)).le
    rw [integral_sub (integrableOn_of_mem_Icc μ hwm hw01 hfin) (integrableOn_const hfin),
      setIntegral_const, ← measure_smul_setAverage _ hfin, smul_eq_mul, smul_eq_mul, ← mul_sub,
      Real.norm_eq_abs, abs_mul, abs_of_pos hpos, mul_comm] at h1
    exact le_of_mul_le_mul_right h1 hpos
  have := hsum N
  rw [hM0] at this
  rw [abs_le] at hMN this
  rcases le_or_gt 0 (w x - ⨍ z in D, w z ∂μ) with h | h
  · rw [abs_of_nonneg h] at hxm; linarith
  · rw [abs_of_neg h] at hxm; linarith

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- A connected set each point of which has a ball of energy proportional to its radius has
diameter at most a multiple of the total energy. -/
theorem ofReal_dist_le_of_energy [TopologicalSpace.SeparableSpace E] {D V : Set E}
    (hDm : MeasurableSet D)
    (hV : IsPreconnected V) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) {g : E → ℝ≥0∞}
    (h : ∀ x ∈ V, ∃ j : ℕ, ENNReal.ofReal (η * (1 / 2) ^ j) <
      ∫⁻ z in D ∩ closedBall x (2 * R * (1 / 2) ^ j), g z ∂μ)
    {a b : E} (ha : a ∈ V) (hb : b ∈ V) :
    ENNReal.ofReal (dist a b) ≤ ENNReal.ofReal (16 / η * R) * ∫⁻ z in D, g z ∂μ := by
  choose! j hj using h
  set ρ : E → ℝ := fun x => 2 * R * (1 / 2) ^ j x
  obtain ⟨W, hWV, hWd, hWcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    V id ρ (2 * R) (fun x _ => mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num))) 4 (by norm_num)
  have hWc : W.Countable :=
    Set.PairwiseDisjoint.countable_of_isOpen (s := fun x => ball x (ρ x))
      (hWd.mono fun x => ball_subset_closedBall) (fun x _ => isOpen_ball)
      (fun x _ => nonempty_ball.2 (by positivity))
  have himage : Icc 0 (dist a b) ⊆ ⋃ x ∈ W, closedBall (dist a x) (4 * ρ x) := by
    intro s hs
    obtain ⟨z, hz, hzs⟩ := hV.intermediate_value ha hb
      (show Continuous fun z => dist a z by fun_prop).continuousOn
      ⟨(dist_self a).le.trans hs.1, hs.2⟩
    obtain ⟨x, hx, hsub⟩ := hWcov z hz
    refine mem_iUnion₂.2 ⟨x, hx, mem_closedBall.2 ?_⟩
    have hzx := mem_closedBall.1 (hsub (mem_closedBall_self (by positivity)))
    calc dist s (dist a x) = |dist a z - dist a x| := by rw [Real.dist_eq, ← hzs]
      _ ≤ dist z x := by rw [dist_comm a z, dist_comm a x]; exact abs_dist_sub_le _ _ _
      _ ≤ 4 * ρ x := hzx
  have h1 := measure_mono (μ := volume) himage
  rw [Real.volume_Icc, sub_zero] at h1
  refine h1.trans ((measure_biUnion_le _ hWc _).trans ?_)
  calc ∑' x : W, volume (closedBall (dist a x) (4 * ρ x))
      ≤ ∑' x : W, ENNReal.ofReal (16 / η * R) * ∫⁻ z in D ∩ closedBall x (ρ x), g z ∂μ := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [Real.volume_closedBall]
        refine le_trans (le_of_eq ?_) (mul_le_mul_right (hj x (hWV x.2)).le _)
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [ρ]
        field_simp
        ring
    _ = ENNReal.ofReal (16 / η * R) * ∫⁻ z in ⋃ x ∈ W, D ∩ closedBall x (ρ x), g z ∂μ := by
        have hd' : W.PairwiseDisjoint fun x => D ∩ closedBall x (ρ x) :=
          hWd.mono fun x => inter_subset_right
        rw [ENNReal.tsum_mul_left, lintegral_biUnion hWc
          (fun x _ => hDm.inter measurableSet_closedBall) hd']
    _ ≤ _ := by
        gcongr
        exact iUnion₂_subset fun x _ => inter_subset_left

/-- **Capacity bound.** A function on a convex domain of bounded eccentricity that is `1` on one
connected set and `0` on another has gradient with `n`-th power integral bounded below by the
smaller diameter divided by the radius of the domain. -/
theorem exists_capacity_bound [Nontrivial E] {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {D : Set E} {c : E} {R : ℝ}, IsOpen D → Convex ℝ D →
      ball c (θ * R) ⊆ D → D ⊆ ball c R → ∀ {w : E → ℝ}, ContinuousOn w D →
      (∀ x ∈ D, 0 ≤ w x ∧ w x ≤ 1) → ∀ {g : E → ℝ≥0∞}, Measurable g → HasLineBound μ w D g →
      ∀ {S T : Set E}, S ⊆ D → T ⊆ D → IsPreconnected S → IsPreconnected T →
      (∀ x ∈ S, w x = 1) → (∀ x ∈ T, w x = 0) → ∀ {δ : ℝ}, (∃ a ∈ S, ∃ b ∈ S, δ ≤ dist a b) →
      (∃ a ∈ T, ∃ b ∈ T, δ ≤ dist a b) →
      ENNReal.ofReal δ ≤ ENNReal.ofReal (C * R) * ∫⁻ z in D, g z ^ finrank ℝ E ∂μ := by
  obtain ⟨η, hη, henergy⟩ := exists_energy_lower_bound μ hθ hθ1
  refine ⟨16 / η, by positivity, fun {D c R} hDo hD hin hout {w} hwc hw01 {g} hg hw {S T}
    hS hT hSc hTc hS1 hT0 {δ} hSd hTd => ?_⟩
  classical
  set w' : E → ℝ := D.piecewise w 0
  have hw'm : Measurable w' := hwc.measurable_piecewise continuousOn_const hDo.measurableSet
  have hw'eq : EqOn w' w D := piecewise_eqOn _ _ _
  have hw' : HasLineBound μ w' D g := fun v => by
    filter_upwards [hw v] with x hx hseg
    have h0 : x ∈ D := by simpa using hseg 0 (by simp)
    have h1 : x + v ∈ D := by simpa using hseg 1 (by simp)
    rw [hw'eq h0, hw'eq h1]
    exact hx hseg
  have hw'01 : ∀ x, 0 ≤ w' x ∧ w' x ≤ 1 := fun x => by
    by_cases hx : x ∈ D
    · rw [hw'eq hx]; exact hw01 x hx
    · simp [w', hx]
  set m : ℝ := ⨍ x in D, w' x ∂μ
  obtain ⟨V, hVD, hVc, hVm, a, ha, b, hb, hab⟩ : ∃ V ⊆ D, IsPreconnected V ∧
      (∀ x ∈ V, 1 / 2 ≤ |w' x - m|) ∧ ∃ a ∈ V, ∃ b ∈ V, δ ≤ dist a b := by
    rcases le_total m (1 / 2) with h | h
    · refine ⟨S, hS, hSc, fun x hx => ?_, hSd⟩
      rw [hw'eq (hS hx), hS1 x hx]
      exact le_trans (by linarith) (le_abs_self _)
    · refine ⟨T, hT, hTc, fun x hx => ?_, hTd⟩
      rw [hw'eq (hT hx), hT0 x hx, zero_sub, abs_neg]
      exact h.trans (le_abs_self _)
  exact (ENNReal.ofReal_le_ofReal hab).trans (ofReal_dist_le_of_energy μ hDo.measurableSet hVc
    (pos_of_mem_ball (hout (hVD ha))) hη (fun x hx => henergy hDo hD hin hout hw'm
      (hwc.congr hw'eq) hw'01 hg hw' x (hVD hx) (hVm x hx)) ha hb)

end Quasiconformal
