/-
Examples of elements of the Sobolev spaces over the cylinder on the round sphere.
-/
import Canon.InstantonFloer.Orientation.SobolevSections.Witnesses.RoundCylinder
import Canon.Lemmas.InstantonFloer.SobolevSections.Examples
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# The 1-forms `g(t) i dt` over the round cylinder

Such a form lies in the Sobolev space of the connection `c(t) j dt` exactly when `g` and its
covariant derivative `g'(t) i - 2 c(t) g(t) k` are square integrable with the weight.  A jump of `g`
keeps it out of the space.  No constant bounds the derivatives of these forms by their values, so
the zero operator is not elliptic.

## Main results

* `SingularInstanton.SobolevSectionsTests.toClass_timeForm_mem_sobolevSpace_iff`
* `SingularInstanton.SobolevSectionsTests.jump_notMem_sobolevSpace`
* `SingularInstanton.SobolevSectionsTests.not_isElliptic_zero`
-/

open scoped Quaternion Topology RealInnerProductSpace ContDiff ENNReal
open MeasureTheory Filter Metric

noncomputable section

namespace SingularInstanton.SobolevSectionsTests

open CovariantDerivativeTests
open RoundCylinder (wideBump contDiff_wideBump wideBump_eq_one wideBump_mem wideBump_eq_zero
  hasCompactSupport_wideBump)

/-- The 1-form `g(t) e dt` for a unit `e` of the quaternions. -/
def timeForm (g : ℝ → ℝ) (a : Fin 3) : PairPath := fun t =>
  restrict (sphere 0 1) (fun _ => g t • imUnit a, 0)

theorem formComponent_timeForm (g : ℝ → ℝ) (a : Fin 3) (ν : Fin 4) (t : ℝ) {x : ℍ[ℝ]}
    (hx : ‖x‖ = 1) :
    formComponent (timeForm g a) ν t x = if ν = 0 then g t • imUnit a else 0 := by
  refine Fin.cases ?_ (fun b => ?_) ν
  · exact Set.indicator_of_mem (mem_sphere_zero_iff_norm.2 hx) _
  · simp [formComponent, timeForm, restrict]

theorem lengthSq_timeForm (g : ℝ → ℝ) (a : Fin 3) (t : ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    lengthSq (timeForm g a) t x = g t ^ 2 := by
  simp only [lengthSq, formComponent_timeForm g a _ t hx]
  rw [Finset.sum_eq_single 0 (fun ν _ hν => by simp [hν]) (by simp), if_pos rfl, norm_smul,
    norm_imUnit, mul_one, Real.norm_eq_abs, sq_abs]

theorem isSmoothSection_timeForm {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : Fin 3) :
    IsSmoothSection (fun _ => sphere 0 1) (timeForm g a) := by
  refine ⟨fun p hp => ?_, fun b => ?_, fun t x => ?_⟩
  · have h (q : ℝ × ℍ[ℝ]) (hq : ‖q.2‖⁻¹ • q.2 ∈ sphere (0 : ℍ[ℝ]) 1) :
        (timeForm g a q.1).1 (‖q.2‖⁻¹ • q.2) = g q.1 • imUnit a := Set.indicator_of_mem hq _
    exact ContDiffWithinAt.congr (((hg.comp contDiff_fst).smul
      (contDiff_const (c := imUnit a))).contDiffAt.contDiffWithinAt) (fun q hq => h q hq) (h p hp)
  · simpa [timeForm, restrict] using contDiffOn_const
  · refine ⟨?_, fun hx => Set.indicator_of_notMem hx _, fun b => ?_⟩
    · by_cases hx : x ∈ sphere (0 : ℍ[ℝ]) 1
      · have h : (timeForm g a t).1 x = g t • imUnit a := Set.indicator_of_mem hx _
        simp [h, re_imUnit]
      · have h : (timeForm g a t).1 x = 0 := Set.indicator_of_notMem hx _
        simp [h]
    · simp [timeForm, restrict]

/-- The covariant derivative of `u = g(t) e dt` for the connection `A` is `g'(t) e dt ⊗ dt` and the
sum of the terms `[A_μ, g(t) e] E_μ ⊗ dt`. -/
theorem covariant_timeForm (A : PairPath) {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t)
    (a : Fin 3) (μ ν : Fin 4) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    formComponent (covariant A μ (timeForm g a)) ν t x = if ν = 0 then
      (if μ = 0 then deriv g t else 0) • imUnit a + g t • ⁅formComponent A μ t x, imUnit a⁆
        else 0 := by
  have h1 : alongFrame μ (formComponent (timeForm g a) ν) t x =
      if ν = 0 then (if μ = 0 then deriv g t else 0) • imUnit a else 0 := by
    refine Fin.cases ?_ (fun b => ?_) μ
    · have h : (fun s => formComponent (timeForm g a) ν s x) =
          fun s => if ν = 0 then g s • imUnit a else 0 :=
        funext fun s => formComponent_timeForm g a ν s hx
      refine (congrArg (deriv · t) h).trans ?_
      rw [if_pos rfl]
      split_ifs
      · exact (hg.hasDerivAt.smul_const _).deriv
      · exact deriv_const t (0 : ℍ[ℝ])
    · refine (frameDeriv_congr_sphere b (fun y hy => formComponent_timeForm g a ν t hy) hx).trans ?_
      rw [if_neg (Fin.succ_ne_zero b), zero_smul, ite_self]
      exact frameDeriv_const b _ x
  have h2 : ∑ ρ, ((frameBracket μ ν ρ - frameBracket ν ρ μ + frameBracket ρ μ ν) / 2) •
      formComponent (timeForm g a) ρ t x = 0 := by
    refine Finset.sum_eq_zero fun ρ _ => ?_
    rw [formComponent_timeForm g a ρ t hx]
    split_ifs with h
    · simp [h, frameBracket_zero]
    · exact smul_zero _
  rw [formComponent_covariant, gradient_one, h1, h2, formComponent_timeForm g a ν t hx, sub_zero]
  split_ifs <;> simp [Ring.lie_def, smul_sub]

/-- The square of the length of the covariant derivative of `g(t) i dt` for the connection
`c(t) j dt`. -/
theorem sum_lengthSq_covariant_timeForm {g : ℝ → ℝ} {t : ℝ} (hg : DifferentiableAt ℝ g t)
    (c : ℝ → ℝ) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    ∑ μ, lengthSq (covariant (timeForm c 1) μ (timeForm g 0)) t x =
      deriv g t ^ 2 + 4 * c t ^ 2 * g t ^ 2 := by
  have h (μ : Fin 4) : lengthSq (covariant (timeForm c 1) μ (timeForm g 0)) t x =
      if μ = 0 then ‖deriv g t • imUnit 0 + g t • ⁅c t • imUnit 1, imUnit 0⁆‖ ^ 2 else 0 := by
    simp only [lengthSq, covariant_timeForm _ hg 0 μ _ hx, formComponent_timeForm c 1 μ t hx]
    rw [Finset.sum_eq_single 0 (fun ν _ hν => by simp [hν]) (by simp), if_pos rfl]
    split_ifs <;> simp [Ring.lie_def]
  rw [Finset.sum_eq_single 0 (fun μ _ hμ => by rw [h, if_neg hμ]) (by simp), h, if_pos rfl,
    ← real_inner_self_eq_norm_sq, inner_eq_components, Ring.lie_def]
  simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  simp [imUnit]
  ring

/-- A function of the time is integrable over the cylinder when it is over the line. -/
theorem lintegral_cylinderMeasure_fst_lt_top_iff {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p.1 ∂cylinderMeasure < ⊤ ↔ ∫⁻ t, f t < ⊤ := by
  have hpos : (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ ≠ 0 := by
    rw [Measure.toSphere_apply_univ]
    simp [(measure_ball_pos _ _ one_pos).ne']
  rw [lintegral_cylinderMeasure_fst hf]
  refine ⟨fun h => ?_, fun h => ENNReal.mul_lt_top h (measure_lt_top _ _)⟩
  by_contra h1
  rw [top_le_iff.1 (not_lt.1 h1), ENNReal.top_mul hpos] at h
  exact h.ne rfl

/-- The 1-form `g(t) i dt` lies in the Sobolev space of the connection `c(t) j dt` exactly when `g`
and its covariant derivative `g'(t) i - 2 c(t) g(t) k` are square integrable with the weight. -/
theorem toClass_timeForm_mem_sobolevSpace_iff {g c : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : ContDiff ℝ ∞ c) (ε : ℝ) :
    toClass (timeForm g 0) ∈ sobolevSpace (timeForm c 1) ε ↔
      ∫⁻ t, ENNReal.ofReal (Real.exp (2 * ε * t) * g t ^ 2) < ⊤ ∧
        ∫⁻ t, ENNReal.ofReal (Real.exp (2 * ε * t) *
          (deriv g t ^ 2 + 4 * c t ^ 2 * g t ^ 2)) < ⊤ := by
  have h1 := isSmoothSection_timeForm hg 0
  have h2 : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have h3 := hg.continuous
  have h4 := hc.continuous
  rw [toClass_mem_sobolevSpace_iff (isSmoothSection_timeForm hc 1) h1,
    normSq_toClass (aestronglyMeasurable_of_isSmoothSection h1), gradientNormSq_eq_lintegral,
    ← lintegral_cylinderMeasure_fst_lt_top_iff (by fun_prop),
    ← lintegral_cylinderMeasure_fst_lt_top_iff (by fun_prop)]
  refine and_congr (iff_of_eq (congrArg (· < ⊤) (lintegral_congr_ae ?_)))
    (iff_of_eq (congrArg (· < ⊤) (lintegral_congr_ae ?_)))
  · exact SobolevData.ae_norm_eq_one.mono fun p hp => by
      dsimp only
      rw [lengthSq_timeForm g 0 p.1 hp]
  · exact SobolevData.ae_norm_eq_one.mono fun p hp => by
      dsimp only
      rw [sum_lengthSq_covariant_timeForm (hg.differentiable (by simp) p.1) c hp]

/-- A function that is bounded below on a half-line has an infinite integral. -/
theorem lintegral_eq_top_of_le {f : ℝ → ℝ} {c : ℝ} (hc : 0 < c) {s : Set ℝ}
    (hs : s = Set.Iic 0 ∨ s = Set.Ici 0) (h : ∀ t ∈ s, c ≤ f t) :
    ∫⁻ t, ENNReal.ofReal (f t) = ⊤ := by
  have hm : MeasurableSet s := by
    rcases hs with rfl | rfl
    exacts [measurableSet_Iic, measurableSet_Ici]
  have hv : volume s = ⊤ := by
    rcases hs with rfl | rfl <;> simp
  refine top_le_iff.1 (le_trans (le_of_eq ?_) ((setLIntegral_mono' hm fun t ht =>
    ENNReal.ofReal_le_ofReal (h t ht)).trans (setLIntegral_le_lintegral s _)))
  rw [setLIntegral_const, hv, ENNReal.mul_top (by simpa using hc)]

/-- The function `1 / (1 + exp t)`, which goes from `1` to `0`. -/
def fall (t : ℝ) : ℝ := (1 + Real.exp t)⁻¹

theorem contDiff_fall : ContDiff ℝ ∞ fall :=
  ContDiff.inv (by fun_prop) fun t => (add_pos one_pos (Real.exp_pos t)).ne'

theorem fall_bounds (t : ℝ) : 0 < fall t ∧ fall t ≤ 1 ∧ Real.exp t * fall t ≤ 1 ∧
    (t ≤ 0 → 1 / 2 ≤ fall t) ∧ (0 ≤ t → 1 / 2 ≤ Real.exp t * fall t) := by
  have h := Real.exp_pos t
  have h1 : (1 + Real.exp t) * fall t = 1 := mul_inv_cancel₀ (by positivity)
  have h2 : 0 < fall t := inv_pos.2 (by positivity)
  refine ⟨h2, by nlinarith, by nlinarith, fun ht => ?_, fun ht => ?_⟩
  · have := Real.exp_le_one_iff.2 ht
    nlinarith
  · have := Real.one_le_exp ht
    nlinarith

theorem sq_deriv_fall_le (t : ℝ) : deriv fall t ^ 2 ≤ fall t ^ 2 := by
  have h : deriv fall t = -(Real.exp t * fall t) * fall t := by
    have h1 := ((Real.hasDerivAt_exp t).const_add 1).inv (by positivity)
    rw [show fall = fun t => (1 + Real.exp t)⁻¹ from rfl]
    refine h1.deriv.trans ?_
    field_simp
  have h1 := fall_bounds t
  have h2 : 0 ≤ Real.exp t * fall t := mul_nonneg (Real.exp_pos t).le h1.1.le
  rw [h, mul_pow, neg_sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ h2 h1.2.2.1)

theorem exp_mul_fall_sq (ε t : ℝ) : Real.exp (2 * ε * t) * fall t ^ 2 =
    Real.exp (2 * (ε - 1) * t) * (Real.exp t * fall t) ^ 2 := by
  have h : Real.exp (2 * ε * t) = Real.exp (2 * (ε - 1) * t) * Real.exp t ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [h]
  ring

theorem lintegral_fall_lt_top_iff (ε : ℝ) :
    ∫⁻ t, ENNReal.ofReal (Real.exp (2 * ε * t) * fall t ^ 2) < ⊤ ↔ 0 < ε ∧ ε < 1 := by
  refine ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · by_contra h1
    refine h.ne (lintegral_eq_top_of_le (c := 1 / 4) (by norm_num) (.inl rfl) fun t ht => ?_)
    have h2 := Real.one_le_exp (x := 2 * ε * t)
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) ht)
    have h3 := (fall_bounds t).2.2.2.1 ht
    nlinarith
  · by_contra h1
    refine h.ne (lintegral_eq_top_of_le (c := 1 / 4) (by norm_num) (.inr rfl) fun t ht => ?_)
    have h2 := Real.one_le_exp (x := 2 * (ε - 1) * t) (mul_nonneg (by linarith) ht)
    have h3 := (fall_bounds t).2.2.2.2 ht
    rw [exp_mul_fall_sq]
    nlinarith
  · rw [← lintegral_add_compl _ (measurableSet_Iic (a := (0 : ℝ))), Set.compl_Iic]
    refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
    · refine (lintegral_mono fun t => ?_).trans_lt
        (integrableOn_exp_mul_Iic (a := 2 * ε) (by linarith) 0).2
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
      have h1 := fall_bounds t
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.exp_pos _).le
        (pow_le_one₀ h1.1.le h1.2.1))
    · refine (lintegral_mono fun t => ?_).trans_lt
        (integrableOn_exp_mul_Ioi (a := 2 * (ε - 1)) (by linarith) 0).2
      rw [Real.enorm_eq_ofReal (Real.exp_pos _).le, exp_mul_fall_sq]
      have h1 := fall_bounds t
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (Real.exp_pos _).le
        (pow_le_one₀ (mul_nonneg (Real.exp_pos t).le h1.1.le) h1.2.2.1))

theorem timeForm_zero (a : Fin 3) : timeForm 0 a = 0 := by
  funext t
  simp [timeForm, restrict, Prod.ext_iff, funext_iff]

/-- The weights: `i dt / (1 + exp t)`, constant at `-∞` and of order `exp(-t)` at `∞`, lies in the
Sobolev space of the weight `ε` exactly when `0 < ε < 1`. -/
theorem fall_mem_sobolevSpace_iff (ε : ℝ) :
    toClass (timeForm fall 0) ∈ sobolevSpace 0 ε ↔ 0 < ε ∧ ε < 1 := by
  rw [← timeForm_zero 1, toClass_timeForm_mem_sobolevSpace_iff (c := 0) contDiff_fall
    contDiff_const, lintegral_fall_lt_top_iff]
  refine and_iff_left_of_imp fun h => (lintegral_mono fun t => ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)).trans_lt
      ((lintegral_fall_lt_top_iff ε).2 h)
  simpa using sq_deriv_fall_le t

/-- The connection matters: the same 1-form lies in no Sobolev space of the connection
`exp(t) j dt`, since its covariant derivative does not tend to zero. -/
theorem fall_notMem_sobolevSpace (ε : ℝ) :
    toClass (timeForm fall 0) ∉ sobolevSpace (timeForm Real.exp 1) ε := fun h => by
  rw [toClass_timeForm_mem_sobolevSpace_iff contDiff_fall Real.contDiff_exp,
    lintegral_fall_lt_top_iff] at h
  refine h.2.ne (lintegral_eq_top_of_le one_pos (.inr rfl) fun t ht => ?_)
  have h1 := Real.one_le_exp (x := 2 * ε * t) (mul_nonneg (by linarith [h.1.1]) ht)
  have h2 := (fall_bounds t).2.2.2.2 ht
  have h3 : 4 * Real.exp t ^ 2 * fall t ^ 2 = 4 * (Real.exp t * fall t) ^ 2 := by ring
  have h4 : 1 ≤ deriv fall t ^ 2 + 4 * Real.exp t ^ 2 * fall t ^ 2 := by
    rw [h3]
    nlinarith [sq_nonneg (deriv fall t)]
  exact one_le_mul_of_one_le_of_one_le h1 h4

/-- The function `1` on the times from `0` to `1`, and `0` elsewhere. -/
def jump : ℝ → ℝ := (Set.Ioc 0 1).indicator 1

/-- The total area of the sphere. -/
def area : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val).real Set.univ

theorem area_pos : 0 < area := by
  have h : (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere.map Subtype.val Set.univ =
      (volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere Set.univ := by
    rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ, Set.preimage_univ]
  refine ENNReal.toReal_pos ?_ ?_
  · rw [h, Measure.toSphere_apply_univ]
    simp [(measure_ball_pos _ _ one_pos).ne']
  · rw [h]
    exact measure_ne_top _ _

theorem integral_cylinderMeasure_fst (f : ℝ → ℝ) :
    ∫ p, f p.1 ∂cylinderMeasure = area * ∫ t, f t :=
  integral_fun_fst f

theorem valueAt_timeForm (g : ℝ → ℝ) (a : Fin 3) :
    valueAt (timeForm g a) =ᵐ[cylinderMeasure] fun p => (g p.1 • imUnit a, 0) := by
  refine SobolevData.ae_norm_eq_one.mono fun p hp => Prod.ext ?_ (funext fun b => ?_)
  · exact (formComponent_timeForm g a 0 p.1 hp).trans (if_pos rfl)
  · exact (formComponent_timeForm g a b.succ p.1 hp).trans (if_neg (Fin.succ_ne_zero b))

theorem aestronglyMeasurable_timeForm {g : ℝ → ℝ} (hg : Measurable g) (a : Fin 3) :
    AEStronglyMeasurable (valueAt (timeForm g a)) cylinderMeasure := by
  have hc : Continuous fun r : ℝ => (r • imUnit a, (0 : Fin 3 → ℍ[ℝ])) := by fun_prop
  exact (hc.comp_stronglyMeasurable (hg.comp measurable_fst).stronglyMeasurable
    ).aestronglyMeasurable.congr (valueAt_timeForm g a).symm

/-- Over the cylinder on the sphere the section `g(t) i dt` is square integrable for the weight `ε`
and a pointwise norm `N` when the square of its norm, times the density of the volume, is `c g²`. -/
theorem toClass_timeForm_mem_squareIntegrable_iff {d k₁ k₂ k₃ k₄ k₅}
    {N : PairPath → ℝ → ℍ[ℝ] → ℝ}
    {g c : ℝ → ℝ} (hg : Measurable g) (hc : Measurable c) (ε : ℝ)
    (hN : ∀ u : PairPath, ∀ t x, (u t).1 x = g t • imUnit 0 → (∀ a, (u t).2 a x = 0) →
      SobolevData.density ⟨fun _ => sphere 0 1, d, k₁, k₂, k₃, k₄, k₅⟩ t x * N u t x ^ 2 =
        c t * g t ^ 2) :
    toClass (timeForm g 0) ∈
        SobolevData.squareIntegrable ⟨fun _ => sphere 0 1, d, k₁, k₂, k₃, k₄, k₅⟩ N ε ↔
      ∫⁻ t, ENNReal.ofReal (Real.exp (2 * ε * t) * (c t * g t ^ 2)) < ⊤ := by
  have h1 : toClass (timeForm g 0) =ᵐ[cylinderMeasure] fun p => (g p.1 • imUnit 0, 0) :=
    (coeFn_toClass (aestronglyMeasurable_timeForm hg 0)).trans (valueAt_timeForm g 0)
  rw [← lintegral_cylinderMeasure_fst_lt_top_iff (by fun_prop)]
  refine (and_iff_right ?_).trans (iff_of_eq (congrArg (· < ⊤) (lintegral_congr_ae ?_)))
  · filter_upwards [h1, SobolevData.ae_norm_eq_one] with p h2 h3
    rw [h2]
    exact ⟨by simp [re_imUnit], fun a => rfl, fun h => (h (mem_sphere_zero_iff_norm.2 h3)).elim⟩
  · filter_upwards [h1] with p h2
    have h3 := valueAt_ofClass (toClass (timeForm g 0)) p
    rw [h2] at h3
    have h5 := congrArg Prod.fst h3
    have h6 := congrFun (congrArg Prod.snd h3)
    have h4 := hN (ofClass (toClass (timeForm g 0))) p.1 (toQuaternion p.2) h5 h6
    rw [mul_assoc]
    exact congrArg (fun r => ENNReal.ofReal (Real.exp (2 * ε * p.1) * r)) h4

theorem jump_mem_squareIntegrable (ε : ℝ) :
    toClass (timeForm jump 0) ∈ roundCylinder.squareIntegrable roundCylinder.norm ε := by
  have hj : Measurable jump := measurable_one.indicator measurableSet_Ioc
  have h1 : toClass (timeForm jump 0) =ᵐ[cylinderMeasure] fun p => (jump p.1 • imUnit 0, 0) :=
    (coeFn_toClass (aestronglyMeasurable_timeForm hj 0)).trans (valueAt_timeForm jump 0)
  have h3 : Continuous fun t : ℝ => Real.exp (2 * ε * t) := by fun_prop
  have h4 : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (2 * ε * t) * jump t ^ 2) :=
    (h3.measurable.mul (hj.pow_const 2)).ennreal_ofReal
  have h5 : ∫⁻ t, ENNReal.ofReal (Real.exp (2 * ε * t) * jump t ^ 2) < ⊤ := by
    have h2 : (fun t => ENNReal.ofReal (Real.exp (2 * ε * t) * jump t ^ 2)) =
        (Set.Ioc 0 1).indicator fun t => ENNReal.ofReal (Real.exp (2 * ε * t)) := by
      funext t
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [jump, ht]
    rw [h2, lintegral_indicator measurableSet_Ioc]
    simpa [Real.enorm_eq_ofReal (Real.exp_pos _).le, HasFiniteIntegral] using
      (h3.integrableOn_Ioc (a := 0) (b := 1) (μ := volume)).2
  refine ⟨?_, ?_⟩
  · filter_upwards [h1, SobolevData.ae_norm_eq_one] with p h2 hp
    have hs : toQuaternion p.2 ∈ sphere (0 : ℍ[ℝ]) 1 := mem_sphere_zero_iff_norm.2 hp
    rw [h2]
    exact ⟨by simp [re_imUnit], fun a => rfl, fun h => (h hs).elim⟩
  · change roundCylinder.normSq roundCylinder.norm ε (toClass (timeForm jump 0)) < ⊤
    rw [normSq_toClass (aestronglyMeasurable_timeForm hj 0)]
    refine (lintegral_congr_ae ?_).trans_lt ((lintegral_cylinderMeasure_fst_lt_top_iff h4).2 h5)
    exact SobolevData.ae_norm_eq_one.mono fun p hp => by
      dsimp only
      rw [lengthSq_timeForm jump 0 p.1 hp]

/-- The weighted integral of the square of a narrow bump function is small. -/
theorem integral_narrow_le {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 4) (ε s : ℝ) :
    ∫ t, Real.exp (-(2 * ε) * t) * (wideBump h t * s) ^ 2 ≤ Real.exp |ε| * s ^ 2 * (4 * h) := by
  have hc : Continuous (wideBump h) := (contDiff_wideBump h).continuous
  have hz (t : ℝ) (ht : t ∉ Set.Icc (-(2 * h)) (2 * h)) : wideBump h t = 0 :=
    wideBump_eq_zero h0 (not_lt.1 fun h2 => ht (abs_le.1 h2.le))
  have hi : Integrable fun t => Real.exp (-(2 * ε) * t) * (wideBump h t * s) ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.intro (isCompact_Icc (a := -(2 * h)) (b := 2 * h)) fun t ht => by
        simp [hz t ht])
  have hv : ∫ t in Set.Icc (-(2 * h)) (2 * h), Real.exp |ε| * s ^ 2 =
      Real.exp |ε| * s ^ 2 * (4 * h) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    ring
  rw [← hv, ← integral_indicator measurableSet_Icc]
  refine integral_mono hi ((integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp))) fun t => ?_
  by_cases ht : t ∈ Set.Icc (-(2 * h)) (2 * h)
  · rw [Set.indicator_of_mem ht]
    have h2 : -(2 * ε) * t ≤ |ε| := by
      have h3 : |t| ≤ 1 / 2 := (abs_le.2 ht).trans (by linarith)
      have h4 := neg_abs_le (ε * t)
      rw [abs_mul] at h4
      nlinarith [abs_nonneg ε]
    have h5 := wideBump_mem h t
    dsimp only
    rw [mul_pow, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg s)
    exact (mul_le_of_le_one_right (Real.exp_pos _).le (pow_le_one₀ h5.1 h5.2)).trans
      (Real.exp_le_exp.2 h2)
  · simp [Set.indicator_of_notMem ht, hz t ht]

/-- Elements of the Sobolev space have no jumps: `i dt` on the times from `0` to `1` is square
integrable, and its derivative is zero almost everywhere, but it does not lie in the space. -/
theorem jump_notMem_sobolevSpace (ε : ℝ) :
    toClass (timeForm jump 0) ∉ sobolevSpace 0 ε := by
  intro hu
  obtain ⟨M, hM⟩ := exists_bound_of_mem_sobolevSpace
    (timeForm_zero 0 ▸ isSmoothSection_timeForm contDiff_const 0) hu
  have ha := area_pos
  obtain ⟨s, hs⟩ : ∃ s, area * s = |M| + 2 := ⟨(|M| + 2) / area, by field_simp⟩
  obtain ⟨h, h0, h1, h2⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 4 ∧
      area * (Real.exp |ε| * s ^ 2 * (4 * h)) ≤ 1 := by
    have hK : 0 ≤ area * (Real.exp |ε| * s ^ 2 * 4) := by positivity
    refine ⟨min (1 / 4) (1 / (area * (Real.exp |ε| * s ^ 2 * 4) + 1)), by positivity,
      min_le_left _ _, ?_⟩
    have h3 := min_le_right (1 / 4) (1 / (area * (Real.exp |ε| * s ^ 2 * 4) + 1))
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 : 0 < min (1 / 4) (1 / (area * (Real.exp |ε| * s ^ 2 * 4) + 1)) := by positivity
    linarith
  set c : ℝ → ℝ := fun t => wideBump h t * s with hc
  have hcs : ContDiff ℝ ∞ c := (contDiff_wideBump h).mul contDiff_const
  set g : Fin 4 → ℝ → ℝ := fun μ => if μ = 0 then c else 0 with hg
  have hgd (μ : Fin 4) (t : ℝ) : DifferentiableAt ℝ (g μ) t := by
    simp only [hg]
    split_ifs
    exacts [hcs.differentiable (by simp) t, differentiableAt_const _]
  have hψ (μ : Fin 4) : timeForm (g μ) 0 ∈ testPairs (sphere 0 1) := by
    simp only [hg]
    split_ifs
    · have h3 := cutoff_mem_testPairs (isSmoothSection_timeForm (g := fun _ => s) contDiff_const 0)
        h0
      convert h3 using 1
      funext t
      refine Prod.ext (funext fun x => ?_) (funext fun a => ?_)
      swap
      · simp [timeForm, restrict]
      · simp only [timeForm, restrict, hc, mul_smul]
        exact Set.indicator_const_smul_apply _ _ _ _
    · rw [timeForm_zero]
      exact mem_testPairs_iff.2 (Fin.cases zero_mem_testFunctions fun _ => zero_mem_testFunctions)
  have h3 := hM (fun μ => timeForm (g μ) 0) hψ
  have hj : Measurable jump := measurable_one.indicator measurableSet_Ioc
  have h4 (μ : Fin 4) : integralAgainst (covariant 0 μ (timeForm (g μ) 0))
      (ofClass (toClass (timeForm jump 0))) = if μ = 0 then -(area * s) else 0 := by
    rw [integralAgainst_congr _ (valueAt_ofClass_toClass (aestronglyMeasurable_timeForm hj 0)),
      integralAgainst_eq_sum]
    have h6 : ∫ p, ∑ ν, ⟪formComponent (covariant 0 μ (timeForm (g μ) 0)) ν p.1 (toQuaternion p.2),
        formComponent (timeForm jump 0) ν p.1 (toQuaternion p.2)⟫ ∂cylinderMeasure =
          ∫ p, (if μ = 0 then deriv c p.1 * jump p.1 else 0) ∂cylinderMeasure := by
      refine integral_congr_ae (SobolevData.ae_norm_eq_one.mono fun p hp => ?_)
      simp only [covariant_timeForm 0 (hgd μ p.1) 0 μ _ hp, formComponent_timeForm jump 0 _ p.1 hp]
      rw [Finset.sum_eq_single 0 (fun ν _ hν => by simp [hν]) (by simp)]
      have h7 : formComponent (0 : PairPath) μ p.1 (toQuaternion p.2) = 0 :=
        Fin.cases rfl (fun _ => rfl) μ
      simp only [if_pos, hg, h7, Ring.lie_def, zero_mul, mul_zero, sub_self, smul_zero, add_zero]
      split_ifs
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_imUnit]
        ring
      · simp
    rw [h6, integral_cylinderMeasure_fst (fun t => if μ = 0 then deriv c t * jump t else 0)]
    split_ifs with hμ
    · have h7 : (fun t => deriv c t * jump t) = (Set.Ioc 0 1).indicator (deriv c) := by
        funext t
        by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [jump, ht]
      rw [h7, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_deriv_eq_sub (fun t _ => hcs.differentiable (by simp) t)
          ((hcs.continuous_deriv (by simp)).intervalIntegrable _ _)]
      simp only [hc]
      rw [wideBump_eq_zero h0 (by rw [abs_one]; linarith),
        wideBump_eq_one h0 (by simpa using h0.le)]
      ring
    · simp
  have h5 (μ : Fin 4) : ∫ p, Real.exp (-(2 * ε) * p.1) *
      lengthSq (timeForm (g μ) 0) p.1 (toQuaternion p.2) ∂cylinderMeasure =
        if μ = 0 then area * ∫ t, Real.exp (-(2 * ε) * t) * c t ^ 2 else 0 := by
    rw [integral_congr_ae (SobolevData.ae_norm_eq_one.mono fun p hp => congrArg
      (Real.exp (-(2 * ε) * p.1) * ·) (lengthSq_timeForm (g μ) 0 p.1 hp)),
      integral_cylinderMeasure_fst (fun t => Real.exp (-(2 * ε) * t) * g μ t ^ 2)]
    simp only [hg]
    split_ifs <;> simp
  simp only [h4, h5, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h3
  have h6 := mul_le_mul_of_nonneg_left (integral_narrow_le h0 h1 ε s) ha.le
  simp only [hc] at h3
  linarith [le_abs_self M, abs_nonneg M]

/-- The weighted norm of a smooth section with compact support. -/
theorem normSq_toClass_of_mem {φ : PairPath} (hφ : φ ∈ testPairs (sphere 0 1)) (ε : ℝ) :
    roundCylinder.normSq roundCylinder.norm ε (toClass φ) = ENNReal.ofReal
      (∫ p, Real.exp (2 * ε * p.1) * lengthSq φ p.1 (toQuaternion p.2) ∂cylinderMeasure) := by
  rw [normSq_toClass (SobolevData.aestronglyMeasurable_of_test (S := roundCylinder)
    (testSections_roundCylinder ▸ hφ)), ofReal_integral_eq_lintegral_ofReal
      (integrable_lengthSq hφ _)]
  exact .of_forall fun p => mul_nonneg (Real.exp_pos _).le (lengthSq_nonneg _ _ _)

/-- Every covariant derivative of `g(t) i dt` is at least as long as `g'(t)`. -/
theorem sq_deriv_le_sum_lengthSq_covariant (A : PairPath) {g : ℝ → ℝ} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    deriv g t ^ 2 ≤ ∑ μ, lengthSq (covariant A μ (timeForm g 0)) t x := by
  refine le_trans ?_ (Finset.single_le_sum (fun μ _ => lengthSq_nonneg _ t x) (Finset.mem_univ 0))
  refine le_trans ?_ (Finset.single_le_sum (fun ν _ => sq_nonneg _) (Finset.mem_univ 0))
  rw [covariant_timeForm A hg 0 0 0 hx, if_pos rfl, if_pos rfl]
  have h1 := inner_lie_add_inner_lie (formComponent A 0 t x) (imUnit 0) (imUnit 0)
  rw [real_inner_comm, ← two_mul] at h1
  have h2 : ⟪deriv g t • imUnit 0 + g t • ⁅formComponent A 0 t x, imUnit 0⁆, imUnit 0⟫ =
      deriv g t := by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_imUnit, real_inner_comm, (mul_eq_zero.1 h1).resolve_left two_ne_zero]
    ring
  have h3 := abs_real_inner_le_norm
    (deriv g t • imUnit 0 + g t • ⁅formComponent A 0 t x, imUnit 0⁆) (imUnit 0)
  rw [h2, norm_imUnit, mul_one] at h3
  exact sq_le_sq' (neg_le_of_abs_le h3) (le_of_abs_le h3)

/-- The weighted integral of the square of the derivative of a narrow bump function is large. -/
theorem le_integral_deriv_narrow {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 4) (ε : ℝ) :
    Real.exp (-|ε|) * h⁻¹ ≤ ∫ t, Real.exp (2 * ε * t) * deriv (wideBump h) t ^ 2 := by
  have hs := contDiff_wideBump h
  have hc : Continuous (deriv (wideBump h)) := hs.continuous_deriv (by simp)
  have hi : Integrable fun t => Real.exp (2 * ε * t) * deriv (wideBump h) t ^ 2 :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop)
      (HasCompactSupport.mul_left ((hasCompactSupport_wideBump h0).deriv.comp_left (g := (· ^ 2))
        (by simp)))
  have hc2 : Continuous fun t => 2 * -deriv (wideBump h) t := by fun_prop
  have h2 : ∫ t in h..2 * h, (2 * -deriv (wideBump h) t - h⁻¹) = 1 := by
    rw [intervalIntegral.integral_sub (hc2.intervalIntegrable _ _)
      intervalIntegrable_const, intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
      intervalIntegral.integral_deriv_eq_sub (fun t _ => hs.differentiable (by simp) t)
        (hc.intervalIntegrable _ _), intervalIntegral.integral_const,
      wideBump_eq_zero h0 (le_abs_self _), wideBump_eq_one h0 (abs_of_pos h0).le, smul_eq_mul]
    field_simp
    ring
  have h3 : Real.exp (-|ε|) * h⁻¹ =
      ∫ t in Set.Ioc h (2 * h), Real.exp (-|ε|) * (h⁻¹ * (2 * -deriv (wideBump h) t - h⁻¹)) := by
    rw [integral_const_mul, integral_const_mul, ← intervalIntegral.integral_of_le (by linarith),
      h2, mul_one]
  rw [h3]
  refine (setIntegral_mono_on
    (((hc.neg.const_mul 2).sub continuous_const).const_mul _ |>.const_mul _ |>.integrableOn_Ioc)
    hi.integrableOn measurableSet_Ioc fun t ht => ?_).trans
      (setIntegral_le_integral hi (.of_forall fun t => by positivity))
  have h4 : h⁻¹ * (2 * -deriv (wideBump h) t - h⁻¹) ≤ deriv (wideBump h) t ^ 2 := by
    nlinarith [sq_nonneg (deriv (wideBump h) t + h⁻¹)]
  have h5 : -|ε| ≤ 2 * ε * t := by
    have h6 : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h7 := neg_abs_le (ε * t)
    rw [abs_mul] at h7
    nlinarith [abs_nonneg ε]
  exact (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h5) (sq_nonneg _))

/-- The bump functions times `i dt` are smooth sections with compact support. -/
theorem timeForm_wideBump_mem {h : ℝ} (h0 : 0 < h) :
    timeForm (wideBump h) 0 ∈ testPairs (sphere 0 1) := by
  have h1 := cutoff_mem_testPairs (isSmoothSection_timeForm (g := 1) contDiff_const 0) h0
  convert h1 using 1
  funext t
  refine Prod.ext (funext fun x => ?_) (funext fun a => by simp [timeForm, restrict])
  simp only [timeForm, restrict, Pi.one_apply, one_smul]
  exact Set.indicator_const_smul_apply _ _ _ _

/-- What fails: the zero operator is not elliptic, as it has no elliptic estimate for any smooth
connection. -/
theorem not_isElliptic_zero (A : PairPath) (ε : ℝ) :
    ¬ (IsSmoothSection (fun _ => sphere 0 1) A ∧ ∃ C : NNReal, ∀ φ ∈ roundCylinder.testSections,
      roundCylinder.gradientNormSq (fun _ _ => 1) A ε φ ≤
        (C : ℝ≥0∞) * (roundCylinder.normSq roundCylinder.norm ε (toClass φ) +
          roundCylinder.normSq roundCylinder.norm ε
            (toClass ((0 : PairPath → PairPath) φ)))) := by
  rintro ⟨hA, C, hC⟩
  have ha := area_pos
  have key (h : ℝ) (h0 : 0 < h) (h1 : h ≤ 1 / 4) :
      Real.exp (-|ε|) * h⁻¹ ≤ C * (Real.exp |ε| * (4 * h)) := by
    have hm := timeForm_wideBump_mem h0
    have hd := (contDiff_wideBump h).differentiable (by simp)
    have h2 := hC (timeForm (wideBump h) 0) (testSections_roundCylinder ▸ hm)
    have hz : roundCylinder.normSq roundCylinder.norm ε
        (toClass ((0 : PairPath → PairPath) (timeForm (wideBump h) 0))) = 0 := by
      have h5 : (0 : PairPath) ∈ testPairs (sphere 0 1) :=
        mem_testPairs_iff.2 (Fin.cases zero_mem_testFunctions fun _ => zero_mem_testFunctions)
      have h6 (ν : Fin 4) (t : ℝ) (x : ℍ[ℝ]) : formComponent (0 : PairPath) ν t x = 0 :=
        Fin.cases rfl (fun _ => rfl) ν
      refine (normSq_toClass_of_mem h5 ε).trans ?_
      simp [lengthSq, h6]
    have h3 : ∫ p, Real.exp (2 * ε * p.1) * lengthSq (timeForm (wideBump h) 0) p.1
        (toQuaternion p.2) ∂cylinderMeasure ≤ area * (Real.exp |ε| * (4 * h)) := by
      rw [integral_congr_ae (SobolevData.ae_norm_eq_one.mono fun p hp => congrArg
        (Real.exp (2 * ε * p.1) * ·) (lengthSq_timeForm (wideBump h) 0 p.1 hp)),
        integral_cylinderMeasure_fst (fun t => Real.exp (2 * ε * t) * wideBump h t ^ 2)]
      refine mul_le_mul_of_nonneg_left ?_ ha.le
      simpa using integral_narrow_le h0 h1 (-ε) 1
    have h4 : area * (Real.exp (-|ε|) * h⁻¹) ≤ ∑ μ, ∫ p, Real.exp (2 * ε * p.1) *
        lengthSq (covariant A μ (timeForm (wideBump h) 0)) p.1 (toQuaternion p.2)
          ∂cylinderMeasure := by
      have h5 (μ : Fin 4) := integrable_lengthSq (covariant_mem_testPairs hA μ hm) (2 * ε)
      refine (mul_le_mul_of_nonneg_left (le_integral_deriv_narrow h0 h1 ε) ha.le).trans ?_
      rw [← integral_cylinderMeasure_fst (fun t => Real.exp (2 * ε * t) * deriv (wideBump h) t ^ 2),
        ← integral_finsetSum .univ fun μ _ => h5 μ]
      refine integral_mono_of_nonneg (.of_forall fun p => by positivity)
        (integrable_finsetSum .univ fun μ _ => h5 μ)
        (SobolevData.ae_norm_eq_one.mono fun p hp => ?_)
      dsimp only
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (sq_deriv_le_sum_lengthSq_covariant A (hd _) hp)
        (Real.exp_pos _).le
    rw [hz, add_zero,
      gradientNormSq_eq hA hm, normSq_toClass_of_mem hm, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg
        (integral_nonneg fun p => mul_nonneg (Real.exp_pos _).le (lengthSq_nonneg _ _ _)))] at h2
    have h6 := (h4.trans h2).trans (mul_le_mul_of_nonneg_left h3 C.coe_nonneg)
    exact le_of_mul_le_mul_left (h6.trans_eq (mul_left_comm _ _ _)) ha
  have h1 : 1 ≤ Real.exp |ε| := Real.one_le_exp (abs_nonneg ε)
  have hC0 := C.coe_nonneg
  have h2 : 1 ≤ (C + 1) * Real.exp |ε| ^ 2 := one_le_mul_of_one_le_of_one_le (by linarith)
    (one_le_pow₀ h1)
  have h3 := key (4 * ((C + 1) * Real.exp |ε| ^ 2))⁻¹ (by positivity)
    ((inv_anti₀ four_pos (by linarith)).trans_eq (one_div 4).symm)
  have h4 : Real.exp (-|ε|) * (4 * ((C + 1) * Real.exp |ε| ^ 2)) = 4 * (C + 1) * Real.exp |ε| := by
    rw [Real.exp_neg]
    field_simp
  have h5 : (C : ℝ) * (Real.exp |ε| * (4 * (4 * ((C + 1) * Real.exp |ε| ^ 2))⁻¹)) ≤
      C * Real.exp |ε| := by
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.exp_pos _).le ?_) hC0
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ four_ne_zero, one_mul]
    exact inv_le_one_of_one_le₀ h2
  rw [inv_inv, h4] at h3
  nlinarith [h3.trans h5]

end SingularInstanton.SobolevSectionsTests
