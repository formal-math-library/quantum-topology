import Canon.Analysis.Complex.TopologicalRecursion.SpectralCurve
import Canon.Lemmas.ComplementaryLemmas.TopologicalRecursion.LaurentCurves
import Mathlib.Tactic.ComputeDegree

noncomputable section

open Complex Filter Topology Manifold Asymptotics RandomMatrix TopologicalRecursion
open scoped ContDiff Real

namespace RandomMatrix.SpectralCurveSanity

theorem eval_aeval_X (v : Fin 2 → ℂ) (i : Fin 2) (f : Polynomial ℂ) :
    MvPolynomial.eval v (Polynomial.aeval (MvPolynomial.X i) f) = f.eval (v i) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n c => simp [Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq]

theorem eval_eval_map_C (v : Fin 2 → ℂ) (i : Fin 2) (f : Polynomial ℂ) :
    MvPolynomial.eval v ((f.map MvPolynomial.C).eval (MvPolynomial.X i)) = f.eval (v i) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.map_add, hp, hq]
  | monomial n c => simp

/-- The two-matrix model with no saddle points, `V₁'(x) = x` and `V₂'(y) = 1/y`. -/
abbrev invModel : TwoMatrixModel where
  numer₁ := Polynomial.X
  denom₁ := 1
  numer₂ := 1
  denom₂ := Polynomial.X
  coprime₁ := isCoprime_one_right
  coprime₂ := isCoprime_one_left
  d := 0
  saddleX := Fin.elim0
  saddleY := Fin.elim0
  saddle_injective := fun i => Fin.elim0 i
  denom₁_ne := fun i => Fin.elim0 i
  denom₂_ne := fun i => Fin.elim0 i
  saddle₁ := fun i => Fin.elim0 i
  saddle₂ := fun i => Fin.elim0 i
  nondegenerate := fun i => Fin.elim0 i
  filling := Fin.elim0

theorem expectation_zero (m : TwoMatrixModel) : m.expectation (fun _ => 0) = 0 := by
  have h : m.formalIntegral (fun _ => 0) = 0 := by
    ext k
    simp [TwoMatrixModel.formalIntegral, TwoMatrixModel.integralCoeff, wickMoment]
  rw [TwoMatrixModel.expectation, h, zero_mul]

theorem connectedResolvent_eq_zero (m : TwoMatrixModel) (hm : m.d = 0) {k : ℕ} (hk : k ≠ 0)
    (x : Fin k → ℂ) : m.connectedResolvent x = 0 := by
  have hsum : ∀ (K : ℕ) (i : Fin k), ∑ j, (m.resolventBlock (x i) j K).trace = 0 := by
    intro K i
    have : IsEmpty (Fin m.d) := by rw [hm]; infer_instance
    simp
  have : NeZero k := ⟨hk⟩
  refine Finset.sum_eq_zero fun σ _ => ?_
  obtain ⟨B, hB⟩ := σ.parts_nonempty Finset.univ_nonempty.ne_empty
  obtain ⟨i, hi⟩ := σ.nonempty_of_mem_parts hB
  have hz : (fun K => ∏ i ∈ B, ∑ j, (m.resolventBlock (x i) j K).trace) = fun _ => 0 :=
    funext fun K => Finset.prod_eq_zero hi (hsum K i)
  have hfac : m.expectation (fun K => ∏ i ∈ B, ∑ j, (m.resolventBlock (x i) j K).trace) = 0 := by
    rw [hz]; exact expectation_zero m
  rw [Finset.prod_eq_zero hB hfac, mul_zero]

theorem genusExpansionCoeff_zero_right (n : ℕ → ℂ) : genusExpansionCoeff n (fun _ => 0) 0 = 0 := by
  rw [genusExpansionCoeff]
  exact (Filter.Tendsto.congr (fun N => by simp) tendsto_const_nhds).limUnder_eq

theorem parts_fin_one (σ : Finpartition (Finset.univ : Finset (Fin 1))) :
    σ.parts = {Finset.univ} := by
  ext B
  rw [Finset.mem_singleton]
  constructor
  · intro hB
    exact (σ.nonempty_of_mem_parts hB).eq_univ
  · rintro rfl
    obtain ⟨C, hC⟩ := σ.parts_nonempty Finset.univ_nonempty.ne_empty
    rwa [(σ.nonempty_of_mem_parts hC).eq_univ] at hC

/-- A function holomorphic in the chart at `p` is continuous at `p`. -/
theorem continuousAt_of_analyticAt_chart {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f : X → ℂ} {p : X} (h : AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) :
    ContinuousAt f p := by
  have h1 : ContinuousAt ((f ∘ (extChartAt 𝓘(ℂ) p).symm) ∘ extChartAt 𝓘(ℂ) p) p :=
    h.continuousAt.comp (continuousAt_extChartAt p)
  refine h1.congr ?_
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℂ)) p] with q hq
  exact congrArg f ((extChartAt 𝓘(ℂ) p).left_inv hq)

/-- A `C¹` function on `[0, 1]` has an interval-integrable derivative there. -/
theorem intervalIntegrable_deriv {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    IntervalIntegrable (deriv f) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hc : ContinuousOn (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  refine ((hc.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self).congr_fun
    (fun t ht => derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)) measurableSet_Ioo

/-- `∮ df = 0` along a `C¹` function on `[0, 1]` with `f 0 = f 1`. -/
theorem integral_deriv_eq_zero {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) (h : f 0 = f 1) :
    ∫ t in (0 : ℝ)..1, deriv f t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hf.continuousOn
    (fun t ht => ((hf.differentiableOn one_ne_zero).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)).hasDerivAt.hasDerivWithinAt) (intervalIntegrable_deriv hf), h,
    sub_self]

theorem intervalIntegrable_mul_deriv {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    IntervalIntegrable (fun t => f t * deriv f t) MeasureTheory.volume 0 1 :=
  (intervalIntegrable_deriv hf).continuousOn_mul (by
    rw [Set.uIcc_of_le zero_le_one]
    exact hf.continuousOn)

/-- `∮ f df = 0` along a `C¹` function on `[0, 1]` with `f 0 = f 1`. -/
theorem integral_mul_deriv_eq_zero {f : ℝ → ℂ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1))
    (h : f 0 = f 1) : ∫ t in (0 : ℝ)..1, f t * deriv f t = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (f := fun t => f t ^ 2 / 2)
    zero_le_one ((hf.continuousOn.pow 2).div_const 2) (fun t ht => by
      have h1 := ((hf.differentiableOn one_ne_zero).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt
      refine (((h1.pow 2).div_const 2).congr_deriv ?_).hasDerivWithinAt
      ring) (intervalIntegrable_mul_deriv hf), h, sub_self]

/-- The period integrand `y(A t) (x ∘ A)'(t)` of a continuous loop `A` avoiding the poles of `y`,
with `x ∘ A` of class `C¹`, is interval-integrable on `[0, 1]`. -/
theorem intervalIntegrable_period {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {x y : X → ℂ} {A : ℝ → X} (hA : Continuous A) (hy : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      AnalyticAt ℂ (y ∘ (extChartAt 𝓘(ℂ) (A t)).symm) (extChartAt 𝓘(ℂ) (A t) (A t)))
    (hx : ContDiffOn ℝ 1 (x ∘ A) (Set.Icc 0 1)) :
    IntervalIntegrable (fun t => y (A t) * deriv (x ∘ A) t) MeasureTheory.volume 0 1 := by
  refine (intervalIntegrable_deriv hx).continuousOn_mul fun t ht => ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact ((continuousAt_of_analyticAt_chart (hy t ht)).comp hA.continuousAt).continuousWithinAt

/-- The Gaussian model `V' = x` with `D P = T` has `E_1MM = y² - x²/4 + T`. -/
theorem eval_oneMatrixSpectralPolynomial_gaussian (T a b : ℂ) :
    MvPolynomial.eval ![a, b] (oneMatrixSpectralPolynomial Polynomial.X 1 (Polynomial.C T)) =
      b ^ 2 - a ^ 2 / 4 + T := by
  simp [oneMatrixSpectralPolynomial]
  ring

/-- For `V' = 1/x` (so `D = x`) and `P = 0`: `E_1MM = x² y² - 1/4`. -/
theorem eval_oneMatrixSpectralPolynomial_inv (a b : ℂ) :
    MvPolynomial.eval ![a, b] (oneMatrixSpectralPolynomial 1 Polynomial.X 0) =
      a ^ 2 * b ^ 2 - 1 / 4 := by
  simp [oneMatrixSpectralPolynomial]

/-- At a finite point with `D(x) ≠ 0`, `y² = V'(x)²/4 - P(x)`. -/
theorem OneMatrixSpectralCurve.y_sq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] (C : OneMatrixSpectralCurve X) (p : X)
    (hx : AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (hy : AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (hD : C.denom.eval (C.x p) ≠ 0) :
    C.y p ^ 2 = (C.numer.eval (C.x p) / C.denom.eval (C.x p)) ^ 2 / 4 -
      C.Q.eval (C.x p) / C.denom.eval (C.x p) := by
  have h := C.eval_E p hx hy
  simp only [oneMatrixSpectralPolynomial, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, eval_aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linear_combination (norm := skip) h / C.denom.eval (C.x p) ^ 2
  field_simp
  ring

/-- Degenerate case: with no zeros of `V'` (`d = 0`), `D P = 0`. -/
theorem OneMatrixSpectralCurve.Q_eq_zero_of_d_eq_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : OneMatrixSpectralCurve X) (h : C.d = 0) : C.Q = 0 := by
  have hlt := C.degree_Q_lt
  rw [h, Nat.cast_zero] at hlt
  by_contra hQ
  exact absurd (Polynomial.zero_le_degree_iff.2 hQ) (not_le.2 hlt)

/-- Since `D ≠ 0`, `E_1MM = 0` has a point, so the surface is nonempty (`V' = 1/0` on the empty
surface is excluded). -/
theorem OneMatrixSpectralCurve.nonempty {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X] (C : OneMatrixSpectralCurve X) :
    Nonempty X := by
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset C.denom.roots.toFinset
  have hD : C.denom.eval a ≠ 0 := fun h =>
    ha (Multiset.mem_toFinset.2 ((Polynomial.mem_roots C.denom_ne_zero).2 h))
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z ^ 2 = C.numer.eval a ^ 2 / 4 - C.denom.eval a * C.Q.eval a :=
    ⟨_, cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨p, -⟩ := C.exists_eq a (z / C.denom.eval a) (by
    simp only [oneMatrixSpectralPolynomial, map_add, map_sub, map_mul, map_pow,
      MvPolynomial.eval_C, MvPolynomial.eval_X, eval_aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [div_pow, hz]
    field_simp
    ring)
  exact ⟨p⟩

/-- The function `t ↦ a + r e^{-2πit}` is smooth. -/
theorem contDiff_circle (a : ℂ) (r : ℝ) :
    ContDiff ℝ 1 fun t : ℝ => a + r * exp (-(2 * π * I * t)) :=
  contDiff_const.add (contDiff_const.mul (contDiff_const.mul ofRealCLM.contDiff).neg.cexp)

/-- The function `x` is smooth along `A_i`. -/
theorem OneMatrixSpectralCurve.contDiffOn_x_cycle {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : OneMatrixSpectralCurve X) (i : Fin C.d) :
    ContDiffOn ℝ 1 (C.x ∘ C.cycle i) (Set.Icc 0 1) :=
  (contDiff_circle _ _).contDiffOn.congr (C.x_cycle i)

/-- `∮_{A_i} dx = 0`: each `A_i` is a closed loop along which `x` is `C¹`. -/
theorem OneMatrixSpectralCurve.integral_deriv_x_cycle {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : OneMatrixSpectralCurve X) (i : Fin C.d) :
    ∫ t in (0 : ℝ)..1, deriv (C.x ∘ C.cycle i) t = 0 :=
  integral_deriv_eq_zero (OneMatrixSpectralCurve.contDiffOn_x_cycle C i) (by simp [C.cycle_zero i])

/-- The period `∮_{A_i} y dx` is a genuine integral: its integrand is interval-integrable. -/
theorem OneMatrixSpectralCurve.intervalIntegrable_period {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : OneMatrixSpectralCurve X) (i : Fin C.d) :
    IntervalIntegrable (fun t => C.y (C.cycle i t) * deriv (C.x ∘ C.cycle i) t)
      MeasureTheory.volume 0 1 :=
  SpectralCurveSanity.intervalIntegrable_period (C.continuous_cycle i) (C.analyticAt_y_cycle i)
    (OneMatrixSpectralCurve.contDiffOn_x_cycle C i)

/-- The zeros of `V'` are distinct. -/
theorem OneMatrixSpectralCurve.saddle_injective {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : OneMatrixSpectralCurve X) : Function.Injective C.saddle := fun i j h => by
  by_contra hij
  have h1 := C.radius_add_lt i j hij
  rw [h, sub_self, norm_zero] at h1
  exact (add_pos (C.radius_pos i) (C.radius_pos j)).not_gt h1

/-- The filling fraction determines the curve of the Gaussian model `V' = x`: it is
`y² = x²/4 - ε`. -/
theorem OneMatrixSpectralCurve.Q_eq_C_filling {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : OneMatrixSpectralCurve X) (hn : C.numer = Polynomial.X) (hD : C.denom = 1)
    (i : Fin C.d) : C.Q = Polynomial.C (C.filling i) := by
  have h0 : ∀ j, C.saddle j = 0 := fun j => by
    have h := congrArg (Polynomial.eval (C.saddle j)) C.numer_eq
    rwa [hn, Polynomial.eval_X, Polynomial.eval_prod, Finset.prod_eq_zero (Finset.mem_univ j)
      (by rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self])] at h
  have h1 : C.d ≤ 1 := Fin.subsingleton_iff_le_one.1
    ⟨fun j k => OneMatrixSpectralCurve.saddle_injective C ((h0 j).trans (h0 k).symm)⟩
  have hQ : C.Q = Polynomial.C (C.Q.coeff 0) := Polynomial.eq_C_of_degree_le_zero
    (Nat.WithBot.lt_one_iff_le_zero.1 (C.degree_Q_lt.trans_le (by exact_mod_cast h1)))
  have h2 := ComplementaryLemmas.CircleLoops.integral_eq (q := C.Q.coeff 0) (x := C.x ∘ C.cycle i)
    (y := C.y ∘ C.cycle i) (C.radius_pos i)
    (fun t ht => by rw [Function.comp_apply, C.x_cycle i t ht, h0, zero_add])
    (fun t ht => by
      have h := OneMatrixSpectralCurve.y_sq C (C.cycle i t) (C.analyticAt_x_cycle i t ht)
        (C.analyticAt_y_cycle i t ht) (by simp [hD])
      rw [hQ, hn, hD] at h
      simpa using h)
    fun t ht => by
      have h := C.norm_y_cycle_lt i t ht
      rwa [hn, hD, Polynomial.eval_X, Polynomial.eval_one, div_one] at h
  rw [hQ, ← C.period_cycle i, ← h2]
  rfl

/-- For `V₁' = x`, `V₂' = 1/y`, `P = 0`: `E_2MM = (x - y)(1 - xy) + T y`. -/
theorem eval_classicalSpectralPolynomial_inv (T a b : ℂ) :
    MvPolynomial.eval ![a, b] (invModel.classicalSpectralPolynomial 0 T) =
      (a - b) * (1 - b * a) + T * b := by
  simp [TwoMatrixModel.classicalSpectralPolynomial]

/-- The filling fractions add up to `T` (`Σ_I ε_I = T`, Eq. (10-26)) when `n ≠ 0`. -/
theorem ClassicalSpectralCurve.sum_period {m : TwoMatrixModel} {T : ℂ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : m.ClassicalSpectralCurve T X) (h : m.size ≠ 0) :
    ∑ i, (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, C.y (C.cycle i t) * deriv (C.x ∘ C.cycle i) t = T := by
  simp only [C.period_cycle]
  have h' : (m.size : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h
  have hs : (m.size : ℂ) = ∑ i, (m.filling i : ℂ) := by simp [TwoMatrixModel.size]
  rw [← Finset.sum_div, ← Finset.mul_sum, ← hs, mul_div_assoc, div_self h', mul_one]

/-- Degenerate case: at `T = 0`, or with no eigenvalues (`n = 0`), every period
`(2πi)⁻¹ ∮_{A_I} y dx` is `0`. -/
theorem ClassicalSpectralCurve.period_eq_zero {m : TwoMatrixModel} {T : ℂ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : m.ClassicalSpectralCurve T X) (h : T = 0 ∨ m.size = 0) (i : Fin m.d) :
    (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, C.y (C.cycle i t) * deriv (C.x ∘ C.cycle i) t = 0 := by
  rw [C.period_cycle i]
  rcases h with h | h <;> simp [h]

/-- The function `x` is smooth along `A_I`. -/
theorem ClassicalSpectralCurve.contDiffOn_x_cycle {m : TwoMatrixModel} {T : ℂ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : m.ClassicalSpectralCurve T X) (i : Fin m.d) :
    ContDiffOn ℝ 1 (C.x ∘ C.cycle i) (Set.Icc 0 1) :=
  (contDiff_circle _ _).contDiffOn.congr (C.x_cycle i)

/-- `∮_{A_I} dx = 0`: each `A_I` is a closed loop along which `x` is `C¹`. -/
theorem ClassicalSpectralCurve.integral_deriv_x_cycle {m : TwoMatrixModel} {T : ℂ} {X : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : m.ClassicalSpectralCurve T X) (i : Fin m.d) :
    ∫ t in (0 : ℝ)..1, deriv (C.x ∘ C.cycle i) t = 0 :=
  integral_deriv_eq_zero (ClassicalSpectralCurve.contDiffOn_x_cycle C i) (by simp [C.cycle_zero i])

/-- The period `∮_{A_I} y dx` is a genuine integral: its integrand is interval-integrable. -/
theorem ClassicalSpectralCurve.intervalIntegrable_period {m : TwoMatrixModel} {T : ℂ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
    [CompactSpace X] (C : m.ClassicalSpectralCurve T X) (i : Fin m.d) :
    IntervalIntegrable (fun t => C.y (C.cycle i t) * deriv (C.x ∘ C.cycle i) t)
      MeasureTheory.volume 0 1 :=
  SpectralCurveSanity.intervalIntegrable_period (C.continuous_cycle i) (C.analyticAt_y_cycle i)
    (ClassicalSpectralCurve.contDiffOn_x_cycle C i)

/-- The one-point cumulant is the expectation: `⟨Tr 1/(x - M₁)⟩_c = ⟨Tr 1/(x - M₁)⟩`. -/
theorem connectedResolvent_one (m : TwoMatrixModel) (x : Fin 1 → ℂ) :
    m.connectedResolvent x = m.expectation fun K => ∑ j, (m.resolventBlock (x 0) j K).trace := by
  have : Subsingleton (Finpartition (Finset.univ : Finset (Fin 1))) :=
    ⟨fun σ τ => Finpartition.ext (by rw [parts_fin_one, parts_fin_one])⟩
  rw [TwoMatrixModel.connectedResolvent,
    Fintype.sum_subsingleton _ (Finpartition.indiscrete Finset.univ_nonempty.ne_empty),
    parts_fin_one]
  simp

/-- With no eigenvalues, `W_2^{(0)}` at `T⁰` is the Bergman kernel of the `x`-sphere,
`1/(x₁ - x₂)²`. -/
theorem coeff_zero_resolventCorrelator_two_zero (x : Fin 2 → ℂ) :
    PowerSeries.coeff 0 (invModel.resolventCorrelator 2 0 x) = ((x 0 - x 1) ^ 2)⁻¹ := by
  have h0 : ∀ N, (invModel.scaleFilling N).connectedResolvent x = 0 :=
    fun N => connectedResolvent_eq_zero _ rfl two_ne_zero x
  simp [TwoMatrixModel.resolventCorrelator, h0, genusExpansionCoeff_zero_right]

/-- `x = z³ + 1`, `y = z² + 2` has a `2/3` (cusp) singularity at `0`. -/
theorem hasRationalSingularity_cusp :
    HasRationalSingularity (fun z : ℂ => z ^ 3 + 1) (fun z => z ^ 2 + 2) 0 2 3 := by
  have h3 : analyticOrderAt (fun z : ℂ => z ^ 3) 0 = (3 : ℕ) :=
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z ^ 3) 0).analyticOrderAt_eq_natCast.2
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, by simp⟩
  have h2 : analyticOrderAt (fun z : ℂ => z ^ 2) 0 = (2 : ℕ) :=
    (by fun_prop : AnalyticAt ℂ (fun z : ℂ => z ^ 2) 0).analyticOrderAt_eq_natCast.2
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, by simp⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, id]
    fun_prop
  · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
      Function.comp_id, id]
    fun_prop
  · simpa [chartAt_self_eq, OpenPartialHomeomorph.refl_apply] using h3
  · simpa [chartAt_self_eq, OpenPartialHomeomorph.refl_apply] using h2

/-- Degenerate case: no point is a `p/0` rational singularity (a pole of `x` is not one). -/
theorem not_hasRationalSingularity_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    (x y : X → ℂ) (a : X) (p : ℕ) : ¬ HasRationalSingularity x y a p 0 := by
  rintro ⟨hx, -, hq, -⟩
  rw [Nat.cast_zero, analyticOrderAt_eq_zero] at hq
  rcases hq with hq | hq
  · exact hq (hx.sub analyticAt_const)
  · exact hq (by simp)

/-- The cusp `(z³ + 1, z² + 2)` is a `2/3` singular point. -/
theorem isPQSingularity_cusp :
    IsPQSingularity (fun z : ℂ => z ^ 3 + 1) (fun z => z ^ 2 + 2) 0 2 3 :=
  ⟨le_rfl, by norm_num, hasRationalSingularity_cusp⟩

/-- Non-instance: the regular branch point `x = z²`, `y = z` is not a `p/q` singular point. -/
theorem not_isPQSingularity_regular (p q : ℕ) :
    ¬ IsPQSingularity (fun z : ℂ => z ^ 2) (fun z => z) 0 p q := by
  rintro ⟨hp, -, -, -, -, hy⟩
  have hy' : analyticOrderAt (fun z : ℂ => z) 0 = p := by
    simpa [chartAt_self_eq, OpenPartialHomeomorph.refl_apply] using hy
  have h1 : analyticOrderAt (fun z : ℂ => z) 0 = (1 : ℕ) :=
    analyticAt_id.analyticOrderAt_eq_natCast.2 ⟨fun _ => 1, analyticAt_const, one_ne_zero, by simp⟩
  rw [h1] at hy'
  have : p = 1 := by exact_mod_cast hy'.symm
  omega

/-- `x = z² + t²`, `y = z³ - 3t²z` resolves the `3/2` singularity at `0` with `ν = 1`,
`Q = ζ² + 1` and `P = ζ³ - 3ζ`. -/
theorem isPQResolution_pureGravity :
    IsPQResolution (fun z t => z ^ 2 + (t : ℂ) ^ 2) (fun z t => z ^ 3 - 3 * (t : ℂ) ^ 2 * z)
      0 0 3 2 1
      (Polynomial.X ^ 2 + 1) (Polynomial.X ^ 3 - 3 * Polynomial.X) := by
  refine ⟨one_pos, by compute_degree!, by compute_degree!, fun ζ => ⟨?_, ?_⟩⟩ <;>
  · refine (isLittleO_zero _ _).congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
    simp only [Real.rpow_one, mul_one, Nat.cast_ofNat, Real.rpow_ofNat]
    simp
    ring

/-- Non-instance: `x = t z²`, `y = z³` is `x = t³ ζ²`, `y = t³ ζ³` exactly at `z = ζ t`, but
`Q = ζ²` does not have degree `q = 3`, so this is not a resolution of a `3/3` singularity. -/
theorem not_isPQResolution_degree :
    ¬ IsPQResolution (fun z t => (t : ℂ) * z ^ 2) (fun z _ => z ^ 3) 0 0 3 3 1
      (Polynomial.X ^ 2) (Polynomial.X ^ 3) := by
  rintro ⟨-, hQ, -⟩
  rw [Polynomial.degree_X_pow] at hQ
  exact absurd hQ (by decide)

/-- For `Q = ζ` the singular curve is the graph `η = P(ξ)`: `E_sing(ξ, η) = P(ξ) - η`. -/
theorem eval_singularSpectralCurve_X (P : Polynomial ℂ) (a b : ℂ) :
    MvPolynomial.eval ![a, b] (singularSpectralCurve Polynomial.X P) = P.eval a - b := by
  rw [singularSpectralCurve, Polynomial.map_X, Polynomial.natDegree_X,
    Polynomial.resultant_X_sub_C_left _ _ _
      (by rw [Polynomial.natDegree_sub_C]; exact Polynomial.natDegree_map_le)]
  simp [eval_eval_map_C]

/-- The `1/2` (Airy) resolution `ξ = ζ²`, `η = ζ` gives the Airy curve `η² = ξ`. -/
theorem eval_singularSpectralCurve_airy (a b : ℂ) :
    MvPolynomial.eval ![a, b] (singularSpectralCurve (Polynomial.X ^ 2) Polynomial.X) =
      b ^ 2 - a := by
  rw [singularSpectralCurve, Polynomial.map_pow, Polynomial.map_X, Polynomial.natDegree_X,
    Polynomial.natDegree_X_pow,
    Polynomial.resultant_X_sub_C_right _ _ _ (by rw [Polynomial.natDegree_sub_C]; simp)]
  simp

end RandomMatrix.SpectralCurveSanity

namespace RandomMatrix.SpectralCurveSanity.PrepWitness

open ComplementaryLemmas Canon.Models.RiemannSphereOnePoint LaurentCurves

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- A loop over the circle of radius `3` in the plane of `x = z + 1 / z`. -/
def loop : ℝ → ℂ :=
  (exists_loop (r := 3) (by norm_num)).choose

theorem loop_spec : Continuous loop ∧ loop 0 = loop 1 ∧ (∀ t, 1 < ‖loop t‖) ∧
    (∀ t, loop t + (loop t)⁻¹ = (3 : ℝ) * exp (-(2 * π * I * t))) ∧
      ∀ c d : ℂ, (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, (c * loop t + d * (loop t)⁻¹) *
        deriv (fun t => loop t + (loop t)⁻¹) t = c - d :=
  (exists_loop (r := 3) (by norm_num)).choose_spec

theorem loop_ne_zero (t : ℝ) : loop t ≠ 0 :=
  norm_pos_iff.1 (zero_lt_one.trans (loop_spec.2.2.1 t))

theorem norm_inv_loop_lt (t : ℝ) : ‖(loop t)⁻¹‖ < ‖loop t‖ := by
  rw [norm_inv]
  exact (inv_lt_one_of_one_lt₀ (loop_spec.2.2.1 t)).trans (loop_spec.2.2.1 t)

/-- The integral of `y dx` along the loop, for `x = z + 1 / z` and `y = c z + d / z`. -/
theorem period_loop (c d : ℂ) : (2 * π * I)⁻¹ * ∫ t in (0 : ℝ)..1, laurent c d (loop t : ℂ) *
    deriv (laurent 1 1 ∘ fun t => ((loop t : ℂ) : OnePoint ℂ)) t = c - d := by
  have h : (laurent 1 1 ∘ fun t => ((loop t : ℂ) : OnePoint ℂ)) =
      fun t => loop t + (loop t)⁻¹ := by
    funext t
    simp
  rw [h]
  exact loop_spec.2.2.2.2 c d

theorem ratTaylorCoeff_one_zero' (p : Polynomial ℂ) (j : ℕ) :
    ratTaylorCoeff p 1 0 j = p.coeff j := by
  simp [ratTaylorCoeff, Polynomial.coe_one, Polynomial.coeff_coe]

/-- The Gaussian two-matrix model `V₁ = x²`, `V₂ = y²/2` (so `V₁' = 2x`, `V₂' = y`), expanded
around its single saddle point `(0, 0)` (`V₁''V₂'' = 2 ≠ 1`), with `n₁ = n = 1`. -/
def gaussianTwo : TwoMatrixModel where
  numer₁ := Polynomial.C 2 * Polynomial.X
  denom₁ := 1
  numer₂ := Polynomial.X
  denom₂ := 1
  coprime₁ := isCoprime_one_right
  coprime₂ := isCoprime_one_right
  d := 1
  saddleX := fun _ => 0
  saddleY := fun _ => 0
  saddle_injective := fun i j _ => Fin.ext (by omega)
  denom₁_ne := fun _ => by simp
  denom₂_ne := fun _ => by simp
  saddle₁ := fun _ => by simp
  saddle₂ := fun _ => by simp
  nondegenerate := fun _ => by
    rw [ratTaylorCoeff_one_zero', ratTaylorCoeff_one_zero']
    norm_num [Polynomial.coeff_C_mul_X]
  filling := fun _ => 1

theorem size_gaussianTwo : gaussianTwo.size = 1 := by
  show ∑ _i : Fin 1, (1 : ℕ) = 1
  simp

theorem filling_gaussianTwo (i : Fin gaussianTwo.d) : gaussianTwo.filling i = 1 := rfl

theorem eq_zero_of_mem_support_C {c : ℂ} {s : Fin 2 →₀ ℕ} (hs : s ∈ (MvPolynomial.C c).support) :
    s = 0 := by
  by_contra h
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, if_neg (Ne.symm h)] at hs
  exact hs rfl

/-- `E_2MM` with a constant `D₁ D₂ P = c`: `(2x - y)(y - x) - c + T`. -/
theorem eval_gaussianTwo (c T a b : ℂ) :
    MvPolynomial.eval ![a, b] (gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C c) T) =
      (2 * a - b) * (b - a) - c + T := by
  simp only [TwoMatrixModel.classicalSpectralPolynomial, gaussianTwo, map_sub, map_mul, map_add,
    MvPolynomial.eval_C, MvPolynomial.eval_X, eval_aeval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one]
  ring

theorem eval_pderiv_gaussianTwo (c T a b : ℂ) :
    MvPolynomial.eval ![a, b] (MvPolynomial.pderiv 1
      (gaussianTwo.classicalSpectralPolynomial (MvPolynomial.C c) T)) = 3 * a - 2 * b := by
  simp [TwoMatrixModel.classicalSpectralPolynomial, gaussianTwo, Derivation.leibniz,
    MvPolynomial.pderiv_X, MvPolynomial.algebraMap_eq]
  ring

end RandomMatrix.SpectralCurveSanity.PrepWitness

namespace RandomMatrix

open ComplementaryLemmas Canon.Models.RiemannSphereOnePoint LaurentCurves SpectralCurveSanity.PrepWitness

attribute [local instance] sphereChartedSpace sphere_isManifold

/-- The classical spectral curve of the Gaussian one-matrix model `V' = x` with the filling fraction
`ε₁ = 1`: the conic `y² = x²/4 - 1` with `x = z + 1/z` and `y = (z - 1/z)/2`. The cycle lies over
the circle of radius `3`.
Catalogue: qt-def-classical-spectral-curve. -/
def gaussianOneMatrixCurve_prepWitness : OneMatrixSpectralCurve (OnePoint ℂ) where
  numer := Polynomial.X
  denom := 1
  denom_ne_zero := one_ne_zero
  d := 1
  saddle := fun _ => 0
  numer_eq := by simp
  filling := fun _ => 1
  Q := Polynomial.C 1
  degree_Q_lt := by simp
  x := laurent 1 1
  y := laurent (1 / 2) (-(1 / 2))
  meromorphicAt_x := meromorphicAt_laurent _ _
  meromorphicAt_y := meromorphicAt_laurent _ _
  eval_E := fun p hx _ => by
    obtain ⟨z, hz, rfl⟩ := exists_eq_coe one_ne_zero one_ne_zero hx
    rw [SpectralCurveSanity.eval_oneMatrixSpectralPolynomial_gaussian, laurent_coe, laurent_coe]
    field_simp
    ring
  exists_eq := fun a b hab => by
    rw [SpectralCurveSanity.eval_oneMatrixSpectralPolynomial_gaussian] at hab
    have hinv : (a / 2 + b) * (a / 2 - b) = 1 := by linear_combination -hab
    have hz : a / 2 + b ≠ 0 := left_ne_zero_of_mul_eq_one hinv
    refine ⟨(a / 2 + b : ℂ), analyticAt_laurent _ _ hz, analyticAt_laurent _ _ hz, ?_, ?_⟩ <;>
    · rw [laurent_coe, inv_eq_of_mul_eq_one_right hinv]
      ring
  exists_finite_injOn := injOn_laurent (by norm_num)
  radius := fun _ => 3
  radius_pos := fun _ => by norm_num
  radius_add_lt := fun i j h => (h (Subsingleton.elim i j)).elim
  denom_eval_ne_zero := fun _ _ _ => by simp
  cycle := fun _ t => (loop t : ℂ)
  continuous_cycle := fun _ => OnePoint.continuous_coe.comp loop_spec.1
  cycle_zero := fun _ => congrArg _ loop_spec.2.1
  analyticAt_x_cycle := fun _ t _ => analyticAt_laurent _ _ (loop_ne_zero t)
  analyticAt_y_cycle := fun _ t _ => analyticAt_laurent _ _ (loop_ne_zero t)
  x_cycle := fun _ t _ => by
    rw [laurent_coe, one_mul, one_mul, zero_add]
    exact loop_spec.2.2.2.1 t
  norm_y_cycle_lt := fun _ t _ => by
    rw [Polynomial.eval_X, Polynomial.eval_one, laurent_coe, laurent_coe]
    convert norm_inv_loop_lt t using 1
    · rw [← norm_neg]
      congr 1
      ring
    · congr 1
      ring
  period_cycle := fun _ => by
    rw [period_loop]
    norm_num

/-- The classical spectral curve of the Gaussian two-matrix model `V₁' = 2x`, `V₂' = y` at `T = 1`:
the conic `(2x - y)(y - x) = 1` with `x = z + 1/z` and `y = 2z + 1/z`. The cycle lies over the
circle of radius `3`.
Catalogue: qt-def-classical-spectral-curve-two-matrix-model. -/
def gaussianTwoMatrixCurve_prepWitness : gaussianTwo.ClassicalSpectralCurve 1 (OnePoint ℂ) where
  exists_saddle_eq := fun a b _ _ h1 h2 => by
    simp only [gaussianTwo, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, div_one] at h1 h2
    have ha : 0 = a := by linear_combination -h1 - h2
    have hb : 0 = b := by linear_combination -h1 - 2 * h2
    exact ⟨⟨0, zero_lt_one⟩, ha, hb⟩
  R := MvPolynomial.C 2
  lt_of_mem_support_zero := fun s hs => by
    rw [eq_zero_of_mem_support_C hs]
    simp [gaussianTwo]
  lt_of_mem_support_one := fun s hs => by
    rw [eq_zero_of_mem_support_C hs]
    simp [gaussianTwo]
  x := laurent 1 1
  y := laurent 2 1
  meromorphicAt_x := meromorphicAt_laurent _ _
  meromorphicAt_y := meromorphicAt_laurent _ _
  eval_E := fun p hx _ => by
    obtain ⟨z, hz, rfl⟩ := exists_eq_coe one_ne_zero one_ne_zero hx
    rw [eval_gaussianTwo, laurent_coe, laurent_coe]
    field_simp
    ring
  exists_eq := fun a b hab => by
    rw [eval_gaussianTwo] at hab
    have hinv : (b - a) * (2 * a - b) = 1 := by linear_combination hab
    have hz : b - a ≠ 0 := left_ne_zero_of_mul_eq_one hinv
    refine ⟨(b - a : ℂ), analyticAt_laurent _ _ hz, analyticAt_laurent _ _ hz, ?_, ?_⟩ <;>
    · rw [laurent_coe, inv_eq_of_mul_eq_one_right hinv]
      ring
  exists_finite_injOn := injOn_laurent (by norm_num)
  radius := fun _ => 3
  radius_pos := fun _ => by norm_num
  radius_add_lt := fun i j h => (h (Subsingleton.elim (α := Fin 1) i j)).elim
  denom_eval_ne_zero := fun _ _ _ => by simp [gaussianTwo]
  cycle := fun _ t => (loop t : ℂ)
  continuous_cycle := fun _ => OnePoint.continuous_coe.comp loop_spec.1
  cycle_zero := fun _ => congrArg _ loop_spec.2.1
  analyticAt_x_cycle := fun _ t _ => analyticAt_laurent _ _ (loop_ne_zero t)
  analyticAt_y_cycle := fun _ t _ => analyticAt_laurent _ _ (loop_ne_zero t)
  x_cycle := fun _ t _ => by
    rw [laurent_coe, one_mul, one_mul]
    exact (loop_spec.2.2.2.1 t).trans (zero_add _).symm
  pderiv_cycle_ne_zero := fun _ t _ h => by
    rw [eval_pderiv_gaussianTwo, laurent_coe, laurent_coe] at h
    have h1 : (loop t)⁻¹ = loop t := by linear_combination h
    exact (norm_inv_loop_lt t).ne (congrArg norm h1)
  norm_y_cycle_sub_lt := fun _ t _ b hb hE => by
    have hz := mul_inv_cancel₀ (loop_ne_zero t)
    rw [eval_gaussianTwo, laurent_coe] at hE
    rw [laurent_coe] at hb ⊢
    have h1 : b = loop t + 2 * (loop t)⁻¹ := by
      refine mul_left_cancel₀ (sub_ne_zero.2 hb) ?_
      linear_combination -hE + hz
    simp only [gaussianTwo, laurent_coe, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, div_one]
    convert norm_inv_loop_lt t using 1
    · rw [← norm_neg]
      congr 1
      ring
    · rw [← norm_neg, h1]
      congr 1
      ring
  period_cycle := fun _ => by
    rw [period_loop, filling_gaussianTwo, size_gaussianTwo]
    norm_num

end RandomMatrix

namespace RandomMatrix.SpectralCurveSanity

/-- The filling fraction determines the curve of the Gaussian two-matrix model `V₁' = 2x`,
`V₂' = y`: it is `(2x - y)(y - x) = T`. -/
theorem ClassicalSpectralCurve.R_eq_C {T : ℂ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X] [CompactSpace X]
    (C : PrepWitness.gaussianTwo.ClassicalSpectralCurve T X) : C.R = MvPolynomial.C (2 * T) := by
  have hR : C.R = MvPolynomial.C (C.R.coeff 0) := by
    ext s
    rw [MvPolynomial.coeff_C]
    split_ifs with h
    · rw [h]
    · by_contra h0
      have hs := MvPolynomial.mem_support_iff.2 h0
      have e0 := C.lt_of_mem_support_zero s hs
      have e1 := C.lt_of_mem_support_one s hs
      simp only [PrepWitness.gaussianTwo, Polynomial.natDegree_X, Polynomial.natDegree_one,
        Polynomial.natDegree_C_mul_X _ (two_ne_zero' ℂ), zero_le, sup_of_le_left,
        Nat.lt_one_iff] at e0 e1
      exact h (Finsupp.ext fun i => by fin_cases i <;> simp [e0, e1])
  have i : Fin PrepWitness.gaussianTwo.d := ⟨0, zero_lt_one⟩
  have hE : ∀ t ∈ Set.Icc (0 : ℝ) 1, (2 * C.x (C.cycle i t) - C.y (C.cycle i t)) *
      (C.y (C.cycle i t) - C.x (C.cycle i t)) - C.R.coeff 0 + T = 0 := fun t ht => by
    have h := C.eval_E _ (C.analyticAt_x_cycle i t ht) (C.analyticAt_y_cycle i t ht)
    rwa [hR, PrepWitness.eval_gaussianTwo] at h
  have h1 := ComplementaryLemmas.CircleLoops.integral_eq (q := C.R.coeff 0 - T) (x := C.x ∘ C.cycle i)
    (y := fun t => C.y (C.cycle i t) - 3 / 2 * C.x (C.cycle i t)) (C.radius_pos i)
    (fun t ht => by
      rw [Function.comp_apply, C.x_cycle i t ht]
      exact zero_add _)
    (fun t ht => by
      rw [Function.comp_apply]
      linear_combination -hE t ht)
    fun t ht => by
      have h2 := C.pderiv_cycle_ne_zero i t ht
      rw [hR, PrepWitness.eval_pderiv_gaussianTwo] at h2
      have h3 := C.norm_y_cycle_sub_lt i t ht (3 * C.x (C.cycle i t) - C.y (C.cycle i t))
        (fun h => h2 (by linear_combination h)) (by
          rw [hR, PrepWitness.eval_gaussianTwo]
          linear_combination hE t ht)
      simp only [PrepWitness.gaussianTwo, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_one, div_one] at h3
      rw [Function.comp_apply]
      convert h3 using 1
      · congr 1
        ring
      · rw [← norm_neg]
        congr 1
        ring
  have h2 := C.period_cycle i
  rw [PrepWitness.filling_gaussianTwo, PrepWitness.size_gaussianTwo, Nat.cast_one, mul_one,
    div_one] at h2
  have hx := ClassicalSpectralCurve.contDiffOn_x_cycle C i
  have hy := ClassicalSpectralCurve.intervalIntegrable_period C i
  have h3 : ∫ t in (0 : ℝ)..1, (C.y (C.cycle i t) - 3 / 2 * C.x (C.cycle i t)) *
      deriv (C.x ∘ C.cycle i) t =
        ∫ t in (0 : ℝ)..1, C.y (C.cycle i t) * deriv (C.x ∘ C.cycle i) t := by
    have h4 := intervalIntegral.integral_sub hy
      ((intervalIntegrable_mul_deriv hx).const_mul (3 / 2))
    rw [intervalIntegral.integral_const_mul,
      integral_mul_deriv_eq_zero hx (by simp [C.cycle_zero i]), mul_zero, sub_zero] at h4
    rw [← h4]
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [Function.comp_apply]
      ring
  rw [h3, h2] at h1
  rw [hR]
  congr 1
  linear_combination -h1

/-- `(x, y)` maps the finite points of a classical spectral curve ONTO the plane curve
`E_2MM(x, y) = 0`: the image is exactly the zero locus. Catches a definition in which the surface
only lies on `E_2MM = 0` without covering it (e.g. one component of a reducible `E`, or the
empty surface over a nonempty curve). Catalogue: qt-def-spectral-curve. -/
theorem ClassicalSpectralCurve.image_finite_eq_zeroLocus {m : TwoMatrixModel} {T : ℂ}
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] [T2Space X]
    [CompactSpace X] (C : m.ClassicalSpectralCurve T X) :
    (fun p => (C.x p, C.y p)) ''
        {p | AnalyticAt ℂ (C.x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
          AnalyticAt ℂ (C.y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)} =
      {ab : ℂ × ℂ | MvPolynomial.eval ![ab.1, ab.2] (m.classicalSpectralPolynomial C.R T) = 0} := by
  ext ⟨a, b⟩
  constructor
  · rintro ⟨p, ⟨hx, hy⟩, hp⟩
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    exact C.eval_E p hx hy
  · intro h
    obtain ⟨p, hx, hy, rfl, rfl⟩ := C.exists_eq a b h
    exact ⟨p, ⟨hx, hy⟩, rfl⟩

end RandomMatrix.SpectralCurveSanity

end
