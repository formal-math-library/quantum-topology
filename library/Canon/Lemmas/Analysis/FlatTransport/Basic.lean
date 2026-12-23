/-
Iterated integrals of a flat algebra-valued one-form along curves, and its local potentials.
-/
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Iterated integrals and local potentials of flat one-forms

Let `B` be a complete normed algebra over `ℂ` and `ω` a one-form on a complex normed space with
values in `B`.  The iterated integrals of `ω` along a curve `c`, graded by their length, form a
power series over `B`: its coefficient of degree `k + 1` at `t` is the integral over `s` from
`a` to `t` of the coefficient of degree `k` at `s` times `ω (c s) (c' s)`.  Splitting the interval
multiplies the series.

The form is flat on a set if it is differentiable and closed there and its values at one point
commute.  On an open convex set it then has a potential, a map `F` to power series with
`dF = X F ω` degree by degree, and along a curve in the set `F (c b)` is `F (c a)` times the
series of the curve.

## Main definitions

* `FlatTransport.coef`, `FlatTransport.series`: the iterated integrals along a curve.
* `FlatTransport.IsCurve`: a continuous curve, differentiable off a countable set, with integrable
  derivative.
* `FlatTransport.IsPotential`, `FlatTransport.IsFlat`.

## Main results

* `FlatTransport.series_mul_series`: splitting the interval.
* `FlatTransport.IsPotential.eq_mul_series`: a potential along a curve.
* `FlatTransport.IsFlat.exists_isPotential`: potentials on open convex sets.
-/

open Set MeasureTheory PowerSeries

noncomputable section

namespace FlatTransport

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedRing B] [NormedAlgebra ℂ B]

/-- The iterated integral of length `k` of the form `ω` along the curve `c` from `a` to `t`. -/
def coef (ω : E → E →L[ℂ] B) (c : ℝ → E) (a : ℝ) : ℕ → ℝ → B
  | 0, _ => 1
  | k + 1, t => ∫ s in a..t, coef ω c a k s * ω (c s) (deriv c s)

/-- The series of the iterated integrals of `ω` along `c` from `a` to `t`. -/
def series (ω : E → E →L[ℂ] B) (c : ℝ → E) (a t : ℝ) : PowerSeries B :=
  PowerSeries.mk fun k => coef ω c a k t

/-- The coefficients of the transport series are the iterated integrals. -/
@[simp]
lemma coeff_series (ω : E → E →L[ℂ] B) (c : ℝ → E) (a t : ℝ) (k : ℕ) :
    PowerSeries.coeff k (series ω c a t) = coef ω c a k t :=
  coeff_mk _ _

/-- The iterated integral of length zero is one. -/
@[simp]
lemma coef_zero (ω : E → E →L[ℂ] B) (c : ℝ → E) (a t : ℝ) : coef ω c a 0 t = 1 := by
  rw [coef]

/-- The recursion for the iterated integrals. -/
lemma coef_succ (ω : E → E →L[ℂ] B) (c : ℝ → E) (a t : ℝ) (k : ℕ) :
    coef ω c a (k + 1) t = ∫ s in a..t, coef ω c a k s * ω (c s) (deriv c s) := by
  rw [coef]

/-- Over an interval of length zero the series is one. -/
@[simp]
lemma series_self (ω : E → E →L[ℂ] B) (c : ℝ → E) (a : ℝ) : series ω c a a = 1 := by
  ext k
  cases k with
  | zero => simp
  | succ k => simp [coef_succ]

/-- A curve along which the form can be integrated: continuous on `[a, b]`, differentiable off a
countable set, with integrable derivative. -/
structure IsCurve (c : ℝ → E) (a b : ℝ) : Prop where
  le : a ≤ b
  continuousOn : ContinuousOn c (Icc a b)
  differentiableAt : ∃ S : Set ℝ, S.Countable ∧ ∀ t ∈ Ioo a b \ S, DifferentiableAt ℝ c t
  integrable : IntervalIntegrable (deriv c) volume a b

/-- A curve on `[a, b]` is a curve on every subinterval. -/
lemma IsCurve.mono {c : ℝ → E} {a b u v : ℝ} (h : IsCurve c a b) (hau : a ≤ u) (huv : u ≤ v)
    (hvb : v ≤ b) : IsCurve c u v := by
  obtain ⟨S, hS, hd⟩ := h.differentiableAt
  refine ⟨huv, h.continuousOn.mono (Icc_subset_Icc hau hvb),
    ⟨S, hS, fun t ht => hd t ⟨Ioo_subset_Ioo hau hvb ht.1, ht.2⟩⟩, h.integrable.mono_set ?_⟩
  rw [uIcc_of_le huv, uIcc_of_le h.le]
  exact Icc_subset_Icc hau hvb

/-- The product of a continuous function with the value of a continuous form on the derivative of
a curve is integrable. -/
lemma IsCurve.intervalIntegrable_mul {ω : E → E →L[ℂ] B} {X : Set E} (hω : ContinuousOn ω X)
    {c : ℝ → E} {a b : ℝ} (h : IsCurve c a b) (hcX : MapsTo c (Icc a b) X) {f : ℝ → B}
    (hf : ContinuousOn f (Icc a b)) :
    IntervalIntegrable (fun s => f s * ω (c s) (deriv c s)) volume a b := by
  have hI : IntegrableOn (deriv c) (Icc a b) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).1 h.integrable
  have hL : ContinuousOn (fun s => (ContinuousLinearMap.mul ℂ B (f s)).comp (ω (c s)))
      (Icc a b) :=
    ((ContinuousLinearMap.mul ℂ B).continuous.comp_continuousOn hf).clm_comp
      (hω.comp h.continuousOn hcX)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hL
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).2 (Integrable.mono'
    (hI.norm.const_mul C) ?_ ?_)
  · exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((hL.aestronglyMeasurable measurableSet_Icc).prodMk hI.aestronglyMeasurable))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖f s * ω (c s) (deriv c s)‖
        = ‖((ContinuousLinearMap.mul ℂ B (f s)).comp (ω (c s))) (deriv c s)‖ := rfl
      _ ≤ ‖(ContinuousLinearMap.mul ℂ B (f s)).comp (ω (c s))‖ * ‖deriv c s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ C * ‖deriv c s‖ := mul_le_mul_of_nonneg_right (hC s hs) (norm_nonneg _)

variable {ω : E → E →L[ℂ] B} {X : Set E} {c : ℝ → E} {a b : ℝ}

/-- The iterated integrals depend continuously on the upper limit. -/
lemma continuousOn_coef (hω : ContinuousOn ω X) (h : IsCurve c a b) (hcX : MapsTo c (Icc a b) X)
    (k : ℕ) : ContinuousOn (coef ω c a k) (Icc a b) := by
  induction k with
  | zero => exact continuousOn_const.congr fun t _ => coef_zero ω c a t
  | succ k ih =>
    have hg := (intervalIntegrable_iff_integrableOn_Icc_of_le h.le).1
      (h.intervalIntegrable_mul hω hcX ih)
    rw [← uIcc_of_le h.le] at hg ⊢
    exact (intervalIntegral.continuousOn_primitive_interval hg).congr
      fun t _ => coef_succ ω c a t k

variable [CompleteSpace B]

/-- A left factor comes out of the integral. -/
lemma integral_const_mul' {g : ℝ → B} {u v : ℝ} (hg : IntervalIntegrable g volume u v) (x : B) :
    ∫ s in u..v, x * g s = x * ∫ s in u..v, g s :=
  (ContinuousLinearMap.mul ℂ B x).intervalIntegral_comp_comm hg

/-- The integral of a product with a series, in terms of the iterated integrals. -/
lemma integral_sum_mul_coef (hω : ContinuousOn ω X) {u t : ℝ} (h : IsCurve c u t)
    (hcX : MapsTo c (Icc u t) X) (f : ℕ → B) (k : ℕ) :
    ∫ s in u..t, (∑ p ∈ Finset.antidiagonal k, f p.1 * coef ω c u p.2 s) * ω (c s) (deriv c s) =
      ∑ p ∈ Finset.antidiagonal k, f p.1 * coef ω c u (p.2 + 1) t := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [integral_const_mul' (h.intervalIntegrable_mul hω hcX (continuousOn_coef hω h hcX p.2)),
      coef_succ]
  · intro p _
    exact (h.intervalIntegrable_mul hω hcX (continuousOn_coef hω h hcX p.2)).const_mul _

/-- Splitting the interval of integration multiplies the series. -/
theorem series_mul_series (hω : ContinuousOn ω X) (h : IsCurve c a b)
    (hcX : MapsTo c (Icc a b) X) {u t : ℝ} (hau : a ≤ u) (hut : u ≤ t) (htb : t ≤ b) :
    series ω c a u * series ω c u t = series ω c a t := by
  refine PowerSeries.ext fun k => ?_
  induction k generalizing t with
  | zero => simp [PowerSeries.coeff_mul]
  | succ k ih =>
    have hau' := h.mono le_rfl hau (hut.trans htb)
    have hut' := h.mono hau hut htb
    have hX1 : MapsTo c (Icc a u) X := hcX.mono_left (Icc_subset_Icc le_rfl (hut.trans htb))
    have hX2 : MapsTo c (Icc u t) X := hcX.mono_left (Icc_subset_Icc hau htb)
    have hint : ∀ s ∈ uIcc u t, coef ω c a k s * ω (c s) (deriv c s) =
        (∑ p ∈ Finset.antidiagonal k, coef ω c a p.1 u * coef ω c u p.2 s) *
          ω (c s) (deriv c s) := by
      intro s hs
      rw [uIcc_of_le hut] at hs
      have := ih hs.1 (hs.2.trans htb)
      rw [PowerSeries.coeff_mul, coeff_series] at this
      simp only [coeff_series] at this
      rw [this]
    have hsplit : coef ω c a (k + 1) t = coef ω c a (k + 1) u +
        ∑ p ∈ Finset.antidiagonal k, coef ω c a p.1 u * coef ω c u (p.2 + 1) t := by
      rw [← integral_sum_mul_coef hω hut' hX2 (fun i => coef ω c a i u),
        ← intervalIntegral.integral_congr hint, coef_succ, coef_succ,
        intervalIntegral.integral_add_adjacent_intervals
          (hau'.intervalIntegrable_mul hω hX1 (continuousOn_coef hω hau' hX1 k))
          (hut'.intervalIntegrable_mul hω hX2 ((continuousOn_coef hω h hcX k).mono
            (Icc_subset_Icc hau htb)))]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ']
    simp only [coeff_series, coef_zero, mul_one]
    exact hsplit.symm

/-- A potential of `ω` on `U`: a map to power series with `dF = X F ω`, degree by degree. -/
def IsPotential (ω : E → E →L[ℂ] B) (F : E → PowerSeries B) (U : Set E) : Prop :=
  ∀ x ∈ U, HasFDerivAt (fun y => PowerSeries.coeff 0 (F y)) (0 : E →L[ℂ] B) x ∧
    ∀ k, HasFDerivAt (fun y => PowerSeries.coeff (k + 1) (F y))
      ((ContinuousLinearMap.mul ℂ B (PowerSeries.coeff k (F x))).comp (ω x)) x

omit [CompleteSpace B] in
/-- The coefficients of a potential are continuous. -/
lemma IsPotential.continuousOn {F : E → PowerSeries B} {U : Set E} (hF : IsPotential ω F U)
    (k : ℕ) : ContinuousOn (fun y => PowerSeries.coeff k (F y)) U := fun x hx =>
  match k with
  | 0 => (hF x hx).1.continuousAt.continuousWithinAt
  | k + 1 => ((hF x hx).2 k).continuousAt.continuousWithinAt

/-- Along a curve in the domain, a potential is multiplied by the series of the curve. -/
theorem IsPotential.eq_mul_series {F : E → PowerSeries B} {U : Set E} (hF : IsPotential ω F U)
    (hω : ContinuousOn ω U) (h : IsCurve c a b) (hcU : MapsTo c (Icc a b) U) :
    F (c b) = F (c a) * series ω c a b := by
  suffices ∀ k, ∀ t ∈ Icc a b,
      PowerSeries.coeff k (F (c t)) = PowerSeries.coeff k (F (c a) * series ω c a t) from
    PowerSeries.ext fun k => this k b ⟨h.le, le_rfl⟩
  intro k
  induction k with
  | zero =>
    intro t ht
    have ht' := h.mono le_rfl ht.1 ht.2
    have hU : MapsTo c (Icc a t) U := hcU.mono_left (Icc_subset_Icc le_rfl ht.2)
    obtain ⟨S, hS, hd⟩ := ht'.differentiableAt
    have hint := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun s => PowerSeries.coeff 0 (F (c s))) (fun _ => 0) ht.1 hS
      ((hF.continuousOn 0).comp ht'.continuousOn hU)
      (fun s hs => by
        simpa [Function.comp_def] using
          ((hF (c s) (hU (Ioo_subset_Icc_self hs.1))).1.restrictScalars ℝ).comp_hasDerivAt
            s (hd s hs).hasDerivAt)
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hint
    rw [hint, PowerSeries.coeff_mul]
    simp
  | succ k ih =>
    intro t ht
    have ht' := h.mono le_rfl ht.1 ht.2
    have hU : MapsTo c (Icc a t) U := hcU.mono_left (Icc_subset_Icc le_rfl ht.2)
    obtain ⟨S, hS, hd⟩ := ht'.differentiableAt
    have hint := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (fun s => PowerSeries.coeff (k + 1) (F (c s)))
      (fun s => PowerSeries.coeff k (F (c s)) * ω (c s) (deriv c s)) ht.1 hS
      ((hF.continuousOn (k + 1)).comp ht'.continuousOn hU)
      (fun s hs => by
        simpa [Function.comp_def] using
          (((hF (c s) (hU (Ioo_subset_Icc_self hs.1))).2 k).restrictScalars ℝ).comp_hasDerivAt
            s (hd s hs).hasDerivAt)
      (ht'.intervalIntegrable_mul hω hU ((hF.continuousOn k).comp ht'.continuousOn hU))
    have hcongr : ∀ s ∈ uIcc a t, PowerSeries.coeff k (F (c s)) * ω (c s) (deriv c s) =
        (∑ p ∈ Finset.antidiagonal k, PowerSeries.coeff p.1 (F (c a)) * coef ω c a p.2 s) *
          ω (c s) (deriv c s) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      rw [ih s ⟨hs.1, hs.2.trans ht.2⟩, PowerSeries.coeff_mul]
      simp only [coeff_series]
    rw [intervalIntegral.integral_congr hcongr,
      integral_sum_mul_coef hω ht' hU (fun i => PowerSeries.coeff i (F (c a)))] at hint
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ']
    simp only [coeff_series, coef_zero, mul_one, hint]
    abel

/-- The form is differentiable and closed on `X`, and its values at each point commute. -/
structure IsFlat (ω : E → E →L[ℂ] B) (X : Set E) : Prop where
  differentiableOn : DifferentiableOn ℝ ω X
  closed : ∀ x ∈ X, ∀ u v, fderiv ℝ ω x u v = fderiv ℝ ω x v u
  comm : ∀ x ∈ X, ∀ u v, ω x u * ω x v = ω x v * ω x u

omit [CompleteSpace B] in
/-- A flat form is continuous. -/
lemma IsFlat.continuousOn (h : IsFlat ω X) : ContinuousOn ω X :=
  h.differentiableOn.continuousOn

/-- A flat form has, on an open convex set, a potential with the value one at a given point. -/
theorem IsFlat.exists_isPotential (h : IsFlat ω X) {U : Set E} (hUo : IsOpen U)
    (hUc : Convex ℝ U) (hUX : U ⊆ X) (p : E) :
    ∃ F : E → PowerSeries B, IsPotential ω F U ∧ F p = 1 := by
  let P : (E → B) → (E → B) → Prop := fun f g =>
    g p = 0 ∧ ∀ x ∈ U, HasFDerivAt g ((ContinuousLinearMap.mul ℂ B (f x)).comp (ω x)) x
  have step : ∀ f : E → B, (∃ f₀ : E → B, ∀ x ∈ U,
      HasFDerivAt f ((ContinuousLinearMap.mul ℂ B (f₀ x)).comp (ω x)) x) → ∃ g, P f g := by
    rintro f ⟨f₀, hf⟩
    let L : B →L[ℝ] (E →L[ℂ] B) →L[ℝ] (E →L[ℂ] B) :=
      ((ContinuousLinearMap.compL ℂ E B B).comp
        (ContinuousLinearMap.mul ℂ B)).bilinearRestrictScalars ℝ
    have hη : ∀ x ∈ U, HasFDerivAt (fun y => L (f y) (ω y))
        (L.precompR E (f x) (fderiv ℝ ω x) + L.precompL E
          (((ContinuousLinearMap.mul ℂ B (f₀ x)).comp (ω x)).restrictScalars ℝ) (ω x)) x :=
      fun x hx => L.hasFDerivAt_of_bilinear ((hf x hx).restrictScalars ℝ)
        (((h.differentiableOn.mono hUX x hx).differentiableAt (hUo.mem_nhds hx)).hasFDerivAt)
    have hsymm : ∀ x ∈ U, ∀ u v, fderiv ℝ (fun y => L (f y) (ω y)) x u v =
        fderiv ℝ (fun y => L (f y) (ω y)) x v u := by
      intro x hx u v
      rw [(hη x hx).fderiv]
      show f x * fderiv ℝ ω x u v + f₀ x * ω x u * ω x v =
        f x * fderiv ℝ ω x v u + f₀ x * ω x v * ω x u
      rw [h.closed x (hUX hx), mul_assoc, h.comm x (hUX hx), mul_assoc]
    obtain ⟨g, hg⟩ := hUc.exists_forall_hasFDerivAt_of_fderiv_symmetric hUo
      (fun x hx => (hη x hx).differentiableAt.differentiableWithinAt) hsymm
    refine ⟨fun y => g y - g p, sub_self _, fun x hx => ?_⟩
    exact (hg x hx).sub_const _
  choose! next hnext using step
  let Φ : ℕ → E → B := fun k => Nat.rec (fun _ => 1) (fun _ f => next f) k
  have hΦ : ∀ k, (∃ f₀ : E → B, ∀ x ∈ U,
      HasFDerivAt (Φ k) ((ContinuousLinearMap.mul ℂ B (f₀ x)).comp (ω x)) x) ∧
      P (Φ k) (Φ (k + 1)) := by
    intro k
    induction k with
    | zero =>
      have h0 : ∃ f₀ : E → B, ∀ x ∈ U,
          HasFDerivAt (Φ 0) ((ContinuousLinearMap.mul ℂ B (f₀ x)).comp (ω x)) x :=
        ⟨0, fun x _ => (hasFDerivAt_const (1 : B) x).congr_fderiv (by simp)⟩
      exact ⟨h0, hnext _ h0⟩
    | succ k ih =>
      exact ⟨⟨Φ k, ih.2.2⟩, hnext _ ⟨Φ k, ih.2.2⟩⟩
  refine ⟨fun y => PowerSeries.mk fun k => Φ k y, fun x hx => ⟨?_, fun k => ?_⟩, ?_⟩
  · simpa [Φ] using hasFDerivAt_const (1 : B) x
  · simpa using (hΦ k).2.2 x hx
  · ext k
    cases k with
    | zero => simp [Φ]
    | succ k => simpa using (hΦ k).2.1

end FlatTransport

end
