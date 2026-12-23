import Canon.Lemmas.Analysis.UnitaryGroup.Bochner
import Canon.Lemmas.Analysis.UnitaryGroup.TrigApprox

/-!
# Functional calculus of a one-parameter unitary group

For a strongly continuous one-parameter unitary group `U`, written `U t = exp (i t A)`, and a
bounded continuous function `f`, the operator `f(A)` is the strong limit of the trigonometric
polynomials in `A` along any uniformly bounded sequence converging to `f` pointwise.

## Main results

* `UnitaryGroup.calculus`: the `*`-homomorphism `f ↦ f(A)`.
* `UnitaryGroup.tendsto_calculus`: strong continuity along bounded pointwise convergence.
* `UnitaryGroup.inner_calculus`: the matrix coefficients are spectral integrals.
* `UnitaryGroup.intertwine_calculus`: covariance under intertwiners of groups.
-/

open scoped InnerProductSpace BoundedContinuousFunction Topology
open MeasureTheory Filter

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {U : ℝ → H →L[ℂ] H}

namespace UnitaryGroup

/-- A fixed spectral measure of a vector. -/
def spectralMeasure (hU : UnitaryGroup U) (v : H) : Measure ℝ :=
  (hU.exists_spectralMeasure v).choose

/-- Spectral measures are finite. -/
instance isFiniteMeasure_spectralMeasure (hU : UnitaryGroup U) (v : H) :
    IsFiniteMeasure (hU.spectralMeasure v) :=
  (hU.exists_spectralMeasure v).choose_spec.1

/-- The trigonometric polynomials in the generator. -/
def trigOp (hU : UnitaryGroup U) : AddMonoidAlgebra ℂ ℝ →ₐ[ℂ] (H →L[ℂ] H) :=
  AddMonoidAlgebra.lift ℂ (H →L[ℂ] H) ℝ
    { toFun := fun t => U t.toAdd
      map_one' := hU.map_zero
      map_mul' := fun s t => hU.map_add s.toAdd t.toAdd }

omit [CompleteSpace H] in
/-- A single frequency gives a multiple of the group element. -/
theorem trigOp_single (hU : UnitaryGroup U) (t : ℝ) (a : ℂ) :
    hU.trigOp (AddMonoidAlgebra.single t a) = a • U t := by
  rw [trigOp, AddMonoidAlgebra.lift_single]
  rfl

/-- The spectral integral of a character. -/
theorem integral_char (hU : UnitaryGroup U) (v : H) (t : ℝ) :
    ∫ x, TrigPoly.char t x ∂hU.spectralMeasure v = ⟪v, U t v⟫_ℂ := by
  rw [← (hU.exists_spectralMeasure v).choose_spec.2 t, charFun_apply_real]
  simp [spectralMeasure]

/-- The inner products of trigonometric polynomials applied to a vector are spectral
integrals. -/
theorem inner_trigOp_trigOp (hU : UnitaryGroup U) (v : H) (P Q : AddMonoidAlgebra ℂ ℝ) :
    ⟪hU.trigOp P v, hU.trigOp Q v⟫_ℂ =
      ∫ x, (star (TrigPoly.eval P) * TrigPoly.eval Q) x ∂hU.spectralMeasure v := by
  induction P using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add P₁ P₂ h₁ h₂ =>
    simp only [_root_.map_add, star_add, add_mul, add_apply, inner_add_left, h₁, h₂]
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
    rw [integral_add (BoundedContinuousFunction.integrable _ _)
      (BoundedContinuousFunction.integrable _ _)]
  | single s a =>
    induction Q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add Q₁ Q₂ h₁ h₂ =>
      simp only [_root_.map_add, mul_add, add_apply, inner_add_right, h₁, h₂]
      simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]
      rw [integral_add (BoundedContinuousFunction.integrable _ _)
        (BoundedContinuousFunction.integrable _ _)]
    | single t c =>
      have hst : star (TrigPoly.eval (AddMonoidAlgebra.single s a)) *
          TrigPoly.eval (AddMonoidAlgebra.single t c) =
            (starRingEnd ℂ a * c) • TrigPoly.char (t - s) := by
        ext x
        simp only [TrigPoly.eval_single, BoundedContinuousFunction.mul_apply,
          BoundedContinuousFunction.star_apply, BoundedContinuousFunction.coe_smul,
          TrigPoly.char_apply, smul_eq_mul, star_mul', RCLike.star_def, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I]
        rw [mul_mul_mul_comm, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hst]
      simp only [trigOp_single, smul_apply, inner_smul_left, inner_smul_right, hU.inner_apply_apply,
        BoundedContinuousFunction.coe_smul, smul_eq_mul, integral_const_mul, hU.integral_char]
      ring

/-- The spectral measure of `v` has mass `‖v‖ ^ 2`. -/
theorem measureReal_univ (hU : UnitaryGroup U) (v : H) :
    (hU.spectralMeasure v).real Set.univ = ‖v‖ ^ 2 := by
  have h := hU.integral_char v 0
  rw [TrigPoly.char_zero, hU.zero_apply, inner_self_eq_norm_sq_to_K] at h
  simp only [BoundedContinuousFunction.coe_one, Pi.one_apply, integral_const, Complex.real_smul,
    mul_one] at h
  have h' : (((hU.spectralMeasure v).real Set.univ : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) :=
    h.trans (Complex.ofReal_pow _ 2).symm
  exact Complex.ofReal_inj.1 h'

/-- Bounded pointwise convergence gives convergence of spectral integrals. -/
theorem tendsto_integral (hU : UnitaryGroup U) (v : H) {F : ℕ → ℝ →ᵇ ℂ} {f : ℝ →ᵇ ℂ} {C : ℝ}
    (hC : ∀ n, ‖F n‖ ≤ C) (hF : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x, F n x ∂hU.spectralMeasure v) atTop
      (𝓝 (∫ x, f x ∂hU.spectralMeasure v)) :=
  tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (F n).continuous.aestronglyMeasurable) (integrable_const C)
    (fun n => .of_forall fun x => ((F n).norm_coe_le_norm x).trans (hC n)) (.of_forall hF)

/-- A uniform bound for the norm of `P(A) v`. -/
theorem norm_trigOp_le (hU : UnitaryGroup U) (v : H) (P : AddMonoidAlgebra ℂ ℝ) :
    ‖hU.trigOp P v‖ ≤ ‖TrigPoly.eval P‖ * ‖v‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have h := congrArg norm (hU.inner_trigOp_trigOp v P P)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, sq_abs] at h
  rw [h, mul_pow, ← hU.measureReal_univ v]
  refine norm_integral_le_of_norm_le_const (.of_forall fun x => ?_)
  rw [BoundedContinuousFunction.mul_apply, norm_mul, BoundedContinuousFunction.star_apply,
    norm_star, ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) ((TrigPoly.eval P).norm_coe_le_norm x) 2

/-- Bounded pointwise convergent sequences of trigonometric polynomials give Cauchy sequences
of vectors, with a limit that does not depend on the sequence. -/
theorem tendsto_trigOp_sub (hU : UnitaryGroup U) (v : H) {P Q : ℕ → AddMonoidAlgebra ℂ ℝ}
    {f : ℝ → ℂ} {C : ℝ} (hP : ∀ n, ‖TrigPoly.eval (P n)‖ ≤ C)
    (hQ : ∀ n, ‖TrigPoly.eval (Q n)‖ ≤ C)
    (hPf : ∀ x, Tendsto (fun n => TrigPoly.eval (P n) x) atTop (𝓝 (f x)))
    (hQf : ∀ x, Tendsto (fun n => TrigPoly.eval (Q n) x) atTop (𝓝 (f x))) :
    Tendsto (fun n => hU.trigOp (P n) v - hU.trigOp (Q n) v) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun n => ‖hU.trigOp (P n) v - hU.trigOp (Q n) v‖ ^ 2) atTop (𝓝 0) := by
    have h := hU.tendsto_integral v (F := fun n => star (TrigPoly.eval (P n - Q n)) *
      TrigPoly.eval (P n - Q n)) (f := 0) (C := (C + C) * (C + C)) (fun n => ?_) (fun x => ?_)
    · simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, integral_zero] at h
      have h' := h.norm
      rw [norm_zero] at h'
      refine h'.congr fun n => ?_
      rw [← inner_trigOp_trigOp, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, sq_abs,
        map_sub, sub_apply]
    · have hb : ‖TrigPoly.eval (P n - Q n)‖ ≤ C + C := by
        rw [map_sub]
        exact (norm_sub_le _ _).trans (add_le_add (hP n) (hQ n))
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      exact mul_le_mul hb hb (norm_nonneg _) ((norm_nonneg _).trans hb)
    · have hd : Tendsto (fun n => TrigPoly.eval (P n - Q n) x) atTop (𝓝 0) := by
        simpa using (hPf x).sub (hQf x)
      simpa using hd.star.mul hd
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlim.sqrt

/-- The vectors `P n (A) v` form a Cauchy sequence. -/
theorem cauchySeq_trigOp (hU : UnitaryGroup U) (v : H) {P : ℕ → AddMonoidAlgebra ℂ ℝ}
    {f : ℝ → ℂ} {C : ℝ} (hP : ∀ n, ‖TrigPoly.eval (P n)‖ ≤ C)
    (hPf : ∀ x, Tendsto (fun n => TrigPoly.eval (P n) x) atTop (𝓝 (f x))) :
    CauchySeq fun n => hU.trigOp (P n) v := by
  by_contra hc
  rw [Metric.cauchySeq_iff'] at hc
  push Not at hc
  obtain ⟨δ, hδ, hc⟩ := hc
  choose m hm hmd using hc
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  have h := (hU.tendsto_trigOp_sub v (P := fun n => P (m n)) (Q := P) (fun n => hP (m n)) hP
    (fun x => (hPf x).comp hm') hPf).norm
  rw [norm_zero] at h
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds hδ)).exists
  exact absurd hn (not_lt.2 (by simpa [dist_eq_norm] using hmd n))

/-- A fixed approximating sequence of a bounded continuous function. -/
def approx (f : ℝ →ᵇ ℂ) : ℕ → AddMonoidAlgebra ℂ ℝ :=
  (TrigPoly.exists_tendsto f).choose

/-- The value of `f(A)` at a vector. -/
def calculusFun (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) (v : H) : H :=
  limUnder atTop fun n => hU.trigOp (approx f n) v

/-- Any bounded approximating sequence computes `f(A) v`. -/
theorem tendsto_calculusFun (hU : UnitaryGroup U) {f : ℝ →ᵇ ℂ} {P : ℕ → AddMonoidAlgebra ℂ ℝ}
    {C : ℝ} (hP : ∀ n, ‖TrigPoly.eval (P n)‖ ≤ C)
    (hPf : ∀ x, Tendsto (fun n => TrigPoly.eval (P n) x) atTop (𝓝 (f x))) (v : H) :
    Tendsto (fun n => hU.trigOp (P n) v) atTop (𝓝 (hU.calculusFun f v)) := by
  obtain ⟨⟨C', hC'⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete
    (hU.cauchySeq_trigOp v (P := approx f) hC' hf)
  have hw' : hU.calculusFun f v = w := hw.limUnder_eq
  have h := hU.tendsto_trigOp_sub v (P := P) (Q := approx f) (C := max C C')
    (fun n => (hP n).trans (le_max_left _ _)) (fun n => (hC' n).trans (le_max_right _ _)) hPf hf
  simpa [hw'] using h.add hw

/-- The functional calculus as a linear map in the vector. -/
def calculusLin (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) : H →ₗ[ℂ] H where
  toFun := hU.calculusFun f
  map_add' u v := by
    obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
    refine tendsto_nhds_unique (hU.tendsto_calculusFun hC hf (u + v)) ?_
    simpa using (hU.tendsto_calculusFun hC hf u).add (hU.tendsto_calculusFun hC hf v)
  map_smul' a v := by
    obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
    refine tendsto_nhds_unique (hU.tendsto_calculusFun hC hf (a • v)) ?_
    simpa using (hU.tendsto_calculusFun hC hf v).const_smul a

/-- The square of the norm of `f(A) v` is the spectral integral of `|f| ^ 2`. -/
theorem inner_calculusFun (hU : UnitaryGroup U) (f g : ℝ →ᵇ ℂ) (v : H) :
    ⟪hU.calculusFun f v, hU.calculusFun g v⟫_ℂ =
      ∫ x, (star f * g) x ∂hU.spectralMeasure v := by
  obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
  obtain ⟨⟨D, hD⟩, hg⟩ := (TrigPoly.exists_tendsto g).choose_spec
  refine tendsto_nhds_unique
    ((hU.tendsto_calculusFun hC hf v).inner (hU.tendsto_calculusFun hD hg v)) ?_
  simp only [inner_trigOp_trigOp]
  refine hU.tendsto_integral v (C := C * D) (fun n => (norm_mul_le _ _).trans ?_) (fun x => ?_)
  · rw [norm_star]
    exact mul_le_mul (hC n) (hD n) (norm_nonneg _) ((norm_nonneg _).trans (hC n))
  · simpa using (hf x).star.mul (hg x)

/-- The norm of `f(A) v` is at most `‖f‖ ‖v‖`. -/
theorem norm_calculusFun_le (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) (v : H) :
    ‖hU.calculusFun f v‖ ≤ ‖f‖ * ‖v‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  have h := congrArg norm (hU.inner_calculusFun f f v)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, sq_abs] at h
  rw [h, mul_pow, ← hU.measureReal_univ v]
  refine norm_integral_le_of_norm_le_const (.of_forall fun x => ?_)
  rw [BoundedContinuousFunction.mul_apply, norm_mul, BoundedContinuousFunction.star_apply,
    norm_star, ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) 2

/-- The operator `f(A)`. -/
def calculusOp (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) : H →L[ℂ] H :=
  (hU.calculusLin f).mkContinuous ‖f‖ (hU.norm_calculusFun_le f)

/-- Any bounded approximating sequence computes `f(A)` strongly. -/
theorem tendsto_trigOp (hU : UnitaryGroup U) {f : ℝ →ᵇ ℂ} {P : ℕ → AddMonoidAlgebra ℂ ℝ}
    {C : ℝ} (hP : ∀ n, ‖TrigPoly.eval (P n)‖ ≤ C)
    (hPf : ∀ x, Tendsto (fun n => TrigPoly.eval (P n) x) atTop (𝓝 (f x))) (v : H) :
    Tendsto (fun n => hU.trigOp (P n) v) atTop (𝓝 (hU.calculusOp f v)) :=
  hU.tendsto_calculusFun hP hPf v

/-- Trigonometric polynomials are sent to themselves. -/
theorem calculusOp_eval (hU : UnitaryGroup U) (P : AddMonoidAlgebra ℂ ℝ) :
    hU.calculusOp (TrigPoly.eval P) = hU.trigOp P :=
  ContinuousLinearMap.ext fun v => tendsto_nhds_unique
    (hU.tendsto_trigOp (fun _ => le_rfl) (fun _ => tendsto_const_nhds) v) tendsto_const_nhds

/-- The functional calculus is multiplicative. -/
theorem calculusOp_mul (hU : UnitaryGroup U) (f g : ℝ →ᵇ ℂ) :
    hU.calculusOp (f * g) = hU.calculusOp f * hU.calculusOp g := by
  ext v
  obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
  obtain ⟨⟨D, hD⟩, hg⟩ := (TrigPoly.exists_tendsto g).choose_spec
  set P := (TrigPoly.exists_tendsto f).choose with hPdef
  set Q := (TrigPoly.exists_tendsto g).choose with hQdef
  have h1 : Tendsto (fun n => hU.trigOp (P n * Q n) v) atTop
      (𝓝 (hU.calculusOp (f * g) v)) := by
    refine hU.tendsto_trigOp (C := C * D) (fun n => ?_) (fun x => ?_) v
    · rw [map_mul]
      exact (norm_mul_le _ _).trans
        (mul_le_mul (hC n) (hD n) (norm_nonneg _) ((norm_nonneg _).trans (hC n)))
    · simpa using (hf x).mul (hg x)
  refine tendsto_nhds_unique h1 ?_
  have h2 : Tendsto (fun n => hU.trigOp (P n) (hU.trigOp (Q n) v - hU.calculusOp g v))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hU.norm_trigOp_le _ _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))) ?_
    simpa using ((hU.tendsto_trigOp hD hg v).sub_const (hU.calculusOp g v)).norm.const_mul C
  simpa [map_sub, map_mul] using h2.add (hU.tendsto_trigOp hC hf (hU.calculusOp g v))

/-- The functional calculus is additive. -/
theorem calculusOp_add (hU : UnitaryGroup U) (f g : ℝ →ᵇ ℂ) :
    hU.calculusOp (f + g) = hU.calculusOp f + hU.calculusOp g := by
  ext v
  obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
  obtain ⟨⟨D, hD⟩, hg⟩ := (TrigPoly.exists_tendsto g).choose_spec
  refine tendsto_nhds_unique (hU.tendsto_trigOp (C := C + D) (f := f + g)
    (P := fun n => (TrigPoly.exists_tendsto f).choose n + (TrigPoly.exists_tendsto g).choose n)
    (fun n => ?_) (fun x => ?_) v) ?_
  · rw [_root_.map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC n) (hD n))
  · simpa using (hf x).add (hg x)
  · simpa using (hU.tendsto_trigOp hC hf v).add (hU.tendsto_trigOp hD hg v)

/-- The functional calculus commutes with scalars. -/
theorem calculusOp_smul (hU : UnitaryGroup U) (a : ℂ) (f : ℝ →ᵇ ℂ) :
    hU.calculusOp (a • f) = a • hU.calculusOp f := by
  rw [← mul_one f, ← mul_smul_comm, calculusOp_mul, mul_one,
    ← map_one TrigPoly.eval, ← map_smul TrigPoly.eval, calculusOp_eval, map_smul, map_one,
    mul_smul_comm, mul_one]

/-- Matrix coefficients on the diagonal are spectral integrals. -/
theorem inner_calculusOp (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) (v : H) :
    ⟪v, hU.calculusOp f v⟫_ℂ = ∫ x, f x ∂hU.spectralMeasure v := by
  have h1 : hU.calculusOp 1 = 1 := by
    rw [← map_one TrigPoly.eval, calculusOp_eval, map_one]
  have hv : hU.calculusFun 1 v = v := DFunLike.congr_fun h1 v
  have h := hU.inner_calculusFun 1 f v
  rw [hv, star_one, one_mul] at h
  exact h

/-- The functional calculus commutes with adjoints. -/
theorem calculusOp_star (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) :
    hU.calculusOp (star f) = star (hU.calculusOp f) := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 fun v => ?_)
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, hU.inner_calculusOp, ← inner_conj_symm,
    hU.inner_calculusOp, ← integral_conj]
  simp [RCLike.star_def]

/-- **Functional calculus** of the group: the `*`-homomorphism `f ↦ f(A)` on bounded continuous
functions, where `U t = exp (i t A)`. -/
def calculus (hU : UnitaryGroup U) : (ℝ →ᵇ ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := hU.calculusOp
  map_one' := by rw [← map_one TrigPoly.eval, calculusOp_eval, map_one]
  map_mul' := hU.calculusOp_mul
  map_zero' := by rw [← _root_.map_zero TrigPoly.eval, calculusOp_eval, _root_.map_zero]
  map_add' := hU.calculusOp_add
  commutes' a := by
    rw [Algebra.algebraMap_eq_smul_one, calculusOp_smul, Algebra.algebraMap_eq_smul_one,
      ← map_one TrigPoly.eval, calculusOp_eval, map_one]
  map_star' := hU.calculusOp_star

/-- The characters give the group. -/
theorem calculus_char (hU : UnitaryGroup U) (t : ℝ) : hU.calculus (TrigPoly.char t) = U t := by
  have h := hU.calculusOp_eval (AddMonoidAlgebra.single t 1)
  rwa [TrigPoly.eval_single, one_smul, trigOp_single, one_smul] at h

/-- Matrix coefficients on the diagonal are spectral integrals. -/
theorem inner_calculus (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) (v : H) :
    ⟪v, hU.calculus f v⟫_ℂ = ∫ x, f x ∂hU.spectralMeasure v :=
  hU.inner_calculusOp f v

/-- The operator norm of `f(A)` is at most the sup norm of `f`. -/
theorem norm_calculus_apply_le (hU : UnitaryGroup U) (f : ℝ →ᵇ ℂ) (v : H) :
    ‖hU.calculus f v‖ ≤ ‖f‖ * ‖v‖ :=
  hU.norm_calculusFun_le f v

/-- Strong continuity along bounded pointwise convergence. -/
theorem tendsto_calculus (hU : UnitaryGroup U) {F : ℕ → ℝ →ᵇ ℂ} {f : ℝ →ᵇ ℂ} {C : ℝ}
    (hC : ∀ n, ‖F n‖ ≤ C) (hF : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (f x))) (v : H) :
    Tendsto (fun n => hU.calculus (F n) v) atTop (𝓝 (hU.calculus f v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => ‖hU.calculus (F n) v - hU.calculus f v‖ ^ 2) atTop (𝓝 0) := by
    have h := hU.tendsto_integral v (F := fun n => star (F n - f) * (F n - f)) (f := 0)
      (C := (C + ‖f‖) * (C + ‖f‖)) (fun n => ?_) (fun x => ?_)
    · simp only [BoundedContinuousFunction.coe_zero, Pi.zero_apply, integral_zero] at h
      have h' := h.norm
      rw [norm_zero] at h'
      refine h'.congr fun n => ?_
      rw [← hU.inner_calculusFun, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        sq_abs, ← sub_apply, ← map_sub]
      rfl
    · have hb : ‖F n - f‖ ≤ C + ‖f‖ := (norm_sub_le _ _).trans (by linarith [hC n])
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star]
      exact mul_le_mul hb hb (norm_nonneg _) ((norm_nonneg _).trans hb)
    · have hd : Tendsto (fun n => (F n - f) x) atTop (𝓝 0) := by
        simpa using (hF x).sub_const (f x)
      simpa using hd.star.mul hd
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlim.sqrt

/-- Spectral integrals determine the operator. -/
theorem eq_calculus_of_inner (hU : UnitaryGroup U) {f : ℝ →ᵇ ℂ} {T : H →L[ℂ] H}
    (h : ∀ v, ⟪v, T v⟫_ℂ = ∫ x, f x ∂hU.spectralMeasure v) : T = hU.calculus f := by
  refine ContinuousLinearMap.coe_injective ((ext_inner_map _ _).1 fun v => ?_)
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ← inner_conj_symm, h,
    ← hU.inner_calculus, inner_conj_symm]

/-- An operator intertwining two groups intertwines their functional calculi. -/
theorem intertwine_calculus {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {V : ℝ → K →L[ℂ] K} (hU : UnitaryGroup U) (hV : UnitaryGroup V)
    (S : H →L[ℂ] K) (hS : ∀ t v, S (U t v) = V t (S v)) (f : ℝ →ᵇ ℂ) (v : H) :
    S (hU.calculus f v) = hV.calculus f (S v) := by
  obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
  have key : ∀ P : AddMonoidAlgebra ℂ ℝ, S (hU.trigOp P v) = hV.trigOp P (S v) := fun P => by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add P Q hP hQ => simp [hP, hQ]
    | single t a => simp [trigOp_single, hS]
  refine tendsto_nhds_unique ((S.continuous.tendsto _).comp (hU.tendsto_trigOp hC hf v)) ?_
  simp only [Function.comp_def, key]
  exact hV.tendsto_trigOp hC hf (S v)

/-- The calculus of the group `t ↦ exp (i c t) U (a t)` is that of `U` after `x ↦ a x + c`. -/
theorem calculus_affine (hU : UnitaryGroup U) (a c : ℝ) (f : ℝ →ᵇ ℂ) :
    (hU.affine a c).calculus f =
      hU.calculus (f.compContinuous ⟨fun x => a * x + c, by fun_prop⟩) := by
  ext v
  obtain ⟨⟨C, hC⟩, hf⟩ := (TrigPoly.exists_tendsto f).choose_spec
  set e : C(ℝ, ℝ) := ⟨fun x => a * x + c, by fun_prop⟩ with hedef
  have key : ∀ P : AddMonoidAlgebra ℂ ℝ, (hU.affine a c).trigOp P =
      hU.calculus ((TrigPoly.eval P).compContinuous e) := fun P => by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [_root_.map_zero, _root_.map_zero, show (0 : ℝ →ᵇ ℂ).compContinuous e = 0 from rfl, _root_.map_zero]
    | add P Q hP hQ =>
      rw [_root_.map_add, hP, hQ, _root_.map_add, ← _root_.map_add]
      rfl
    | single t w =>
      rw [trigOp_single, TrigPoly.eval_single]
      have : (w • TrigPoly.char t).compContinuous e =
          (w * Complex.exp ((c * t : ℝ) * Complex.I)) • TrigPoly.char (a * t) := by
        ext x
        simp only [hedef, BoundedContinuousFunction.compContinuous_apply,
          BoundedContinuousFunction.coe_smul, TrigPoly.char_apply, ContinuousMap.coe_mk,
          smul_eq_mul]
        rw [mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [this, map_smul, calculus_char, smul_smul]
  refine tendsto_nhds_unique ((hU.affine a c).tendsto_trigOp hC hf v) ?_
  simp only [key]
  refine hU.tendsto_calculus (F := fun n => (TrigPoly.eval
    ((TrigPoly.exists_tendsto f).choose n)).compContinuous e) (f := f.compContinuous e) (C := C)
    (fun n => ?_)
    (fun x => hf (e x)) v
  exact (BoundedContinuousFunction.norm_compContinuous_le _ _).trans (hC n)

end UnitaryGroup
