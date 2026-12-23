import Canon.Lemmas.ComplementaryLemmas.FockSpace.SecondQuantisation
import Canon.Lemmas.KTheory.FHT.Trivialisation.Intertwiners
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi

/-!
# The momentum of many bosons

The states of one boson are square integrable functions on a space of points that have a momentum.
Then every state of the bosonic Fock space has a distribution of the total momentum, the sum of the
momenta of the bosons. The total momentum lies in every cone that has the momentum of one boson.

## Main results

* `ComplementaryLemmas.FockSpace.exists_measure_inner_secondQuantisation`: the distribution of the total
  momentum.
-/

open MeasureTheory
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.FockSpace

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

/-- The configurations of finitely many numbered points. -/
private abbrev Configuration (X : Type*) : Type _ := Σ n, Fin n → X

/-- The configurations of `n` numbered points. -/
private abbrev points (n : ℕ) (x : Fin n → X) : Configuration X := ⟨n, x⟩

/-- The measure on the configurations of finitely many numbered points. -/
private def measure : Measure (Configuration X) :=
  .sum fun n => (Measure.pi fun _ : Fin n => μ).map (points n)

private theorem measurable_configuration {E : Type*} [MeasurableSpace E] {F : Configuration X → E}
    (h : ∀ n, Measurable fun x => F (points n x)) : Measurable F := fun _ hs =>
  MeasurableSpace.measurableSet_iInf.2 fun n => h n hs

private theorem measurable_points (n : ℕ) : Measurable (points n : (Fin n → X) → _) :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs n

private theorem integral_configuration {F : Configuration X → ℂ} {n : ℕ} (hF : Measurable F)
    (h : ∀ m x, m ≠ n → F (points m x) = 0)
    (hi : Integrable (fun x => F (points n x)) (Measure.pi fun _ : Fin n => μ)) :
    Integrable F (measure μ) ∧
      ∫ x, F x ∂measure μ = ∫ x, F (points n x) ∂Measure.pi fun _ : Fin n => μ := by
  have h₀ (m : ℕ) (hm : m ≠ n) : (fun x => F (points m x)) = 0 := funext fun x => h m x hm
  have e (m : ℕ) : Integrable F ((Measure.pi fun _ : Fin m => μ).map (points m)) := by
    refine (integrable_map_measure hF.aestronglyMeasurable (measurable_points m).aemeasurable).2 ?_
    by_cases hm : m = n
    · exact hm ▸ hi
    · rw [show F ∘ points m = 0 from h₀ m hm]
      exact integrable_zero _ _ _
  have e' : Integrable F (measure μ) := by
    refine integrable_sum_measure e (summable_of_ne_finset_zero (s := {n}) fun m hm => ?_)
    rw [integral_map (measurable_points m).aemeasurable hF.norm.aestronglyMeasurable]
    simp [h m _ (by simpa using hm)]
  refine ⟨e', ?_⟩
  rw [measure, integral_sum_measure e', tsum_eq_single n fun m hm => ?_,
    integral_map (measurable_points n).aemeasurable hF.aestronglyMeasurable]
  rw [integral_map (measurable_points m).aemeasurable hF.aestronglyMeasurable]
  simp [h m _ hm]

/-- The wave function of `n` bosons that are all in the state `v`. -/
private def wave (n : ℕ) (v : X → ℂ) (x : Configuration X) : ℂ :=
  if x.1 = n then √n.factorial * ∏ i, v (x.2 i) else 0

private theorem measurable_wave (n : ℕ) {v : X → ℂ} (hv : Measurable v) :
    Measurable (wave n v) := by
  refine measurable_configuration fun m => ?_
  by_cases h : m = n
  · simp only [wave, h, if_true]
    exact (Finset.univ.measurable_fun_prod fun i _ => hv.comp (measurable_pi_apply i)).const_mul _
  · simp only [wave, h, if_false]
    exact measurable_const

variable [SigmaFinite μ]

private theorem integral_wave (m n : ℕ) {v w : X → ℂ} (hv : Measurable v) (hw : Measurable w)
    (h : Integrable (fun x => ⟪v x, w x⟫_ℂ) μ) :
    Integrable (fun x => ⟪wave m v x, wave n w x⟫_ℂ) (measure μ) ∧
      ∫ x, ⟪wave m v x, wave n w x⟫_ℂ ∂measure μ =
        if m = n then m.factorial * (∫ x, ⟪v x, w x⟫_ℂ ∂μ) ^ m else 0 := by
  have hm : Measurable fun x => ⟪wave m v x, wave n w x⟫_ℂ :=
    (measurable_wave m hv).inner (measurable_wave n hw)
  by_cases hmn : m = n
  · subst hmn
    have e (x : Fin m → X) : ⟪wave m v (points m x), wave m w (points m x)⟫_ℂ =
        m.factorial * ∏ i, ⟪v (x i), w (x i)⟫_ℂ := by
      have : (√m.factorial * √m.factorial : ℂ) = m.factorial := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
      simp only [wave, if_true, RCLike.inner_apply, map_mul, Complex.conj_ofReal, map_prod,
        Finset.prod_mul_distrib]
      linear_combination (∏ i, conj (v (x i))) * (∏ i, w (x i)) * this
    have := integral_configuration μ (n := m) hm (fun k x hk => by simp [wave, hk])
      (by simpa only [e] using (Integrable.fintype_prod fun _ => h).const_mul _)
    refine ⟨this.1, this.2.trans ?_⟩
    simp only [e, if_true, integral_const_mul]
    rw [integral_fintype_prod_eq_pow (fun x => ⟪v x, w x⟫_ℂ), Fintype.card_fin]
  · have e : (fun x => ⟪wave m v x, wave n w x⟫_ℂ) = 0 := funext fun x => by
      by_cases hx : x.1 = m
      · simp [wave, show x.1 ≠ n from fun h => hmn (hx.symm.trans h)]
      · simp [wave, hx]
    rw [e, if_neg hmn]
    exact ⟨integrable_zero _ _ _, integral_zero _ _⟩

private theorem memLp_wave (n : ℕ) (v : Lp ℂ 2 μ) : MemLp (wave n v) 2 (measure μ) := by
  have hv := (Lp.stronglyMeasurable v).measurable
  refine (memLp_two_iff_integrable_sq_norm (measurable_wave n hv).aestronglyMeasurable).2 ?_
  refine (integral_wave μ n n hv hv (L2.integrable_inner v v)).1.norm.congr (.of_forall fun x => ?_)
  simp only [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]

/-- The wave function of a power. -/
private def waveLp (y : ℕ × Lp ℂ 2 μ) : Lp ℂ 2 (measure μ) := (memLp_wave μ y.1 y.2).toLp

private theorem exists_isometry : ∃ J : Fock (Lp ℂ 2 μ) →ₗᵢ[ℂ] Lp ℂ 2 (measure μ),
    ∀ y : ℕ × Lp ℂ 2 μ, J (power y.1 y.2) = waveLp μ y := by
  refine KTheory.exists_linearIsometry_of_inner_eq _ _
    (Submodule.dense_iff_topologicalClosure_eq_top.1 dense_domain) fun y z => ?_
  rw [inner_power, L2.inner_def, L2.inner_def, ← (integral_wave μ y.1 z.1
    (Lp.stronglyMeasurable y.2).measurable (Lp.stronglyMeasurable z.2).measurable
      (L2.integrable_inner y.2 z.2)).2]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_wave μ y.1 y.2).coeFn_toLp, (memLp_wave μ z.1 z.2).coeFn_toLp]
    with x hy hz
  rw [waveLp, waveLp, hy, hz]

variable {W : Type*} [AddCommMonoid W] {p : X → W}

private theorem coe_map_sum (c : AddChar W Circle) {n : ℕ} (f : Fin n → W) :
    (c (∑ i, f i) : ℂ) = ∏ i, (c (f i) : ℂ) :=
  (congrArg (Circle.coeHom.comp c.toMonoidHom) (ofAdd_sum Finset.univ f)).trans
    (map_prod (Circle.coeHom.comp c.toMonoidHom) (fun i => .ofAdd (f i)) Finset.univ)

/-- The total momentum of a configuration. -/
private def total (p : X → W) (x : Configuration X) : W := ∑ i, p (x.2 i)

variable [MeasurableSpace W] [MeasurableAdd₂ W]

private theorem measurable_total (hp : Measurable p) : Measurable (total p) :=
  measurable_configuration fun _ =>
    Finset.univ.measurable_fun_sum fun i _ => hp.comp (measurable_pi_apply i)

private theorem wave_map (hp : Measurable p) {c : AddChar W Circle}
    (hc : Measurable fun q => (c q : ℂ)) {v w : X → ℂ} (hv : Measurable v) (hw : Measurable w)
    (h : w =ᵐ[μ] fun x => c (p x) * v x) (n : ℕ) :
    wave n w =ᵐ[measure μ] fun x => c (total p x) * wave n v x := by
  refine Measure.ae_sum_iff.2 fun m => (ae_map_iff (measurable_points m).aemeasurable
    (measurableSet_eq_fun (measurable_wave n hw)
      ((hc.comp (measurable_total hp)).mul (measurable_wave n hv)))).2 ?_
  filter_upwards [ae_all_iff.2 fun i : Fin m =>
    (Measure.tendsto_eval_ae_ae (μ := fun _ => μ) (i := i)).eventually h] with x hx
  by_cases hm : m = n
  · have hx' : ∏ i, w (x i) = (∏ i, (c (p (x i)) : ℂ)) * ∏ i, v (x i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hx i
    simp only [wave, hm, if_true, hx', Pi.mul_apply, Function.comp_apply, total, coe_map_sum]
    ring
  · simp [wave, hm]

private theorem isometry_secondQuantisation {J : Fock (Lp ℂ 2 μ) →ₗᵢ[ℂ] Lp ℂ 2 (measure μ)}
    (hJ : ∀ y : ℕ × Lp ℂ 2 μ, J (power y.1 y.2) = waveLp μ y) (hp : Measurable p)
    {c : AddChar W Circle} (hc : Measurable fun q => (c q : ℂ)) {U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ}
    (hU : ∀ v, U v =ᵐ[μ] fun x => c (p x) * v x) (ψ : Fock (Lp ℂ 2 μ)) :
    J (secondQuantisation U ψ) =ᵐ[measure μ] fun x => c (total p x) * J ψ x := by
  have hb : MemLp (fun x => (c (total p x) : ℂ)) ∞ (measure μ) :=
    memLp_top_of_bound (hc.comp (measurable_total hp)).aestronglyMeasurable 1
      (.of_forall fun x => (Circle.norm_coe _).le)
  let T : Lp ℂ 2 (measure μ) →L[ℂ] Lp ℂ 2 (measure μ) :=
    (ContinuousLinearMap.mul ℂ ℂ).holderL (measure μ) ∞ 2 2 hb.toLp
  have hT (f : Lp ℂ 2 (measure μ)) : T f =ᵐ[measure μ] fun x => c (total p x) * f x := by
    filter_upwards [(ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) hb.toLp f, hb.coeFn_toLp]
      with x h h'
    exact h.trans (by rw [ContinuousLinearMap.mul_apply', h'])
  have hJT : J (secondQuantisation U ψ) = T (J ψ) := by
    refine dense_domain.induction (P := fun ψ => J (secondQuantisation U ψ) = T (J ψ))
      (fun φ hφ => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) ψ
    refine eqOn_domain (S := J.toLinearMap ∘ₗ (secondQuantisation U).toLinearEquiv.toLinearMap)
      (T := T.toLinearMap ∘ₗ J.toLinearMap) (fun n v => ?_) hφ
    change J (secondQuantisation U (power n v)) = T (J (power n v))
    rw [secondQuantisation_power, hJ (n, U v), hJ (n, v)]
    refine Lp.ext ?_
    filter_upwards [(memLp_wave μ n (U v)).coeFn_toLp, (memLp_wave μ n v).coeFn_toLp,
      hT (waveLp μ (n, v)), wave_map μ hp hc (Lp.stronglyMeasurable v).measurable
        (Lp.stronglyMeasurable (U v)).measurable (hU v) n] with x h₁ h₂ h₃ h₄
    rw [h₃, waveLp, waveLp, h₁, h₂, h₄]
  exact hJT ▸ hT (J ψ)

/-- **The distribution of the total momentum.** Every state of the Fock space has one. It lies in
every cone in which the momentum of one boson lies, and operators that multiply the states of one
boson by a character of its momentum act through the same character of the total momentum. -/
theorem exists_measure_inner_secondQuantisation (hp : Measurable p) (ψ : Fock (Lp ℂ 2 μ)) :
    ∃ ν : Measure W, IsFiniteMeasure ν ∧
      (∀ C : AddSubmonoid W, MeasurableSet (C : Set W) → (∀ᵐ x ∂μ, p x ∈ C) →
        ν (C : Set W)ᶜ = 0) ∧
      ∀ (c : AddChar W Circle) (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ), Measurable (fun q => (c q : ℂ)) →
        (∀ v, U v =ᵐ[μ] fun x => c (p x) * v x) →
          ⟪ψ, secondQuantisation U ψ⟫_ℂ = ∫ q, (c q : ℂ) ∂ν := by
  obtain ⟨J, hJ⟩ := exists_isometry μ
  let ρ (x : Configuration X) : ℝ≥0 := ‖J ψ x‖₊ ^ 2
  have hρ : Measurable ρ := (Lp.stronglyMeasurable (J ψ)).measurable.nnnorm.pow_const 2
  have ht : Measurable (total p) := measurable_total hp
  have : IsFiniteMeasure ((measure μ).withDensity fun x => ρ x) := by
    refine isFiniteMeasure_withDensity ?_
    have h := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (J ψ))).1
      (Lp.memLp (J ψ))).2.ne
    simpa only [ρ, enorm_pow, enorm_norm, ENNReal.coe_pow, ← enorm_eq_nnnorm] using h
  refine ⟨((measure μ).withDensity fun x => ρ x).map (total p), inferInstance,
    fun C hC hpC => ?_, fun c U hc hU => ?_⟩
  · rw [Measure.map_apply ht hC.compl]
    refine withDensity_absolutelyContinuous _ _ (?_ : ∀ᵐ x ∂measure μ, total p x ∈ C)
    refine Measure.ae_sum_iff.2 fun m =>
      (ae_map_iff (measurable_points m).aemeasurable (ht hC)).2 ?_
    filter_upwards [ae_all_iff.2 fun i : Fin m =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ => μ) (i := i)).eventually hpC] with x hx
    exact sum_mem fun i _ => hx i
  · rw [integral_map ht.aemeasurable hc.aestronglyMeasurable,
      integral_withDensity_eq_integral_smul hρ, ← J.inner_map_map, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [isometry_secondQuantisation μ hJ hp hc hU ψ] with x hx
    rw [hx, RCLike.inner_apply, mul_assoc, RCLike.mul_conj, NNReal.smul_def, Complex.real_smul,
      mul_comm]
    simp [ρ]

end ComplementaryLemmas.FockSpace
