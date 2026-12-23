/-
Tests for the potentials of multidifferentials.
-/
import Canon.Analysis.Complex.TopologicalRecursion.Potential
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Tests for potentials

* monomials are integrated to monomials, in each variable separately;
* constants, the case of no variables, and the vanishing on the axes;
* a value that differs from that of the integrand;
* another starting point: in one variable it adds a constant, in several it adds terms that
  omit a variable, so the choice of `0` is harmless;
* in one variable a primitive of the integrand, and in several the iterated integral, whatever
  the order of the variables.
-/

namespace TopologicalRecursion.PotentialSanity

open MeasureTheory

/-- The integral of a monomial: every exponent rises by one and divides. -/
theorem potential_monomial {h : ℕ} (k : Fin h → ℕ) (s : Fin h → ℂ) :
    potential (fun p => ∏ i, p i ^ k i) s = ∏ i, s i ^ (k i + 1) / (k i + 1) := by
  have h1 : ∀ i, ∫ x in Set.Icc (0 : ℝ) 1, ((x : ℂ) * s i) ^ k i = s i ^ k i / (k i + 1) :=
    fun i => by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
      simp only [mul_pow, ← Complex.ofReal_pow]
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, integral_pow]
      simp
      ring
  rw [potential, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  beta_reduce
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => ((x : ℂ) * s i) ^ k i),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [Pi.zero_apply, Pi.one_apply, h1 i, pow_succ]
    ring

/-- A constant in any number of variables gives the product of the variables. -/
theorem potential_one {h : ℕ} (s : Fin h → ℂ) : potential (fun _ => 1) s = ∏ i, s i := by
  simpa using potential_monomial (fun _ => 0) s

/-- In one variable the integral of `p` is `s² / 2`. -/
theorem potential_linear (s : Fin 1 → ℂ) : potential (fun p => p 0) s = s 0 ^ 2 / 2 := by
  have := potential_monomial (fun _ : Fin 1 => 1) s
  norm_num at this
  exact this

/-- With no variables it is the value of the function. -/
theorem potential_empty (f : (Fin 0 → ℂ) → ℂ) (s : Fin 0 → ℂ) : potential f s = f s := by
  have hf : ∀ t : Fin 0 → ℝ, f (fun i => (t i : ℂ) * s i) = f s := fun t =>
    congrArg f (funext fun i => i.elim0)
  simp [potential, hf, Measure.real]

/-- The potential vanishes when a variable is `0`. -/
theorem potential_eq_zero {h : ℕ} (f : (Fin h → ℂ) → ℂ) {s : Fin h → ℂ} {i : Fin h}
    (hi : s i = 0) : potential f s = 0 := by
  rw [potential, Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]

/-- The potential is not the integrand. -/
theorem potential_linear_ne : potential (fun p : Fin 1 → ℂ => p 0) (fun _ => 1) ≠ 1 := by
  rw [potential_linear]
  norm_num

/-- In one variable the integral of a polynomial power between any two points. -/
theorem mul_integral_pow (k : ℕ) (b s : ℂ) :
    (s - b) * ∫ t in (0 : ℝ)..1, (b + (t : ℂ) * (s - b)) ^ k =
      s ^ (k + 1) / (k + 1) - b ^ (k + 1) / (k + 1) := by
  have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun t : ℝ => (b + (t : ℂ) * (s - b)) ^ (k + 1) / (k + 1))
      ((b + (t : ℂ) * (s - b)) ^ k * (s - b)) t := fun t _ => by
    have h1 : HasDerivAt (fun w : ℂ => (b + w * (s - b)) ^ (k + 1) / (k + 1))
        ((b + (t : ℂ) * (s - b)) ^ k * (s - b)) (t : ℂ) := by
      refine (((((hasDerivAt_id' (t : ℂ)).mul_const (s - b)).const_add b).fun_pow
        (k + 1)).div_const _).congr_deriv ?_
      field_simp
      push_cast
      ring
    exact h1.comp_ofReal
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
  rw [intervalIntegral.integral_mul_const, mul_comm] at h
  simpa using h

/-- Started at another point `b`, the integral of a monomial is the potential plus terms that
each omit a variable: the sum over the sets `J` of variables kept at `s`, the others at `b`, with
signs, in which all variables give the potential itself. -/
theorem potential_basePoint {h : ℕ} (k : Fin h → ℕ) (b s : Fin h → ℂ) :
    ((∏ i, (s i - b i)) * ∫ t in Set.Icc (0 : Fin h → ℝ) 1,
        ∏ i, (b i + (t i : ℂ) * (s i - b i)) ^ k i) =
      ∑ J ∈ (Finset.univ : Finset (Fin h)).powerset,
        (-1) ^ (Finset.univ \ J).card *
          potential (fun p => ∏ i, p i ^ k i) (J.piecewise s b) := by
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun i (x : ℝ) => (b i + (x : ℂ) * (s i - b i)) ^ k i),
    ← Finset.prod_mul_distrib]
  have h1 : ∀ i, (s i - b i) * ∫ x in Set.Icc ((0 : Fin h → ℝ) i) ((1 : Fin h → ℝ) i),
      (b i + (x : ℂ) * (s i - b i)) ^ k i =
        s i ^ (k i + 1) / (k i + 1) + -(b i ^ (k i + 1) / (k i + 1)) := fun i => by
    rw [Pi.zero_apply, Pi.one_apply, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, mul_integral_pow, sub_eq_add_neg]
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  have hg : ∀ i, J.piecewise s b i ^ (k i + 1) / ((k i : ℂ) + 1) = J.piecewise
      (fun i => s i ^ (k i + 1) / (k i + 1)) (fun i => b i ^ (k i + 1) / (k i + 1)) i :=
    fun i => by by_cases hi : i ∈ J <;> simp [hi]
  rw [potential_monomial, Finset.prod_congr rfl fun i _ => hg i, Finset.prod_piecewise,
    Finset.univ_inter, Finset.prod_neg]
  ring

/-- In one variable another starting point adds a constant, for every entire integrand. -/
theorem potential_basePoint_one {f : ℂ → ℂ} (hf : Differentiable ℂ f) (b s : ℂ) :
    (s - b) * ∫ t in (0 : ℝ)..1, f (b + (t : ℂ) * (s - b)) =
      potential (fun p : Fin 1 → ℂ => f (p 0)) (fun _ => s) -
        potential (fun p : Fin 1 → ℂ => f (p 0)) (fun _ => b) := by
  obtain ⟨G, hG⟩ := (hf.differentiableOn (s := Metric.ball 0 (‖b‖ + ‖s‖ + 1))).isExactOn_ball
  have hseg : ∀ {a c : ℂ}, ‖a‖ ≤ ‖b‖ + ‖s‖ → ‖c‖ ≤ ‖b‖ + ‖s‖ →
      (c - a) * ∫ t in (0 : ℝ)..1, f (a + (t : ℂ) * (c - a)) = G c - G a := fun {a c} ha hc => by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => G (a + (t : ℂ) * (c - a)))
        (f (a + (t : ℂ) * (c - a)) * (c - a)) t := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hm : a + (t : ℂ) * (c - a) ∈ Metric.ball (0 : ℂ) (‖b‖ + ‖s‖ + 1) := by
        rw [mem_ball_zero_iff, show a + (t : ℂ) * (c - a) = (1 - (t : ℂ)) * a + (t : ℂ) * c by ring]
        refine lt_of_le_of_lt (norm_add_le _ _) ?_
        rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht.1,
          abs_of_nonneg (sub_nonneg.2 ht.2)]
        nlinarith [norm_nonneg a, norm_nonneg c, ht.1, ht.2]
      exact ((hG _ hm).comp (t : ℂ) (h := fun w => a + w * (c - a))
        (by simpa using ((hasDerivAt_id (t : ℂ)).mul_const (c - a)).const_add a)).comp_ofReal
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hf.continuous.comp (by fun_prop)).mul continuous_const).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_mul_const, mul_comm] at h
    simpa using h
  have hp : ∀ c : ℂ, ‖c‖ ≤ ‖b‖ + ‖s‖ →
      potential (fun p : Fin 1 → ℂ => f (p 0)) (fun _ => c) = G c - G 0 := fun c hc => by
    rw [← hseg (by simp; positivity) hc, potential, ← Set.pi_univ_Icc, volume_pi,
      Measure.restrict_pi_pi]
    beta_reduce
    have h1 := integral_fintype_prod_eq_prod (μ := fun i : Fin 1 => volume.restrict
      (Set.Icc ((0 : Fin 1 → ℝ) i) ((1 : Fin 1 → ℝ) i))) fun (_ : Fin 1) (x : ℝ) => f ((x : ℂ) * c)
    simp only [Fin.prod_univ_one] at h1
    rw [h1, Fin.prod_univ_one, Pi.zero_apply, Pi.one_apply, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simp
  rw [hp s (by linarith [norm_nonneg b]), hp b (by linarith [norm_nonneg s]),
    hseg (by linarith [norm_nonneg s]) (by linarith [norm_nonneg b])]
  ring

/-- In one variable the potential is an integral over an interval. -/
theorem potential_one_variable (f : ℂ → ℂ) (s : ℂ) :
    potential (fun p : Fin 1 → ℂ => f (p 0)) (fun _ => s) =
      s * ∫ t in (0 : ℝ)..1, f ((t : ℂ) * s) := by
  rw [potential, ← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi]
  beta_reduce
  have h1 := integral_fintype_prod_eq_prod (μ := fun i : Fin 1 => volume.restrict
    (Set.Icc ((0 : Fin 1 → ℝ) i) ((1 : Fin 1 → ℝ) i))) fun (_ : Fin 1) (x : ℝ) => f ((x : ℂ) * s)
  simp only [Fin.prod_univ_one] at h1
  rw [h1, Fin.prod_univ_one, Pi.zero_apply, Pi.one_apply, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]

/-- In one variable the potential is a primitive of the integrand. -/
theorem hasDerivAt_potential {f : ℂ → ℂ} (hf : Differentiable ℂ f) (b : ℂ) :
    HasDerivAt (fun s => potential (fun p : Fin 1 → ℂ => f (p 0)) (fun _ => s)) (f b) b := by
  have hf' := hf.continuous
  have hc : Continuous fun s : ℂ => ∫ t in (0 : ℝ)..1, f (b + (t : ℂ) * (s - b)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have h := (hc.tendsto b).mono_left (nhdsWithin_le_nhds (s := {b}ᶜ))
  simp only [sub_self, mul_zero, add_zero, intervalIntegral.integral_const, sub_zero,
    one_smul] at h
  refine hasDerivAt_iff_tendsto_slope.2 (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [slope_def_field, ← potential_basePoint_one hf b s, mul_div_cancel_left₀]
  exact sub_ne_zero.2 hs

/-- The integrals over the single variables may be done one after another, in any order: the
potential in `h + 1` variables is the potential in the variable `i` of the potential in the
others. -/
theorem potential_succAbove {h : ℕ} {f : (Fin (h + 1) → ℂ) → ℂ} (hf : Continuous f)
    (i : Fin (h + 1)) (s : Fin (h + 1) → ℂ) :
    potential f s = potential (fun p : Fin 1 → ℂ =>
      potential (fun q => f (i.insertNth (p 0) q)) (fun j => s (i.succAbove j)))
        (fun _ => s i) := by
  rw [potential_one_variable (fun z =>
    potential (fun q => f (i.insertNth z q)) (fun j => s (i.succAbove j))) (s i)]
  set e : ℝ × (Fin h → ℝ) ≃ᵐ (Fin (h + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (h + 1) => ℝ) i).symm _
  have heI : e ⁻¹' Set.Icc 0 1 = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin h → ℝ) 1 :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Set.Icc_prod_eq _ _)
  have hc : Continuous fun t : Fin (h + 1) → ℝ => f fun j => (t j : ℂ) * s j := by fun_prop
  have he : ∀ (x : ℝ) (y : Fin h → ℝ), (fun j => (e (x, y) j : ℂ) * s j) =
      i.insertNth ((x : ℂ) * s i) fun j => (y j : ℂ) * s (i.succAbove j) := fun x y => by
    refine (Fin.insertNth_eq_iff.2 ⟨?_, funext fun j => ?_⟩).symm
    · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
    · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.removeNth]
  rw [potential, ← hem.map_eq, setIntegral_map_equiv, heI, Measure.volume_eq_prod,
    setIntegral_prod]
  · simp only [he, potential]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      Fin.prod_univ_succAbove s i, intervalIntegral.integral_const_mul]
    ring
  · rw [← Measure.volume_eq_prod, ← heI]
    exact (hem.integrableOn_comp_preimage e.measurableEmbedding).2
      (hc.continuousOn.integrableOn_compact isCompact_Icc)

end TopologicalRecursion.PotentialSanity
