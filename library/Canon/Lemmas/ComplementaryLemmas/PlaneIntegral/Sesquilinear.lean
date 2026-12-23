import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.Limits

/-!
# Regularised integrals of squares of rational functions

The limits of the regularised integrals of `f(z) * conj (g(z))` for sums `f` and `g` of simple poles
and of double poles.
-/

open MeasureTheory Set Real Metric Filter Topology

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.PlaneIntegral

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {P : Finset ℂ} {s : ι → ℂ} {t : κ → ℂ} {δ : ℝ}

/-- A sum of poles of order `k`. -/
def poles (k : ℕ) (c : ι → ℂ) (s : ι → ℂ) (z : ℂ) : ℂ := ∑ i, c i * ((z - s i) ^ k)⁻¹

theorem poles_mul_conj_poles (k l : ℕ) (c : ι → ℂ) (d : κ → ℂ) (z : ℂ) :
    poles k c s z * conj (poles l d t z) =
      ∑ i, ∑ j, c i * conj (d j) * kernel k l (s i) (t j) z := by
  rw [poles, poles, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [kernel, map_mul]
  ring

theorem integrableOn_poles_mul_conj_poles (k l : ℕ) (c : ι → ℂ) (d : κ → ℂ) (hs : ∀ i, s i ∈ P)
    (ht : ∀ j, t j ∈ P) (hδ : 0 < δ) :
    IntegrableOn (fun z => poles k c s z * conj (poles l d t z)) (region 0 P δ) := by
  simp only [poles_mul_conj_poles]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (integrableOn_kernel_region k l 0 (hs i) (ht j) hδ).const_mul _

theorem setIntegral_poles_mul_conj_poles (k l : ℕ) (c : ι → ℂ) (d : κ → ℂ) (hs : ∀ i, s i ∈ P)
    (ht : ∀ j, t j ∈ P) (hδ : 0 < δ) :
    ∫ z in region 0 P δ, poles k c s z * conj (poles l d t z) =
      ∑ i, ∑ j, c i * conj (d j) * ∫ z in region 0 P δ, kernel k l (s i) (t j) z := by
  have h := fun i j => (integrableOn_kernel_region k l 0 (hs i) (ht j) hδ).const_mul
    (c i * conj (d j))
  simp only [poles_mul_conj_poles]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => h i j]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

/-- Limits of regularised integrals, from those of the products of two poles. -/
theorem tendsto_poles {k l : ℕ} {c : ι → ℂ} {d : κ → ℂ} (hs : ∀ i, s i ∈ P) (ht : ∀ j, t j ∈ P)
    {f : ι → κ → ℝ → ℂ} {I : ι → κ → ℂ}
    (h : ∀ i j, Tendsto (fun δ => (∫ z in region 0 P δ, kernel k l (s i) (t j) z) + f i j δ)
      (𝓝[>] 0) (𝓝 (I i j))) :
    Tendsto (fun δ => (∫ z in region 0 P δ, poles k c s z * conj (poles l d t z)) +
      ∑ i, ∑ j, c i * conj (d j) * f i j δ) (𝓝[>] 0) (𝓝 (∑ i, ∑ j, c i * conj (d j) * I i j)) := by
  have h1 := tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ =>
    (h i j).const_mul (c i * conj (d j))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  rw [setIntegral_poles_mul_conj_poles k l c d hs ht hδ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => mul_add _ _ _

/-- **Two sums of simple poles at the same points.** -/
theorem tendsto_poles_one_one (c d : ι → ℂ) (hs : Function.Injective s) (hP : ∀ i, s i ∈ P) :
    Tendsto (fun δ => (∫ z in region 0 P δ, poles 1 c s z * conj (poles 1 d s z)) +
      ((∑ i, c i) * conj (∑ i, d i) + ∑ i, c i * conj (d i)) * ((2 * π * log δ : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (-(2 * π * ∑ i, ∑ j, c i * conj (d j) * ((log ‖s i - s j‖ : ℝ) : ℂ)))) := by
  classical
  have h := tendsto_poles (c := c) (d := d) (k := 1) (l := 1) hP hP
    (f := fun i j δ => (1 + if i = j then 1 else 0) * ((2 * π * log δ : ℝ) : ℂ))
    (I := fun i j => ((-(2 * π * log ‖s i - s j‖) : ℝ) : ℂ)) fun i j => ?_
  · have h1 : ∀ x : ℂ, ∑ i, ∑ j, c i * conj (d j) * ((1 + if i = j then 1 else 0) * x) =
        ((∑ i, c i) * conj (∑ i, d i) + ∑ i, c i * conj (d i)) * x := fun x => by
      simp only [← mul_assoc, mul_add, mul_one, mul_ite, mul_zero, ← Finset.sum_mul,
        Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, map_sum,
        Finset.sum_mul_sum]
    have h2 : ∑ i, ∑ j, c i * conj (d j) * ((-(2 * π * log ‖s i - s j‖) : ℝ) : ℂ) =
        -(2 * π * ∑ i, ∑ j, c i * conj (d j) * ((log ‖s i - s j‖ : ℝ) : ℂ)) := by
      simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simpa only [h1, h2] using h
  · rcases eq_or_ne i j with rfl | hij
    · have h1 := tendsto_one_one_self (hP i)
      simp only [sub_self, norm_zero, log_zero, mul_zero, neg_zero, Complex.ofReal_zero, if_true]
      refine h1.congr fun δ => ?_
      push_cast
      ring
    · simpa [hij] using tendsto_one_one (hP i) (hs.ne hij)

/-- **A sum of double poles and a sum of simple poles.** -/
theorem tendsto_poles_two_one (c : ι → ℂ) (d : κ → ℂ) (hs : ∀ i, s i ∈ P) (ht : ∀ j, t j ∈ P) :
    Tendsto (fun δ => ∫ z in region 0 P δ, poles 2 c s z * conj (poles 1 d t z)) (𝓝[>] 0)
      (𝓝 (-(π * ∑ i, c i * ∑ j, conj (d j) / (s i - t j)))) := by
  have h := tendsto_poles (c := c) (d := d) (k := 2) (l := 1) hs ht (f := fun _ _ _ => 0)
    (I := fun i j => π / (t j - s i)) fun i j => by simpa using tendsto_two_one (hs i) (t j)
  have h1 : ∑ i, ∑ j, c i * conj (d j) * (π / (t j - s i)) =
      -(π * ∑ i, c i * ∑ j, conj (d j) / (s i - t j)) := by
    simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← neg_sub (s i), div_neg]
    ring
  simpa only [h1, mul_zero, Finset.sum_const_zero, add_zero] using h

/-- **A sum of simple poles and a sum of double poles.** -/
theorem tendsto_poles_one_two (c : ι → ℂ) (d : κ → ℂ) (hs : ∀ i, s i ∈ P) (ht : ∀ j, t j ∈ P) :
    Tendsto (fun δ => ∫ z in region 0 P δ, poles 1 c s z * conj (poles 2 d t z)) (𝓝[>] 0)
      (𝓝 (-(π * ∑ j, conj (d j) * ∑ i, c i / conj (t j - s i)))) := by
  have h := (Complex.continuous_conj.tendsto _).comp (tendsto_poles_two_one d c ht hs)
  simp only [map_neg, map_mul, map_sum, map_div₀, Complex.conj_conj, Complex.conj_ofReal] at h
  refine h.congr fun δ => ?_
  rw [Function.comp_apply, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [map_mul, Complex.conj_conj]
  exact mul_comm _ _

/-- **Two sums of double poles at the same points.** -/
theorem tendsto_poles_two_two (c d : ι → ℂ) (hs : Function.Injective s) (hP : ∀ i, s i ∈ P) :
    Tendsto (fun δ => (∫ z in region 0 P δ, poles 2 c s z * conj (poles 2 d s z)) -
      (∑ i, c i * conj (d i)) * ((π / δ ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  classical
  have h := tendsto_poles (c := c) (d := d) (k := 2) (l := 2) hP hP
    (f := fun i j δ => if i = j then -((π / δ ^ 2 : ℝ) : ℂ) else 0) (I := fun _ _ => 0)
    fun i j => ?_
  · simpa only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_neg,
      Finset.sum_neg_distrib, ← Finset.sum_mul, ← sub_eq_add_neg, Finset.sum_const_zero] using h
  · rcases eq_or_ne i j with rfl | hij
    · simpa [sub_eq_add_neg] using tendsto_two_two_self (hP i)
    · simpa [hij] using tendsto_two_two (hP i) (hP j) (hs.ne hij)

end ComplementaryLemmas.PlaneIntegral
