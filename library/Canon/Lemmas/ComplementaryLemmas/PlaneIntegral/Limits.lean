import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.DoublePole
import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.Region

/-!
# Regularised integrals over the plane of products of poles

The integrals of `1 / ((z - s) ^ k (z̄ - t̄) ^ l)` for `k, l ≤ 2` over the part of the disc of
radius `1 / δ` about the origin outside the discs of radius `δ` about finitely many points, as `δ`
tends to zero.
-/

open MeasureTheory Set Real Metric Filter Topology

open scoped ComplexConjugate

noncomputable section

namespace ComplementaryLemmas.PlaneIntegral

variable {P Q : Finset ℂ} {s t : ℂ} {δ : ℝ}

/-- The kernels are integrable where their poles are cut out. -/
theorem integrableOn_kernel_region (k l : ℕ) (c : ℂ) (hs : s ∈ P) (ht : t ∈ P) (hδ : 0 < δ) :
    IntegrableOn (kernel k l s t) (region c P δ) :=
  integrableOn_kernel_of_le k l hδ (isOpen_region c P δ).measurableSet inter_subset_left
    (fun _ hz => (hz.2 s hs).le) fun _ hz => (hz.2 t ht).le

/-- The decay of a shifted inverse power. -/
theorem isBigO_inv_norm_sub_pow (k : ℕ) (a : ℂ) :
    (fun z => (‖z - a‖ ^ (k + 1))⁻¹) =O[Bornology.cobounded ℂ] fun z => ‖z‖⁻¹ := by
  refine Asymptotics.IsBigO.of_bound 2 ?_
  refine hasBasis_cobounded_norm.eventually_iff.2 ⟨2 * ‖a‖ + 2, trivial, fun z hz => ?_⟩
  have h1 : 2 * ‖a‖ + 2 ≤ ‖z‖ := hz
  have h2 := norm_sub_norm_le z a
  have h3 : ‖z‖ / 2 ≤ ‖z - a‖ := by linarith
  have h4 : 1 ≤ ‖z - a‖ := by linarith [norm_nonneg a]
  have h5 : 0 < ‖z‖ := by linarith [norm_nonneg a]
  rw [norm_inv, norm_pow, norm_norm, norm_inv, norm_norm]
  calc (‖z - a‖ ^ (k + 1))⁻¹ ≤ ‖z - a‖⁻¹ := inv_anti₀ (by positivity) (le_self_pow₀ h4 (by simp))
    _ ≤ (‖z‖ / 2)⁻¹ := inv_anti₀ (by positivity) h3
    _ = 2 * ‖z‖⁻¹ := by rw [inv_div, div_eq_mul_inv]

theorem isBigO_kernel (k l : ℕ) (a b : ℂ) :
    kernel (k + 1) (l + 1) a b =O[Bornology.cobounded ℂ] fun z => (‖z‖ ^ 2)⁻¹ := by
  refine Asymptotics.IsBigO.of_norm_left ?_
  simp only [norm_kernel, pow_two, mul_inv]
  exact (isBigO_inv_norm_sub_pow k a).mul (isBigO_inv_norm_sub_pow l b)

theorem region_singleton (s : ℂ) (δ : ℝ) : region s {s} δ = annulus s δ δ⁻¹ := by
  ext z
  simp [region, annulus, dist_eq_norm, and_comm]

/-- With a simple antiholomorphic pole only the first pole has to be cut out. -/
theorem tendsto_kernel_one (k : ℕ) (hs : s ∈ P) (t : ℂ) :
    Tendsto (fun δ => (∫ z in region 0 P δ, kernel (k + 1) 1 s t z) -
      ∫ z in annulus s δ δ⁻¹, kernel (k + 1) 1 s t z) (𝓝[>] 0) (𝓝 0) := by
  simp only [← region_singleton]
  refine tendsto_region (measurable_kernel _ _ s t) (isBigO_kernel k 0 s t)
    (Finset.singleton_subset_iff.2 hs) fun δ hδ => ?_
  rw [region_singleton]
  exact integrableOn_kernel s t hδ δ⁻¹

/-- Small parameters, for the explicit integrals. -/
theorem eventually_small (a : ℝ) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ a < δ⁻¹ ∧ δ < δ⁻¹ := by
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually_gt_atTop a,
    tendsto_inv_nhdsGT_zero.eventually_gt_atTop 1, Ioo_mem_nhdsGT one_pos] with δ h1 h2 h3
  exact ⟨h3.1, h1, h3.2.trans h2⟩

/-- **Two simple poles at different points.** -/
theorem tendsto_one_one (hs : s ∈ P) (hst : s ≠ t) :
    Tendsto (fun δ => (∫ z in region 0 P δ, kernel 1 1 s t z) + ((2 * π * log δ : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((-(2 * π * log ‖s - t‖) : ℝ) : ℂ)) := by
  have h0 : 0 < ‖t - s‖ := norm_pos_iff.2 (sub_ne_zero.2 hst.symm)
  have h := (tendsto_kernel_one 0 hs t).add_const ((-(2 * π * log ‖s - t‖) : ℝ) : ℂ)
  rw [zero_add (Complex.ofReal _)] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h0, eventually_small ‖t - s‖] with δ h1 h2
  rw [setIntegral_kernel_one s t h2.1 (max_le h2.2.2.le h2.2.1.le), max_eq_right h1.2.le,
    log_inv, norm_sub_rev t s]
  push_cast
  ring

/-- **Two simple poles at the same point.** -/
theorem tendsto_one_one_self (hs : s ∈ P) :
    Tendsto (fun δ => (∫ z in region 0 P δ, kernel 1 1 s s z) + ((4 * π * log δ : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_kernel_one 0 hs s).congr' ?_
  filter_upwards [eventually_small 0] with δ h2
  rw [setIntegral_kernel_one s s h2.1 (by simpa using ⟨h2.2.2.le, h2.1.le⟩), sub_self, norm_zero,
    max_eq_left h2.1.le, log_inv]
  push_cast
  ring

/-- **A double and a simple pole.** For `s = t` the limit is zero. -/
theorem tendsto_two_one (hs : s ∈ P) (t : ℂ) :
    Tendsto (fun δ => ∫ z in region 0 P δ, kernel 2 1 s t z) (𝓝[>] 0) (𝓝 (π / (t - s))) := by
  have h1 : Tendsto (fun δ : ℝ => (π / (t - s) : ℂ) - ((π * δ ^ 2 : ℝ) : ℂ) * conj (t - s)) (𝓝[>] 0)
      (𝓝 (π / (t - s))) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have h : Continuous fun δ : ℝ => (π / (t - s) : ℂ) - ((π * δ ^ 2 : ℝ) : ℂ) * conj (t - s) := by
      fun_prop
    simpa using h.tendsto 0
  have h2 := (tendsto_kernel_one 1 hs t).add h1
  rw [zero_add (_ / _)] at h2
  refine h2.congr' ?_
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), t - s = 0 ∨ δ ≤ ‖t - s‖ := by
    by_cases h : t - s = 0
    · exact Eventually.of_forall fun _ => Or.inl h
    · filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.2 h)] with δ hδ using Or.inr hδ.2.le
  filter_upwards [h3, eventually_small ‖t - s‖] with δ h3 h4
  rw [setIntegral_kernel_two s t h4.1 (max_le h4.2.2.le h4.2.1.le), inv_pow, inv_inv]
  rcases h3 with h3 | h3
  · simp [h3]
  · have h5 : t - s ≠ 0 := norm_pos_iff.1 (h4.1.trans_le h3)
    have h6 : conj (t - s) ≠ 0 := (map_ne_zero _).2 h5
    rw [max_eq_right h3]
    push_cast
    rw [← Complex.mul_conj']
    field_simp
    ring

/-- For two double poles the comparison holds up to terms of order `δ ^ 2`. -/
theorem tendsto_kernel_two_two (hs : s ∈ Q) (ht : t ∈ Q) (hQ : Q ⊆ P) :
    Tendsto (fun δ => (∫ z in region 0 P δ, kernel 2 2 s t z) -
      (∫ z in region s Q δ, kernel 2 2 s t z) - ((π * δ ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun δ : ℝ => ((π * δ ^ 2 : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    simpa using (by fun_prop : Continuous fun δ : ℝ => ((π * δ ^ 2 : ℝ) : ℂ)).tendsto 0
  simpa using (tendsto_region (measurable_kernel 2 2 s t) (isBigO_kernel 1 1 s t) hQ fun δ hδ =>
    integrableOn_kernel_region 2 2 s hs ht hδ).sub h1

/-- **Two double poles at different points.** -/
theorem tendsto_two_two (hs : s ∈ P) (ht : t ∈ P) (hst : s ≠ t) :
    Tendsto (fun δ => ∫ z in region 0 P δ, kernel 2 2 s t z) (𝓝[>] 0) (𝓝 0) := by
  have h0 : 0 < ‖t - s‖ / 2 := half_pos (norm_pos_iff.2 (sub_ne_zero.2 hst.symm))
  refine (tendsto_kernel_two_two (s := s) (t := t) (Q := {s, t}) (by simp) (by simp)
    (Finset.insert_subset hs (Finset.singleton_subset_iff.2 ht))).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h0, Ioo_mem_nhdsGT one_pos, eventually_small (‖t - s‖ + 1)]
    with δ h2 h3 h4
  have h5 : region s {s, t} δ = annulus s δ δ⁻¹ \ closedBall t δ := by
    ext z
    simp [region, annulus, dist_eq_norm, and_left_comm, and_assoc]
  rw [h5, setIntegral_kernel_two_two h2.1 (by linarith [h2.2]) (by linarith [h3.2, h4.2.1])]
  push_cast
  field_simp
  ring

/-- **Two double poles at the same point.** -/
theorem tendsto_two_two_self (hs : s ∈ P) :
    Tendsto (fun δ => (∫ z in region 0 P δ, kernel 2 2 s s z) - ((π / δ ^ 2 : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 0) := by
  refine (tendsto_kernel_two_two (s := s) (t := s) (Q := {s}) (by simp) (by simp)
    (Finset.singleton_subset_iff.2 hs)).congr' ?_
  filter_upwards [eventually_small 0] with δ h4
  rw [region_singleton, setIntegral_kernel_self s h4.1 h4.2.2.le, inv_pow, inv_inv]
  push_cast
  ring

end ComplementaryLemmas.PlaneIntegral
