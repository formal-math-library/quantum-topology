import Canon.Lemmas.ComplementaryLemmas.PlaneIntegral.Kernel

/-!
# Integrals over the plane without small discs and without a neighbourhood of infinity

The limit of such integrals does not depend on the centre of the large disc, nor on small discs
taken out about points near which the integrand is integrable.
-/

open MeasureTheory Set Real Metric Filter Topology

noncomputable section

namespace ComplementaryLemmas.PlaneIntegral

variable {f : ℂ → ℂ} {P Q : Finset ℂ} {c s : ℂ} {δ : ℝ}

/-- Two families of sets have the same limit of integrals if the norm of the integrand has vanishing
integral over a family containing their differences. -/
theorem tendsto_setIntegral_sub {l : Filter ℝ} {S T U : ℝ → Set ℂ} (hS : ∀ δ, MeasurableSet (S δ))
    (hT : ∀ δ, MeasurableSet (T δ)) (hfS : ∀ᶠ δ in l, IntegrableOn f (S δ))
    (hfT : ∀ᶠ δ in l, IntegrableOn f (T δ)) (hfU : ∀ᶠ δ in l, IntegrableOn f (U δ))
    (hST : ∀ᶠ δ in l, S δ \ T δ ⊆ U δ) (hTS : ∀ᶠ δ in l, T δ \ S δ ⊆ U δ)
    (h : Tendsto (fun δ => ∫ z in U δ, ‖f z‖) l (𝓝 0)) :
    Tendsto (fun δ => (∫ z in S δ, f z) - ∫ z in T δ, f z) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using h.const_mul 2)
  filter_upwards [hfS, hfT, hfU, hST, hTS] with δ hfS hfT hfU hST hTS
  have h1 := integral_inter_add_sdiff (hT δ) hfS
  have h2 := integral_inter_add_sdiff (hS δ) hfT
  have key : ∀ A ⊆ U δ, ‖∫ z in A, f z‖ ≤ ∫ z in U δ, ‖f z‖ := fun A hA =>
    (norm_integral_le_integral_norm _).trans (setIntegral_mono_set hfU.norm
      (Eventually.of_forall fun z => norm_nonneg _) hA.eventuallyLE)
  rw [← h1, ← h2, inter_comm, add_sub_add_left_eq_sub, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (key _ hST) (key _ hTS))

/-- The open disc of radius `1 / δ` about `c` without the closed discs of radius `δ` about the
points of `P`. -/
def region (c : ℂ) (P : Finset ℂ) (δ : ℝ) : Set ℂ := ball c δ⁻¹ ∩ {z | ∀ p ∈ P, δ < ‖z - p‖}

theorem isOpen_region (c : ℂ) (P : Finset ℂ) (δ : ℝ) : IsOpen (region c P δ) := by
  have h : {z : ℂ | ∀ p ∈ P, δ < ‖z - p‖} = ⋂ p ∈ P, {z | δ < ‖z - p‖} := by
    ext z
    simp
  rw [region, h]
  exact isOpen_ball.inter (isOpen_biInter_finset fun p _ =>
    isOpen_lt continuous_const (by fun_prop))

theorem region_subset {c' : ℂ} {δ' : ℝ} (hQ : Q ⊆ P) (h : δ' ≤ δ) (h' : δ⁻¹ + ‖c - c'‖ ≤ δ'⁻¹) :
    region c P δ ⊆ region c' Q δ' := by
  refine fun z hz => ⟨?_, fun p hp => h.trans_lt (hz.2 p (hQ hp))⟩
  have h1 := mem_ball_iff_norm.1 hz.1
  have h2 := norm_add_le (z - c) (c - c')
  rw [sub_add_sub_cancel] at h2
  exact mem_ball_iff_norm.2 (by linarith)

/-- Integrability on all regions about one point implies integrability on all smaller regions about
another. -/
theorem integrableOn_region (hQ : Q ⊆ P) (hf : ∀ δ > 0, IntegrableOn f (region s Q δ))
    (hδ : 0 < δ) : IntegrableOn f (region c P δ) := by
  have h : 0 < δ⁻¹ + ‖c - s‖ := by positivity
  refine (hf _ (inv_pos.2 h)).mono_set (region_subset hQ ?_ (inv_inv _).ge)
  exact inv_le_of_inv_le₀ hδ (by linarith [norm_nonneg (c - s)])

/-- Integrability on all regions implies integrability near every point that is not cut out. -/
theorem integrableAtFilter_nhds {p : ℂ} (hp : p ∉ Q)
    (hf : ∀ δ > 0, IntegrableOn f (region s Q δ)) : IntegrableAtFilter f (𝓝 p) := by
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ q ∈ Q, δ < ‖p - q‖ :=
    (eventually_all_finset Q).2 fun q hq => nhdsWithin_le_nhds
      (gt_mem_nhds (norm_pos_iff.2 (sub_ne_zero.2 fun h => hp (h ▸ hq))))
  obtain ⟨δ, h1, h2, hδ⟩ := (h1.and ((tendsto_inv_nhdsGT_zero.eventually_gt_atTop ‖p - s‖).and
    self_mem_nhdsWithin)).exists
  exact ⟨region s Q δ, (isOpen_region s Q δ).mem_nhds ⟨mem_ball_iff_norm.2 h2, h1⟩, hf δ hδ⟩

/-- The square of the distance to the origin has an integrable inverse on rings about it. -/
theorem setIntegral_inv_norm_sq {ρ R : ℝ} (hρ : 0 < ρ) (hR : ρ ≤ R) :
    IntegrableOn (fun z : ℂ => (‖z‖ ^ 2)⁻¹) (annulus 0 ρ R) ∧
      ∫ z in annulus (0 : ℂ) ρ R, (‖z‖ ^ 2)⁻¹ = 2 * π * (log R - log ρ) := by
  have h : ∀ z : ℂ, kernel 1 1 0 0 z = ((‖z‖ ^ 2)⁻¹ : ℝ) := fun z => by
    rw [kernel, sub_zero, pow_one, map_inv₀, ← mul_inv, Complex.mul_conj']
    push_cast
    rfl
  have h1 : IntegrableOn (kernel 1 1 0 0) (annulus 0 ρ R) := integrableOn_kernel 0 0 hρ R
  have h2 := setIntegral_kernel_one 0 0 hρ (by simpa [hρ.le] using hR)
  rw [funext h, integral_complex_ofReal, sub_zero, norm_zero, max_eq_left hρ.le] at h2
  rw [funext h] at h1
  exact ⟨h1.re, Complex.ofReal_injective h2⟩

/-- The integrals of a function decaying like the inverse square over rings of bounded breadth. -/
theorem tendsto_annulus (hm : Measurable f)
    (hf : f =O[Bornology.cobounded ℂ] fun z => (‖z‖ ^ 2)⁻¹) {C : ℝ} (hC : 0 ≤ C) :
    (∀ᶠ δ in 𝓝[>] 0, IntegrableOn f (annulus 0 (δ⁻¹ - C) (δ⁻¹ + C))) ∧
      Tendsto (fun δ => ∫ z in annulus 0 (δ⁻¹ - C) (δ⁻¹ + C), ‖f z‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K, hK⟩ := hf.bound
  obtain ⟨M, -, hM⟩ := hasBasis_cobounded_norm.eventually_iff.1 hK
  have h1 : Tendsto (fun x : ℝ => K * (2 * π * (log (x + C) - log (x - C)))) atTop (𝓝 0) := by
    have h := (tendsto_log_comp_add_sub_log C).sub (tendsto_log_comp_add_sub_log (-C))
    simp only [sub_sub_sub_cancel_right, ← sub_eq_add_neg, sub_zero] at h
    simpa using (h.const_mul (2 * π)).const_mul K
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), Integrable f (volume.restrict (annulus 0 (δ⁻¹ - C) (δ⁻¹ + C))) ∧
      ∫ z in annulus 0 (δ⁻¹ - C) (δ⁻¹ + C), ‖f z‖ ≤
        K * (2 * π * (log (δ⁻¹ + C) - log (δ⁻¹ - C))) := by
    filter_upwards [tendsto_inv_nhdsGT_zero.eventually_gt_atTop (C + max M 0)] with δ hδ
    have h2 : max M 0 < δ⁻¹ - C := by linarith
    have h3 := setIntegral_inv_norm_sq ((le_max_right M 0).trans_lt h2)
      (show δ⁻¹ - C ≤ δ⁻¹ + C by linarith)
    have h4 : ∀ᵐ z ∂volume.restrict (annulus 0 (δ⁻¹ - C) (δ⁻¹ + C)), ‖f z‖ ≤ K * (‖z‖ ^ 2)⁻¹ :=
      ae_restrict_of_forall_mem (measurableSet_annulus _ _ _) fun z hz => by
        have h4 : ‖z - 0‖ ∈ Ioo (δ⁻¹ - C) (δ⁻¹ + C) := hz
        rw [sub_zero] at h4
        simpa using hM (show M ≤ ‖z‖ from (le_max_left M 0).trans (h2.le.trans h4.1.le))
    rw [← h3.2, ← integral_const_mul]
    exact ⟨(h3.1.const_mul K).mono' hm.aestronglyMeasurable h4, integral_mono_of_nonneg
      (Eventually.of_forall fun z => norm_nonneg _) (h3.1.const_mul K) h4⟩
  exact ⟨h2.mono fun δ h => h.1, squeeze_zero' (Eventually.of_forall fun δ => by positivity)
    (h2.mono fun δ h => h.2) (h1.comp tendsto_inv_nhdsGT_zero)⟩

/-- The integrals over small discs about a point near which the function is integrable. -/
theorem tendsto_closedBall {p : ℂ} (hp : IntegrableAtFilter f (𝓝 p)) :
    Tendsto (fun δ => ∫ z in closedBall p δ, ‖f z‖) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨V, hV, hf⟩ := hp
  obtain ⟨ε, hε, hεV⟩ := nhds_basis_closedBall.mem_iff.1 hV
  have h1 : Tendsto (fun δ => volume (closedBall p δ)) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_measure_cthickening_of_isCompact (μ := volume)
      (isCompact_singleton (x := p))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [measure_singleton] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [cthickening_singleton p (le_of_lt hδ)]
  have h2 := hf.norm.tendsto_setIntegral_nhds_zero (l := 𝓝[>] 0) (s := fun δ => closedBall p δ)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le)
      fun δ => Measure.restrict_apply_le _ _)
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  rw [Measure.restrict_restrict measurableSet_closedBall,
    inter_eq_left.2 ((closedBall_subset_closedBall hδ.2.le).trans hεV)]

/-- Cutting out further discs does not change the limit. -/
theorem tendsto_region_union (R : Finset ℂ) (hf : ∀ δ > 0, IntegrableOn f (region s Q δ)) :
    Tendsto (fun δ => (∫ z in region s (Q ∪ R) δ, f z) - ∫ z in region s Q δ, f z)
      (𝓝[>] 0) (𝓝 0) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert p R _ ih =>
    by_cases hp : p ∈ Q
    · rwa [Finset.union_insert, Finset.insert_eq_of_mem (Finset.mem_union_left R hp)]
    have h1 := integrableAtFilter_nhds hp hf
    have h2 : ∀ S, Q ⊆ S → ∀ᶠ δ in 𝓝[>] 0, IntegrableOn f (region s S δ) := fun S hS =>
      eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono fun _ => integrableOn_region hS hf
    have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IntegrableOn f (closedBall p δ) := by
      obtain ⟨V, hV, hf⟩ := h1
      obtain ⟨ε, hε, hεV⟩ := nhds_basis_closedBall.mem_iff.1 hV
      filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
      exact hf.mono_set ((closedBall_subset_closedBall hδ.2.le).trans hεV)
    have h4 := tendsto_setIntegral_sub (fun δ => (isOpen_region s (Q ∪ insert p R) δ).measurableSet)
      (fun δ => (isOpen_region s (Q ∪ R) δ).measurableSet) (h2 _ Finset.subset_union_left)
      (h2 _ Finset.subset_union_left) h3 ?_ ?_ (tendsto_closedBall h1)
    · simpa using h4.add ih
    · refine Eventually.of_forall fun δ z hz => (hz.2 ⟨hz.1.1, fun q hq => hz.1.2 q ?_⟩).elim
      rw [Finset.union_insert]
      exact Finset.mem_insert_of_mem hq
    · refine Eventually.of_forall fun δ z hz => mem_closedBall_iff_norm.2 (not_lt.1 fun h =>
        hz.2 ⟨hz.1.1, fun q hq => ?_⟩)
      rw [Finset.union_insert, Finset.mem_insert] at hq
      obtain rfl | hq := hq
      exacts [h, hz.1.2 q hq]

/-- **The limit over the regions about one point is that over larger regions about another.** -/
theorem tendsto_region (hm : Measurable f)
    (hd : f =O[Bornology.cobounded ℂ] fun z => (‖z‖ ^ 2)⁻¹) (hQ : Q ⊆ P)
    (hf : ∀ δ > 0, IntegrableOn f (region s Q δ)) :
    Tendsto (fun δ => (∫ z in region 0 P δ, f z) - ∫ z in region s Q δ, f z) (𝓝[>] 0) (𝓝 0) := by
  have h1 := tendsto_region_union P hf
  rw [Finset.union_eq_right.2 hQ] at h1
  have h2 : ∀ c, ∀ᶠ δ in 𝓝[>] 0, IntegrableOn f (region c P δ) := fun c =>
    eventually_mem_of_tendsto_nhdsWithin tendsto_id |>.mono fun δ hδ => integrableOn_region hQ hf hδ
  have h3 := tendsto_annulus hm hd (C := ‖s‖ + 1) (by positivity)
  have h4 := tendsto_setIntegral_sub (fun δ => (isOpen_region 0 P δ).measurableSet)
    (fun δ => (isOpen_region s P δ).measurableSet) (h2 0) (h2 s) h3.1 ?_ ?_ h3.2
  · simpa using h4.add h1
  · refine Eventually.of_forall fun δ z hz => ?_
    have h5 := mem_ball_iff_norm.1 hz.1.1
    have h6 : δ⁻¹ ≤ ‖z - s‖ := not_lt.1 fun h => hz.2 ⟨mem_ball_iff_norm.2 h, hz.1.2⟩
    have h7 := norm_sub_le z s
    refine show ‖z - 0‖ ∈ Ioo _ _ from ⟨?_, ?_⟩
    · rw [sub_zero]
      linarith
    · linarith [norm_nonneg s]
  · refine Eventually.of_forall fun δ z hz => ?_
    have h5 := mem_ball_iff_norm.1 hz.1.1
    have h6 : δ⁻¹ ≤ ‖z - 0‖ := not_lt.1 fun h => hz.2 ⟨mem_ball_iff_norm.2 h, hz.1.2⟩
    have h7 := norm_add_le (z - s) s
    rw [sub_add_cancel] at h7
    refine show ‖z - 0‖ ∈ Ioo _ _ from ⟨?_, ?_⟩
    · linarith [norm_nonneg s]
    · rw [sub_zero]
      linarith

end ComplementaryLemmas.PlaneIntegral
