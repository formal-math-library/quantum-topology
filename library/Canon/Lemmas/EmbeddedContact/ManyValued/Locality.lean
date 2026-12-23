/-
Many-valued holomorphic functions are a local notion.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Locality of many-valued functions

The equations of a many-valued function may be tested near each point, and a point is removable if
the values are continuous there.

## Main results

* `EmbeddedContact.IsManyValued.of_locally`: a function is many-valued if it is so locally.
* `EmbeddedContact.IsManyValued.of_diff_singleton`: points are removable.
-/

open Complex MeasureTheory Metric Set Filter Topology
open scoped ContDiff ComplexConjugate Manifold

noncomputable section

namespace EmbeddedContact

variable {N : ℕ} {K r : ℝ} {D : Set ℂ} {g : ℂ → ℝ} {a c : ℂ → ℂ → ℂ →L[ℝ] ℂ} {y : ℂ → Fin N → ℂ}
  {y' : ℂ → Fin N → ℂ →L[ℝ] ℂ}

/-- Sums over the values of functions with a measurable parameter are measurable. -/
theorem aestronglyMeasurable_sum {μ : Measure ℂ} (hm : ∀ h : ℂ → (ℂ →L[ℝ] ℂ) → ℂ,
    (Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => h p.1 p.2) →
      AEStronglyMeasurable (fun x => ∑ i, h (y x i) (y' x i)) μ)
    {P : Type*} [TopologicalSpace P] {m : ℂ → P} (hP : AEStronglyMeasurable m μ)
    {H : P → ℂ → (ℂ →L[ℝ] ℂ) → ℂ}
    (hH : Continuous fun p : P × ℂ × (ℂ →L[ℝ] ℂ) => H p.1 p.2.1 p.2.2) :
    AEStronglyMeasurable (fun x => ∑ i, H (m x) (y x i) (y' x i)) μ := by
  obtain ⟨m', hm', hmm'⟩ := hP
  suffices h : AEStronglyMeasurable (fun x => ∑ i, H (m' x) (y x i) (y' x i)) μ from
    h.congr (hmm'.mono fun x hx => by simp only [hx])
  refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n x =>
    ∑ i, H (hm'.approx n x) (y x i) (y' x i)) (fun n => ?_) (.of_forall fun x => ?_)
  · have h1 : (fun x => ∑ i, H (hm'.approx n x) (y x i) (y' x i)) = fun x =>
        ∑ p ∈ (hm'.approx n).range, (hm'.approx n ⁻¹' {p}).indicator
          (fun x => ∑ i, H p (y x i) (y' x i)) x := by
      ext x
      rw [Finset.sum_eq_single (hm'.approx n x) (fun p _ hp => indicator_of_notMem
        (fun h => hp h.symm) _) fun h => absurd ((hm'.approx n).mem_range_self x) h,
        indicator_of_mem (mem_preimage.2 (mem_singleton _))]
    rw [h1]
    refine Finset.aestronglyMeasurable_fun_sum _ fun p _ => ?_
    exact (hm (H p) (by fun_prop)).indicator ((hm'.approx n).measurableSet_fiber p)
  · exact tendsto_finsetSum _ fun i _ => (hH.tendsto (m' x, y x i, y' x i)).comp
      ((hm'.tendsto_approx x).prodMk_nhds tendsto_const_nhds)

/-- The integrand of the weak equation is integrable. -/
theorem integrableOn_sum_fderiv (hD : MeasurableSet D) (hm : ∀ h : ℂ → (ℂ →L[ℝ] ℂ) → ℂ,
    (Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => h p.1 p.2) →
      AEStronglyMeasurable (fun x => ∑ i, h (y x i) (y' x i)) (volume.restrict D))
    (hn : ∀ᵐ x, x ∈ D → ∀ i, ‖y' x i‖ ≤ g x) (hg : Measurable g)
    (he : ∀ R, 0 < R → ∫⁻ w in D ∩ ball 0 R, ENNReal.ofReal (g w ^ 2) < ⊤) {f : ℂ × ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (v : ℂ) :
    IntegrableOn (fun x => ∑ i, fderiv ℝ f (x, y x i) (v, y' x i v)) D := by
  have hf' : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hf'.bounded_above_of_compact_support (hc.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨R, hR, hRs⟩ := hc.isCompact.isBounded.subset_ball_lt 0 0
  set b : ℂ → ℝ := (ball (0 : ℂ) R).indicator fun x => N * (C * ‖v‖ * (2 + g x ^ 2))
  have hg2 : IntegrableOn (fun x => g x ^ 2) (ball 0 R) (volume.restrict D) := by
    refine ⟨(hg.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _),
      Measure.restrict_restrict measurableSet_ball, inter_comm]
    exact he R hR
  have hb : Integrable b (volume.restrict D) := by
    refine (integrable_indicator_iff measurableSet_ball).2
      ((((integrableOn_const ?_).add hg2).const_mul _).const_mul _)
    exact ((Measure.restrict_apply_le _ _).trans_lt measure_ball_lt_top).ne
  refine hb.mono' (aestronglyMeasurable_sum hm aestronglyMeasurable_id
    (H := fun x z L => fderiv ℝ f (x, z) (v, L v)) (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem hD, ae_restrict_of_ae hn] with x hx h1
  by_cases hxR : x ∈ ball (0 : ℂ) R
  · simp only [b]
    rw [indicator_of_mem hxR]
    refine (norm_sum_le_of_le (n := fun _ => C * ‖v‖ * (2 + g x ^ 2)) _ fun i _ => ?_).trans_eq
      (by simp)
    have h2 : ‖(v, y' x i v)‖ ≤ ‖v‖ * (2 + g x ^ 2) := by
      have h3 : ‖y' x i v‖ ≤ ‖v‖ * g x :=
        ((y' x i).le_opNorm v).trans (by rw [mul_comm]; gcongr; exact h1 hx i)
      exact max_le (le_mul_of_one_le_right (norm_nonneg v) (by nlinarith [sq_nonneg (g x)]))
        (h3.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (g x - 1)]) (norm_nonneg v)))
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (hC _) h2 (norm_nonneg _) hC0
  · rw [Finset.sum_eq_zero fun i _ => ?_, norm_zero]
    · exact indicator_nonneg (fun x _ => by positivity) x
    · rw [fderiv_of_notMem_tsupport ℝ fun h => hxR ?_, zero_apply]
      exact mem_ball_zero_iff.2 ((norm_fst_le _).trans_lt (mem_ball_zero_iff.1 (hRs h)))

/-- A statement that holds almost everywhere near each point of a set. -/
private theorem ae_of_locally {p : ℂ → Prop}
    (h : ∀ x ∈ D, ∃ W, IsOpen W ∧ x ∈ W ∧ ∀ᵐ x, x ∈ W → p x) : ∀ᵐ x, x ∈ D → p x := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun x hx => ?_
  simp only [mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨W, hW, hxW, hp⟩ := h x hx.1
  refine ⟨W ∩ {x | ¬(x ∈ D → p x)}, inter_mem (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hxW))
    self_mem_nhdsWithin, measure_mono_null ?_ (ae_iff.1 hp)⟩
  exact fun z hz h => hz.2 fun _ => h hz.1

/-- A finite partition of unity on a compact set. -/
private theorem exists_partition {A : Set ℂ} (hA : IsCompact A) {W : ℂ → Set ℂ}
    (hW : ∀ x ∈ A, IsOpen (W x) ∧ x ∈ W x) : ∃ (t : Finset ℂ) (ρ : t → ℂ → ℝ), (∀ x ∈ t, x ∈ A) ∧
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ tsupport (ρ i) ⊆ W i) ∧ ∀ x ∈ A, ∑ i, ρ i x = 1 := by
  obtain ⟨t, ht, hcov⟩ := hA.elim_nhds_subcover W fun x hx => (hW x hx).1.mem_nhds (hW x hx).2
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ) hA.isClosed
    (fun x : t => W x) (fun x => (hW x (ht x x.2)).1) fun x hx => by
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩
  exact ⟨t, fun i => ρ i, ht, fun i => ⟨contMDiff_iff_contDiff.1 (ρ i).contMDiff, hρ i⟩,
    fun x hx => by rw [← finsum_eq_sum_of_fintype, ρ.sum_eq_one hx]⟩

namespace IsManyValued

/-- **A function is many-valued if it is so locally.** -/
theorem of_locally (hD : IsOpen D) (hf : IsFibred K g a c) (hg : Measurable g)
    (he : ∃ δ : ℝ, 0 < δ ∧ ∀ x s, 0 < s →
      ∫⁻ w in D ∩ ball x s, ENNReal.ofReal (g w ^ 2) ≤ ENNReal.ofReal (K * s ^ δ))
    (h : ∀ x ∈ D, ∃ W, IsOpen W ∧ x ∈ W ∧ W ⊆ D ∧ IsManyValued K W g a c y y') :
    IsManyValued K D g a c y y' := by
  have hm : ∀ h : ℂ → (ℂ →L[ℝ] ℂ) → ℂ, (Continuous fun p : ℂ × (ℂ →L[ℝ] ℂ) => h p.1 p.2) →
      AEStronglyMeasurable (fun x => ∑ i, h (y x i) (y' x i)) (volume.restrict D) := fun φ hφ => by
    choose! W hW hxW hWD hh using h
    obtain ⟨t, htD, ht, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (s := D) (f := W)
      fun x hx => mem_nhdsWithin_of_mem_nhds ((hW x hx).mem_nhds (hxW x hx))
    have : Countable t := ht.to_subtype
    rw [biUnion_eq_iUnion] at hcov
    exact (AEStronglyMeasurable.iUnion fun x : t =>
      (hh x (htD x.2)).measurable φ hφ).mono_measure (Measure.restrict_mono hcov le_rfl)
  have hn : ∀ᵐ x, x ∈ D → ∀ i, ‖y' x i‖ ≤ g x := ae_of_locally fun x hx => by
    obtain ⟨W, hW, hxW, -, h⟩ := h x hx
    exact ⟨W, hW, hxW, h.norm_le⟩
  refine ⟨hf, fun φ hφ x hx => ?_, hm, fun f hf hc hs v => ?_, ae_of_locally fun x hx => ?_, hn, hg,
    he⟩
  · obtain ⟨W, hW, hxW, -, h⟩ := h x hx
    exact ((h.continuousOn φ hφ).continuousAt (hW.mem_nhds hxW)).continuousWithinAt
  · choose! W hW hxW hWD hh using h
    have hA : IsCompact (Prod.fst '' tsupport f) := hc.isCompact.image continuous_fst
    have hAD : Prod.fst '' tsupport f ⊆ D := by
      rintro - ⟨p, hp, rfl⟩
      exact (hs hp).1
    obtain ⟨t, ρ, ht, hρ, hsum⟩ := exists_partition hA fun x hx => ⟨hW x (hAD hx), hxW x (hAD hx)⟩
    set φ : t → ℂ × ℂ → ℂ := fun i p => ρ i p.1 * f p
    have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i =>
      (ofRealCLM.contDiff.comp ((hρ i).1.comp contDiff_fst)).mul hf
    have hφW : ∀ i, tsupport (φ i) ⊆ W i ×ˢ univ := fun i => by
      have h1 : Function.support (φ i) ⊆ tsupport (ρ i) ×ˢ univ := fun p hp =>
        ⟨subset_tsupport _ fun h0 => hp (by simp [φ, h0]), trivial⟩
      exact (closure_minimal h1 ((isClosed_tsupport _).prod isClosed_univ)).trans
        (prod_mono (hρ i).2 subset_rfl)
    have hfφ : f = fun p => ∑ i, φ i p := by
      ext p
      by_cases hp : p ∈ tsupport f
      · rw [← Finset.sum_mul, ← ofReal_sum, hsum _ (mem_image_of_mem _ hp), ofReal_one, one_mul]
      · simp [φ, image_eq_zero_of_notMem_tsupport hp]
    have hd : ∀ p u, fderiv ℝ f p u = ∑ i, fderiv ℝ (φ i) p u := fun p u => by
      rw [hfφ, fderiv_fun_sum fun i _ => (hφ i).differentiable (by simp) p]
      simp
    simp only [hd]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin N)))]
    rw [integral_finsetSum _ fun i _ => ?_]
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hAD (ht i i.2)
      rw [← (hh i hi).integral_eq_zero (φ i) (hφ i) hc.mul_left (hφW i) v]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet (hWD i hi)
        fun x hx => Finset.sum_eq_zero fun j _ => ?_
      rw [fderiv_of_notMem_tsupport ℝ fun h => hx.2 (hφW i h).1, zero_apply]
    · obtain ⟨δ, -, he⟩ := he
      exact integrableOn_sum_fderiv hD.measurableSet hm hn hg
        (fun R hR => (he 0 R hR).trans_lt ENNReal.ofReal_lt_top) (hφ i) hc.mul_left v
  · obtain ⟨W, hW, hxW, -, h⟩ := h x hx
    exact ⟨W, hW, hxW, h.apply_eq⟩

/-- Restriction to a smaller set. -/
theorem mono (h : IsManyValued K D g a c y y') {D' : Set ℂ} (hD' : MeasurableSet D')
    (hD : D' ⊆ D) : IsManyValued K D' g a c y y' where
  isFibred := h.isFibred
  continuousOn φ hφ := (h.continuousOn φ hφ).mono hD
  measurable φ hφ := (h.measurable φ hφ).mono_measure (Measure.restrict_mono hD le_rfl)
  integral_eq_zero f hf hc hs v := by
    rw [← h.integral_eq_zero f hf hc (hs.trans (prod_mono hD subset_rfl)) v,
      ← inter_eq_left.2 hD, ← Measure.restrict_restrict hD', ← integral_indicator hD']
    refine integral_congr_ae (.of_forall fun x => ?_)
    by_cases hx : x ∈ D'
    · simp only [indicator_of_mem hx]
    · simp only [indicator_of_notMem hx]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      rw [fderiv_of_notMem_tsupport ℝ fun h => hx (hs h).1, zero_apply]
  apply_eq := h.apply_eq.mono fun x hx hxD => hx (hD hxD)
  norm_le := h.norm_le.mono fun x hx hxD => hx (hD hxD)
  measurable_bound := h.measurable_bound
  exists_integral_le := h.exists_integral_le.imp fun δ hδ => ⟨hδ.1, fun x s hs =>
    (lintegral_mono_set (inter_subset_inter_left _ hD)).trans (hδ.2 x s hs)⟩

/-- **Points are removable.** -/
theorem of_diff_singleton (h : IsManyValued K (ball 0 r \ {0}) g a c y y')
    (h0 : ∀ h : ℂ → ℂ, Continuous h → ContinuousWithinAt (fun x => ∑ i, h (y x i)) (ball 0 r) 0) :
    IsManyValued K (ball 0 r) g a c y y' := by
  have hr0 : (ball 0 r \ {0} : Set ℂ) =ᵐ[volume] ball 0 r :=
    sdiff_null_ae_eq_self (measure_singleton 0)
  have hr : (volume : Measure ℂ).restrict (ball 0 r \ {0}) = volume.restrict (ball 0 r) :=
    Measure.restrict_congr_set hr0
  refine ⟨h.isFibred, fun φ hφ x hx => ?_, fun φ hφ => hr ▸ h.measurable φ hφ,
    fun f hf hc hs v => ?_, ?_, ?_, h.measurable_bound, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact h0 φ hφ
    · exact ((h.continuousOn φ hφ).continuousAt ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
        ⟨hx, hx0⟩)).continuousWithinAt
  · obtain ⟨δ, -, he⟩ := h.exists_integral_le
    have hi := integrableOn_sum_fderiv (measurableSet_ball.diff (measurableSet_singleton 0))
      h.measurable h.norm_le h.measurable_bound
      (fun R hR => (he 0 R hR).trans_lt ENNReal.ofReal_lt_top) hf hc v
    obtain ⟨B, hB⟩ := hf.continuous.bounded_above_of_compact_support hc
    set θ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
    have hθ : Continuous (fderiv ℝ θ) := (θ.contDiff (n := 1)).continuous_fderiv one_ne_zero
    obtain ⟨C, hC⟩ := hθ.bounded_above_of_compact_support (θ.hasCompactSupport.fderiv ℝ)
    set χ : ℝ → ℂ → ℂ := fun ε x => ((1 - θ (ε⁻¹ • x) : ℝ) : ℂ)
    have hχ : ∀ ε, ContDiff ℝ ∞ (χ ε) := fun ε => ofRealCLM.contDiff.comp
      (contDiff_const.sub (θ.contDiff.comp (contDiff_const_smul _)))
    have hχ0 : ∀ ε, 0 < ε → ∀ x ∈ ball (0 : ℂ) ε, χ ε x = 0 := fun ε hε x hx => by
      have h1 : ε⁻¹ • x ∈ closedBall (0 : ℂ) θ.rIn := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hε.le,
          inv_mul_le_iff₀ hε, mul_one]
        exact (mem_ball_zero_iff.1 hx).le
      simp only [χ]
      rw [θ.one_of_mem_closedBall h1, sub_self, ofReal_zero]
    have hχ1 : ∀ ε, 0 < ε → ∀ x ∉ ball (0 : ℂ) (2 * ε), χ ε x = 1 := fun ε hε x hx => by
      have h1 : θ.rOut ≤ dist (ε⁻¹ • x) 0 := by
        rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, le_inv_mul_iff₀ hε,
          mul_comm]
        exact not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)
      simp only [χ]
      rw [θ.zero_of_le_dist h1, sub_zero, ofReal_one]
    have hχn : ∀ ε x, ‖χ ε x‖ ≤ 1 := fun ε x => by
      rw [norm_real, Real.norm_of_nonneg (sub_nonneg.2 θ.le_one)]
      linarith [θ.nonneg (x := ε⁻¹ • x)]
    have hχd : ∀ ε, 0 < ε → ∀ x, ‖fderiv ℝ (χ ε) x v‖ ≤ C * (ε⁻¹ * ‖v‖) := fun ε hε x => by
      have h1 : HasFDerivAt (χ ε) _ x := ofRealCLM.hasFDerivAt.comp x
        (((θ.contDiff (n := 1)).differentiable one_ne_zero (ε⁻¹ • x)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul ε⁻¹) |>.const_sub 1)
      have h2 : fderiv ℝ (χ ε) x v = ((-fderiv ℝ θ (ε⁻¹ • x) (ε⁻¹ • v) : ℝ) : ℂ) := by
        rw [h1.fderiv]
        rfl
      rw [h2, norm_real, norm_neg]
      refine ((fderiv ℝ θ _).le_opNorm _).trans ?_
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
      exact mul_le_mul_of_nonneg_right (hC _) (by positivity)
    set F : ℂ → ℂ := fun x => ∑ i, fderiv ℝ f (x, y x i) (v, y' x i v)
    have hle : ∀ ε, 0 < ε → ‖∫ x in ball 0 r \ {0}, χ ε x * F x‖ ≤
        C * (ε⁻¹ * ‖v‖) * (N * B) * (Real.pi * (2 * ε) ^ 2) := fun ε hε => by
      set f' : ℂ × ℂ → ℂ := fun p => χ ε p.1 * f p
      have hf' : ContDiff ℝ ∞ f' := ((hχ ε).comp contDiff_fst).mul hf
      have hs' : tsupport f' ⊆ (ball 0 r \ {0}) ×ˢ univ := by
        have h1 : Function.support f' ⊆ tsupport f ∩ {p | ε ≤ ‖p.1‖} := fun p hp =>
          ⟨subset_tsupport _ (right_ne_zero_of_mul hp), not_lt.1 fun h =>
            left_ne_zero_of_mul hp (hχ0 ε hε _ (mem_ball_zero_iff.2 h))⟩
        refine (closure_minimal h1 ((isClosed_tsupport f).inter
          (isClosed_le continuous_const continuous_fst.norm))).trans fun p hp =>
            ⟨⟨(hs hp.1).1, fun h0 => ?_⟩, trivial⟩
        have h2 : ε ≤ ‖p.1‖ := hp.2
        rw [h0, norm_zero] at h2
        exact hε.not_ge h2
      have h1 := h.integral_eq_zero f' hf' hc.mul_left hs' v
      have hd : ∀ x, ∑ i, fderiv ℝ f' (x, y x i) (v, y' x i v) =
          χ ε x * F x + fderiv ℝ (χ ε) x v * ∑ i, f (x, y x i) := fun x => by
        simp only [F, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h2 : HasFDerivAt (fun p : ℂ × ℂ => χ ε p.1) _ (x, y x i) :=
          HasFDerivAt.comp (g := χ ε) (f := Prod.fst) (x, y x i)
            ((hχ ε).differentiable (by simp) x).hasFDerivAt hasFDerivAt_fst
        rw [(h2.fun_mul (hf.differentiable (by simp) (x, y x i)).hasFDerivAt).fderiv]
        simp [mul_comm]
      have hi' := integrableOn_sum_fderiv (measurableSet_ball.diff (measurableSet_singleton 0))
        h.measurable h.norm_le h.measurable_bound
        (fun R hR => (he 0 R hR).trans_lt ENNReal.ofReal_lt_top) hf' hc.mul_left v
      have hχF : IntegrableOn (fun x => χ ε x * F x) (ball 0 r \ {0}) :=
        hi.bdd_mul (c := 1) (hχ ε).continuous.aestronglyMeasurable (.of_forall (hχn ε))
      have h2 : ∫ x in ball 0 r \ {0}, χ ε x * F x =
          -∫ x in ball 0 r \ {0}, fderiv ℝ (χ ε) x v * ∑ i, f (x, y x i) := by
        simp only [hd] at h1 hi'
        have h3 := integral_sub hi' hχF
        simp only [add_sub_cancel_left] at h3
        rw [h3, h1, zero_sub, neg_neg]
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      have h3 : ∀ x, ‖fderiv ℝ (χ ε) x v * ∑ i, f (x, y x i)‖ ≤
          (closedBall (0 : ℂ) (2 * ε)).indicator (fun _ => C * (ε⁻¹ * ‖v‖) * (N * B)) x := by
        intro x
        by_cases hx : x ∈ closedBall (0 : ℂ) (2 * ε)
        · rw [indicator_of_mem hx, norm_mul]
          refine mul_le_mul (hχd ε hε x) ?_ (norm_nonneg _) (by positivity)
          simpa using norm_sum_le_of_le Finset.univ fun i _ => hB (x, y x i)
        · have h4 : χ ε =ᶠ[𝓝 x] fun _ => 1 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with z hz
            exact hχ1 ε hε z fun h => hz (ball_subset_closedBall h)
          rw [indicator_of_notMem hx, h4.fderiv_eq]
          simp
      rw [h2, norm_neg]
      refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const ?_)) (.of_forall h3)).trans ?_
      · exact ((Measure.restrict_apply_le _ _).trans_lt measure_closedBall_lt_top).ne
      · rw [integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_comm]
        refine mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity)
          ((Measure.restrict_apply_le _ _).trans_eq ?_)) (by positivity)
        rw [Complex.volume_closedBall, ENNReal.ofReal_mul Real.pi_pos.le,
          ENNReal.ofReal_pow (by positivity), mul_comm, ← NNReal.coe_real_pi,
          ENNReal.ofReal_coe_nnreal]
    have hlim : Tendsto (fun ε => ∫ x in ball 0 r \ {0}, χ ε x * F x) (𝓝[>] 0)
        (𝓝 (∫ x in ball 0 r \ {0}, F x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖F x‖)
        (.of_forall fun ε => (hχ ε).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable)
        (.of_forall fun ε => .of_forall fun x => ?_) hi.norm ?_
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχn ε x)
      · filter_upwards [ae_restrict_mem
          (measurableSet_ball.diff (measurableSet_singleton 0))] with x hx
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos (norm_pos_iff.2 hx.2))] with ε hε
        rw [hχ1 ε hε.1 x fun h => ?_, one_mul]
        linarith [hε.2, mem_ball_zero_iff.1 h]
    rw [← hr]
    refine tendsto_nhds_unique hlim (squeeze_zero_norm' (a := fun ε =>
      C * ‖v‖ * (N * B) * (Real.pi * 4) * ε) ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine (hle ε hε).trans_eq ?_
      field_simp
      ring
    · refine (Continuous.tendsto' (by fun_prop) _ _ ?_).mono_left nhdsWithin_le_nhds
      simp
  · filter_upwards [h.apply_eq, Measure.ae_ne volume (0 : ℂ)] with x hx hx0 hxr
    exact hx ⟨hxr, hx0⟩
  · filter_upwards [h.norm_le, Measure.ae_ne volume (0 : ℂ)] with x hx hx0 hxr
    exact hx ⟨hxr, hx0⟩
  · refine h.exists_integral_le.imp fun δ hδ => ⟨hδ.1, fun x s hs => ?_⟩
    have h1 : (ball 0 r ∩ ball x s : Set ℂ) =ᵐ[volume] ((ball 0 r \ {0}) ∩ ball x s : Set ℂ) :=
      (hr0.inter (ae_eq_refl _)).symm
    rw [setLIntegral_congr h1]
    exact hδ.2 x s hs

/-- Translations of the variable. -/
theorem comp_add (h : IsManyValued K D g a c y y') (hD : MeasurableSet D)
    (x₀ : ℂ) : IsManyValued K ((x₀ + ·) ⁻¹' D) (fun x => g (x₀ + x)) (fun x => a (x₀ + x))
      (fun x => c (x₀ + x)) (fun x => y (x₀ + x)) fun x => y' (x₀ + x) := by
  have hm : Measurable (x₀ + ·) := by fun_prop
  have hp : MeasurePreserving (x₀ + ·) volume volume := measurePreserving_add_left volume x₀
  have he := (Homeomorph.addLeft x₀).measurableEmbedding
  have hf := h.isFibred
  refine ⟨⟨fun z v => (hf.measurable_left z v).comp hm,
    fun z v => (hf.measurable_right z v).comp hm, fun x => hf.apply_apply _, fun x => hf.pos _,
    fun x => hf.norm_le _, fun x => hf.norm_sub_le _, fun x => hf.norm_sub_le_mul _⟩,
    fun φ hφ => (h.continuousOn φ hφ).comp (by fun_prop) (mapsTo_preimage _ _),
    fun φ hφ => (h.measurable φ hφ).comp_measurePreserving (hp.restrict_preimage hD),
    fun f hf hc hs v => ?_, ?_, ?_, h.measurable_bound.comp hm, ?_⟩
  · set e := Homeomorph.addRight ((-x₀, 0) : ℂ × ℂ)
    have h1 := h.integral_eq_zero (f ∘ e) (hf.comp (contDiff_id.add contDiff_const))
      (hc.comp_homeomorph e) (fun q hq => ?_) v
    · rw [← hp.setIntegral_preimage_emb he] at h1
      rw [← h1]
      refine integral_congr_ae (.of_forall fun x => Finset.sum_congr rfl fun i _ => ?_)
      have h2 := fderiv_comp_add_right (𝕜 := ℝ) (f := f) (x := (x₀ + x, y (x₀ + x) i)) (-x₀, 0)
      simp only [Prod.mk_add_mk, add_zero, add_neg_cancel_comm] at h2
      rw [← h2]
      rfl
    · rw [tsupport_comp_eq_preimage] at hq
      simpa [e] using hs hq
  · exact hp.quasiMeasurePreserving.ae h.apply_eq
  · exact hp.quasiMeasurePreserving.ae h.norm_le
  · obtain ⟨δ, hδ, he'⟩ := h.exists_integral_le
    refine ⟨δ, hδ, fun x s hs => ?_⟩
    have h1 : (x₀ + ·) ⁻¹' D ∩ ball x s = (x₀ + ·) ⁻¹' (D ∩ ball (x₀ + x) s) := by
      ext w
      simp [dist_eq_norm]
    rw [h1, hp.setLIntegral_comp_preimage_emb he fun w => ENNReal.ofReal (g w ^ 2)]
    exact he' _ s hs

end IsManyValued

end EmbeddedContact
