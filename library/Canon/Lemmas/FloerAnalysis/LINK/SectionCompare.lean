/-
Two sections of the fourth power of the tangent lines with one direction on a closed set.
-/
import Canon.Lemmas.FloerAnalysis.CLS.SectionDegree
import Mathlib.Topology.TietzeExtension

/-!
# Comparing two sections on an open set

Let two sections of the fourth power of the tangent lines of a closed surface have the same
direction on a closed set that contains the frontier of an open set.  The first, scaled by a
positive function, and the second outside the open set make one section, so the two have as
many zeros in the open set, counted with signs.

## Main results

* `FloerAnalysis.Link.sum_sgn_filter_eq`: the two counts agree.
-/

noncomputable section

namespace FloerAnalysis.Link

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

/-- The product of a function continuous at a zero of a differentiable function with that
function is differentiable there, with the derivative scaled by the value. -/
theorem hasFDerivAt_smul_of_eq_zero {φ : ℂ → ℝ} {g : ℂ → ℂ} {L : ℂ →L[ℝ] ℂ} {z : ℂ}
    (hφ : ContinuousAt φ z) (hg : HasFDerivAt g L z) (h0 : g z = 0) :
    HasFDerivAt (fun x => φ x • g x) (φ z • L) z := by
  rw [hasFDerivAt_iff_isLittleO] at hg ⊢
  simp only [h0, sub_zero, smul_zero, smul_apply] at hg ⊢
  have h1 : (fun x => (φ x - φ z) • L (x - z)) =o[𝓝 z] fun x => x - z := by
    have hsub : Tendsto (fun x => φ x - φ z) (𝓝 z) (𝓝 0) := by
      simpa using hφ.tendsto.sub (tendsto_const_nhds (x := φ z))
    have h : (fun x => (φ x - φ z) • L (x - z)) =o[𝓝 z] fun x => (1 : ℝ) • (x - z) :=
      ((Asymptotics.isLittleO_one_iff ℝ).2 hsub).smul_isBigO (L.isBigO_sub _ z)
    simpa using h
  have h2 : (fun x => φ x • (g x - L (x - z))) =o[𝓝 z] fun x => x - z := by
    have h : (fun x => φ x • (g x - L (x - z))) =o[𝓝 z] fun x => (1 : ℝ) • (x - z) :=
      (hφ.tendsto.isBigO_one ℝ).smul_isLittleO hg
    simpa using h
  exact (h2.add h1).congr (fun x => by rw [smul_sub, sub_smul]; abel) fun _ => rfl

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {σ σ' : S → ℂ} {Z Z' : Finset S} {sgn sgn' : S → ℤ}

open scoped Classical in
/-- **Two sections with one direction on the frontier** of an open set have as many zeros in it,
counted with signs. -/
theorem sum_sgn_filter_eq
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent σ φ) φ.source)
    (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => IND.quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hσ' : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent σ' φ) φ.source)
    (hzero' : ∀ p, σ' p = 0 ↔ p ∈ Z')
    (hsgn' : ∀ q ∈ Z', (sgn' q = 1 ∨ sgn' q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => IND.quarticComponent σ' (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn' q * L.det)
    {K O : Set S} (hK : IsClosed K) (hO : IsOpen O) (hfr : frontier O ⊆ K)
    (hdir : ∀ p ∈ K, σ p ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ σ' p = r * σ p) :
    ∑ q ∈ Z with q ∈ O, sgn q = ∑ q ∈ Z' with q ∈ O, sgn' q := by
  classical
  have hne' : ∀ p ∈ K, σ' p ≠ 0 := fun p hp => by
    obtain ⟨h0, r, hr, e⟩ := hdir p hp
    rw [e]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') h0
  -- the ratio on the closed set, extended to a positive function
  have hratio : ContinuousOn (fun p => ‖σ' p‖ / ‖σ p‖) K := by
    intro p hp
    set c := chartAt ℂ p
    have hmem : c.source ∈ 𝓝[K] p :=
      mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds (mem_chart_source ℂ p))
    have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (M := S) p
    have hd : ∀ x ∈ c.source, deriv (c ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun x hx =>
      ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas x) hc (mem_chart_source ℂ x) hx
    have hcont : ContinuousWithinAt
        (fun q => ‖IND.quarticComponent σ' c q‖ / ‖IND.quarticComponent σ c q‖) (c.source ∩ K) p := by
      refine (((hσ' c hc).mono inter_subset_left).norm p ⟨mem_chart_source ℂ p, hp⟩).div
        (((hσ c hc).mono inter_subset_left).norm p ⟨mem_chart_source ℂ p, hp⟩) ?_
      rw [norm_ne_zero_iff, IND.quarticComponent, mul_ne_zero_iff]
      exact ⟨pow_ne_zero _ (hd p (mem_chart_source ℂ p)), (hdir p hp).1⟩
    refine (hcont.mono_of_mem_nhdsWithin (inter_mem hmem self_mem_nhdsWithin)).congr_of_eventuallyEq
      ?_ ?_
    · filter_upwards [hmem] with q hq
      simp only [IND.quarticComponent, norm_mul]
      rw [mul_div_mul_left _ _ (norm_ne_zero_iff.2 (pow_ne_zero _
        (hd q hq)))]
    · simp only [IND.quarticComponent, norm_mul]
      rw [mul_div_mul_left _ _ (norm_ne_zero_iff.2 (pow_ne_zero _
        (hd p (mem_chart_source ℂ p))))]
  have hpos : ∀ p ∈ K, 0 < ‖σ' p‖ / ‖σ p‖ := fun p hp =>
    div_pos (norm_pos_iff.2 (hne' p hp)) (norm_pos_iff.2 (hdir p hp).1)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hK
    (⟨fun p : K => Real.log (‖σ' p‖ / ‖σ p‖), (hratio.log fun p hp => (hpos p hp).ne').domRestrict⟩ :
      C(K, ℝ))
  set φ : S → ℝ := fun p => Real.exp (g p) with hφ
  have hφc : Continuous φ := Real.continuous_exp.comp g.continuous
  have hφK : ∀ p ∈ K, (φ p : ℂ) * σ p = σ' p := fun p hp => by
    obtain ⟨h0, r, hr, e⟩ := hdir p hp
    have hgp : g p = Real.log (‖σ' p‖ / ‖σ p‖) := congrArg (fun h : C(K, ℝ) => h ⟨p, hp⟩) hg
    rw [hφ, e]
    congr 1
    simp only [hgp]
    rw [Real.exp_log (hpos p hp), e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 h0)]
  -- the glued section
  set τ : S → ℂ := fun p => if p ∈ O then (φ p : ℂ) * σ p else σ' p with hτ
  have hτcomp : ∀ (c : OpenPartialHomeomorph S ℂ) (p : S), IND.quarticComponent τ c p =
      if p ∈ O then (φ p : ℂ) * IND.quarticComponent σ c p else IND.quarticComponent σ' c p := by
    intro c p
    simp only [IND.quarticComponent, hτ]
    split_ifs <;> ring
  have hτc : ∀ c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (IND.quarticComponent τ c) c.source := by
    intro c hc
    refine (ContinuousOn.if (fun p hp => ?_) ?_ ?_).congr fun p _ => hτcomp c p
    · simp only [IND.quarticComponent]
      rw [mul_left_comm, hφK p (hfr hp.2)]
    · exact (((Complex.continuous_ofReal.comp hφc).continuousOn).mul (hσ c hc)).mono inter_subset_left
    · exact (hσ' c hc).mono inter_subset_left
  have hτ0 : ∀ p, τ p = 0 ↔ p ∈ Z.filter (· ∈ O) ∪ Z'.filter (· ∉ O) := fun p => by
    by_cases hp : p ∈ O <;> simp [hτ, hp, hzero, hzero', φ]
  have hfrO : ∀ q ∈ Z', q ∉ O → (closure O)ᶜ ∈ 𝓝 q := fun q hq hqO =>
    isClosed_closure.isOpen_compl.mem_nhds fun hcl =>
      hne' q (hfr ⟨hcl, fun hi => hqO (interior_subset hi)⟩) ((hzero' q).2 hq)
  set sg : S → ℤ := fun q => if q ∈ O then sgn q else sgn' q with hsg
  have hτsg : ∀ q ∈ Z.filter (· ∈ O) ∪ Z'.filter (· ∉ O), (sg q = 1 ∨ sg q = -1) ∧
      ∃ L : ℂ →L[ℝ] ℂ,
        HasFDerivAt (fun z => IND.quarticComponent τ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
          (chartAt ℂ q q) ∧ 0 < sg q * L.det := by
    intro q hq
    have htend : Tendsto (chartAt ℂ q).symm (𝓝 (chartAt ℂ q q)) (𝓝 q) :=
      (chartAt ℂ q).tendsto_symm (mem_chart_source ℂ q)
    rcases Finset.mem_union.1 hq with h | h <;> obtain ⟨hq', hqO⟩ := Finset.mem_filter.1 h
    · obtain ⟨hs, L, hL, hdet⟩ := hsgn q hq'
      refine ⟨by simpa [hsg, hqO] using hs, φ q • L, ?_, ?_⟩
      · have h0 : IND.quarticComponent σ (chartAt ℂ q)
            ((chartAt ℂ q).symm (chartAt ℂ q q)) = 0 := by
          rw [(chartAt ℂ q).left_inv (mem_chart_source ℂ q), IND.quarticComponent,
            (hzero q).2 hq', mul_zero]
        have hd := hasFDerivAt_smul_of_eq_zero (φ := fun z => φ ((chartAt ℂ q).symm z))
          (hφc.continuousAt.comp ((chartAt ℂ q).continuousAt_symm (mem_chart_target ℂ q))) hL h0
        simp only [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)] at hd
        refine hd.congr_of_eventuallyEq ?_
        filter_upwards [htend.eventually (hO.mem_nhds hqO)] with z hz
        rw [hτcomp, Complex.real_smul]
        exact if_pos hz
      · have hdet' : (φ q • L).det = φ q ^ 2 * L.det := by
          rw [ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
            Complex.finrank_real_complex]
        simp only [hsg, if_pos hqO, hdet']
        rw [mul_left_comm]
        exact mul_pos (pow_pos (Real.exp_pos _) 2) hdet
    · obtain ⟨hs, L, hL, hdet⟩ := hsgn' q hq'
      refine ⟨by simpa [hsg, hqO] using hs, L, hL.congr_of_eventuallyEq ?_,
        by simpa [hsg, hqO] using hdet⟩
      filter_upwards [htend.eventually (hfrO q hq' hqO)] with z hz
      rw [hτcomp]
      exact if_neg fun h => hz (subset_closure h)
  have e := sum_sgn_eq_sum_sgn hτc hτ0 hτsg hσ' hzero' hsgn'
  have hin : ∑ q ∈ Z.filter (· ∈ O), sg q = ∑ q ∈ Z.filter (· ∈ O), sgn q :=
    Finset.sum_congr rfl fun q hq => by rw [hsg]; exact if_pos (Finset.mem_filter.1 hq).2
  have hout : ∑ q ∈ Z'.filter (· ∉ O), sg q = ∑ q ∈ Z'.filter (· ∉ O), sgn' q :=
    Finset.sum_congr rfl fun q hq => by rw [hsg]; exact if_neg (Finset.mem_filter.1 hq).2
  have hdis : Disjoint (Z.filter (· ∈ O)) (Z'.filter (· ∉ O)) := by
    refine Finset.disjoint_left.2 fun q h h' => ?_
    simp only [Finset.mem_filter] at h h'
    exact h'.2 h.2
  rw [Finset.sum_union hdis, hin, hout, ← Finset.sum_filter_add_sum_filter_not Z' (· ∈ O)] at e
  linarith

end FloerAnalysis.Link
