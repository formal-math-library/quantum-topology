/-
The order of the turns of a domain at a crossing.
-/
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Juxtaposition
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Basic
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.EulerWeight

/-!
# The corners

Round a crossing the square of the pairing gains a turn in two opposite quarters, which are the
odd ones exactly when the turn of the field there is one.  So twice the order of the turns of a
domain is the sum over the quarters, corrected by the jump of the corner times one less twice the
turn.

## Main results

* `BorderedFloer.Strips.Adjunction.hasOrder_domainTurn_crossing`: the order at a crossing.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter HeegaardFloer BorderedFloer.DomainFiniteness
open FloerAnalysis FloerAnalysis.RegionIndex FloerAnalysis.TransverseField

noncomputable section

namespace BorderedFloer.Strips.Adjunction

/-- The derivative along its velocity of a function that vanishes on a curve is zero. -/
theorem fderiv_velocity_eq_zero_of_curve {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {c : Circle → S} {s : Circle}
    (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) {u : S → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 u (c s)) (h0 : ∀ᶠ t in 𝓝 s, u (c t) = 0) :
    fieldSlope u (fun _ => velocity c s) (c s) = 0 := by
  set φ := chartAt ℂ (c s)
  have hd := Gluing.hasDerivAt_velocity hc
  have hG : HasFDerivAt (u ∘ φ.symm) (fderiv ℝ (u ∘ φ.symm) (φ (c s))) (φ (c s)) :=
    (differentiableAt_comp_symm hu (chartAt_mem (c s)) (mem_chart_source ℂ _)).hasFDerivAt
  have h1 := hG.comp_hasDerivAt_of_eq (0 : ℝ) hd (by simp [φ])
  have ht : Tendsto (fun θ : ℝ => s * Circle.exp θ) (𝓝 0) (𝓝 s) := by
    simpa using (show Continuous fun θ : ℝ => s * Circle.exp θ from
      continuous_const.mul Circle.exp.continuous).tendsto 0
  have h2 : (u ∘ φ.symm) ∘ (fun θ : ℝ => φ (c (s * Circle.exp θ))) =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [(hc.continuousAt.tendsto.comp ht).eventually_mem
      (φ.open_source.mem_nhds (mem_chart_source ℂ _)), ht.eventually h0] with θ hθ hθ0
    simp only [Function.comp_apply] at hθ ⊢
    rw [φ.left_inv hθ, hθ0]
  exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const _ _)

/-- A point of a small circle in an open quarter. -/
theorem mem_sector_of_angle {j : ℕ} (hj : j < 4) {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hθ : θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2))) :
    (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ HeegaardFloer.sector (j : ZMod 4) := by
  have he : (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * (-Complex.I) ^ j =
      (r : ℂ) * Complex.exp (((θ - j * (π / 2) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h2 := hθ.2
  push_cast at h2
  have hlo : 0 < θ - j * (π / 2) := by linarith [hθ.1]
  have hhi : θ - j * (π / 2) < π / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rwa [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hr.le]
  · rw [ZMod.val_natCast_of_lt hj, he, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    exact mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhi⟩)
  · rw [ZMod.val_natCast_of_lt hj, he, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
    exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hlo (by linarith [Real.pi_pos]))

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {V : H.Surface → ℂ} {h : H.Surface → ℝ} {C : Finset H.Surface}
  {ψ : H.Surface → OpenPartialHomeomorph H.Surface ℂ} {ε₁ ε₂ : H.Surface → ℝ}
  {φ : H.Surface → ℝ} {n : H.Surface → ℤ}

/-- In a positive chart of a crossing the turn is one exactly when the two slopes have one
sign. -/
theorem turnTerm_eq_of_chart {x : H.Surface} (hx : x ∈ H.alphaSet ∩ H.betaSet)
    {Ψ : OpenPartialHomeomorph H.Surface ℂ} (hΨ : IsStraightening ⊤ x Ψ)
    (hax : ∀ y ∈ Ψ.source, (y ∈ H.alphaSet ↔ (Ψ y).im = 0) ∧ (y ∈ H.betaSet ↔ (Ψ y).re = 0))
    (W : H.Surface → ℂ) :
    turnTerm H W x = if 0 < fieldSlope (fun y => (Ψ y).re) W x *
      fieldSlope (fun y => (Ψ y).im) W x then 1 else 0 := by
  have hne : x ≠ H.puncture := fun e => puncture_notMem_betaSet (H := H) (e ▸ hx.2)
  obtain ⟨i, s, hs⟩ := exists_alphaCurve H hx.1 hne
  obtain ⟨j, t, ht⟩ : ∃ j t, H.beta j t = x := by
    simpa [AnalyticBorderedDiagram.betaSet] using hx.2
  have hΨa := isStraightening_mem_maximalAtlas hΨ
  obtain ⟨hre, him⟩ := contMDiffOn_coordinates hΨa
  have hnb := Ψ.open_source.mem_nhds hΨ.mem_source
  rw [turnTerm_eq W hne hs ht]
  set M := fderiv ℝ (Ψ ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) with hM
  have hu : (M (velocity (alphaCurve H i) s)).im = 0 := by
    rw [hM, ← (fieldSlope_coordinates hΨa hΨ.mem_source
      (fun _ => velocity (alphaCurve H i) s)).2, ← hs]
    refine fderiv_velocity_eq_zero_of_curve ((alphaCurve_spec H i).2 s (hs ▸ hne)).1
      ((him.contMDiffAt (hs.symm ▸ hnb)).of_le (by simp)) ?_
    filter_upwards [(alphaCurve_spec H i).1.continuous.continuousAt.preimage_mem_nhds
      (show Ψ.source ∈ 𝓝 (alphaCurve H i s) by rw [hs]; exact hnb)] with t' ht'
    exact (hax _ ht').1.1 (IndexAdditivity.range_alphaCurve_subset H i (mem_range_self t'))
  have hv : (M (velocity (H.beta j) t)).re = 0 := by
    rw [hM, ← (fieldSlope_coordinates hΨa hΨ.mem_source
      (fun _ => velocity (H.beta j) t)).1, ← ht]
    refine fderiv_velocity_eq_zero_of_curve ((H.circle_spec.1 j).1.contMDiff t)
      ((hre.contMDiffAt (ht.symm ▸ hnb)).of_le (by simp)) ?_
    filter_upwards [(H.circle_spec.1 j).1.isEmbedding.continuous.continuousAt.preimage_mem_nhds
      (show Ψ.source ∈ 𝓝 (H.beta j t) by rw [ht]; exact hnb)] with t' ht'
    exact (hax _ ht').2.1 (subset_iUnion (fun j => range (H.beta j)) j (mem_range_self t'))
  obtain ⟨e1, e2⟩ := fieldSlope_coordinates hΨa hΨ.mem_source W
  rw [e1, e2]
  exact if_congr (turn_iff_slopes (det_pos_at hΨ) hu hv
    (IndexAdditivity.transverse_alphaCurve H i j (hs.trans ht.symm))) rfl rfl

/-- The four quarters with their turns. -/
theorem two_mul_sum_quarterTurn (c : ℝ) (f : ZMod 4 → ℤ) :
    2 * ∑ j ∈ Finset.range 4, f (j : ZMod 4) * quarterTurn c j =
      ∑ j, f j + (f 0 - f 1 + f 2 - f 3) * (1 - 2 * if 0 < c then 1 else 0) := by
  rw [show ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 from Fin.sum_univ_four f]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, quarterTurn, zero_add]
  by_cases hc : 0 < c <;>
    simp [hc, show ¬ Odd 0 by decide, show Odd 1 by decide, show ¬ Odd 2 by decide,
      show Odd 3 by decide] <;> ring

/-- **The order of the turns at a crossing.** -/
theorem hasOrder_domainTurn_crossing (hV : IsAngularField H V)
    (hh : IsAdaptedHeight H V h C ψ ε₁ ε₂) (hφc : ContinuousOn φ (vertices H)ᶜ)
    (hφ1 : ∀ p ∈ H.alphaSet ∪ H.betaSet, φ p = 1)
    (hφ0 : ∀ p ∉ H.alphaSet ∪ H.betaSet,
      gradientPairing h V p ^ 2 ∈ Complex.slitPlane ∨ ∀ᶠ y in 𝓝 p, φ y = 0)
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ b ∈ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ a, n b = n a)
    {x y : H.Generator} (hxy : IndexAdditivity.HasCornerJumps n x y) {p : H.Surface}
    (hp : p ∈ H.alphaSet ∩ H.betaSet) :
    ∃ (c : OpenPartialHomeomorph (univ : Set H.Surface) ℂ) (m : ℤ),
      Manifold3.IsCrossingChart univ H.alphaSet H.betaSet p c ∧
      HasOrder (fun z => domainTurn H V h φ n ((chartAt ℂ p).symm z)) (chartAt ℂ p p) m ∧
      2 * m = ∑ j, n (quadrantPoint c j) +
        (x.1.indicator 1 p - y.1.indicator 1 p) * (1 - 2 * turnTerm H V p) := by
  classical
  obtain ⟨Ψ, hΨ, hax, hsre, hsim, hmodel⟩ := hh.crossing p hp
  have hcc := CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hΨa := isStraightening_mem_maximalAtlas hΨ
  set F := domainTurn H V h φ n with hF
  set G := fun z => F (Ψ.symm z) with hG
  have hxs := hΨ.mem_source
  have h0t : (0 : ℂ) ∈ Ψ.target := by
    rw [hΨ.target_eq]; exact Metric.mem_ball_self one_pos
  have hs0 : Ψ.symm 0 = p := by rw [← hΨ.map_self, Ψ.left_inv hxs]
  have hVp : V p ≠ 0 := fun h0 => hsre (by simp [fieldSlope, h0])
  have hpC : p ∉ C := fun hC => hh.notMem p hC (Or.inl hp.1)
  -- a punctured neighbourhood in which there is nothing else
  have hclean : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ Ψ.target ∧ Ψ.symm z ∈ (vertices H \ {p})ᶜ ∧
      Ψ.symm z ∉ C ∧ V (Ψ.symm z) ≠ 0 := by
    have h1 : ∀ᶠ q in 𝓝 p, q ∈ (vertices H \ {p})ᶜ ∧ q ∉ C ∧ V q ≠ 0 :=
      (((finite_vertices H).subset sdiff_subset).isClosed.isOpen_compl.eventually_mem
        (fun hm : p ∈ vertices H \ {p} => hm.2 (mem_singleton p))).and
        ((C.finite_toSet.isClosed.isOpen_compl.eventually_mem hpC).and
          (hV.finite_zeros.isClosed.isOpen_compl.eventually_mem hVp))
    have hc := (Ψ.continuousAt_symm h0t).tendsto
    rw [hs0] at hc
    exact (Ψ.open_target.eventually_mem h0t).and (hc.eventually h1)
  have hoff : ∀ z ∈ Ψ.target, Ψ.symm z ∈ (vertices H \ {p})ᶜ → z ≠ 0 →
      Ψ.symm z ∉ vertices H := fun z hz hv hz0 hm => by
    refine hv ⟨hm, fun e => hz0 ?_⟩
    rw [← Ψ.right_inv hz, mem_singleton_iff.1 e, hΨ.map_self]
  obtain ⟨m, hm⟩ : ∃ m, HasOrder G 0 m := by
    refine exists_hasOrder ?_
    filter_upwards [nhdsWithin_le_nhds hclean, self_mem_nhdsWithin] with z hz hz0
    refine ⟨(continuousAt_domainTurn hh hV.continuous hφc hφ1 hφ0 hn
      (hoff z hz.1 hz.2.1 hz0) fun _ => hz.2.2).comp (Ψ.continuousAt_symm hz.1), ?_⟩
    exact norm_ne_zero_iff.1 (by rw [hG, hF]; simp [norm_domainTurn])
  -- in the chart at the point
  set χ := chartAt ℂ p with hχ
  have hχs := mem_chart_source ℂ p
  obtain ⟨hdiff, -⟩ := injective_fderiv_chart hΨa hxs
  have hf0 : (Ψ ∘ χ.symm) (χ p) = 0 := by
    rw [Function.comp_apply, χ.left_inv hχs, hΨ.map_self]
  have hev : ∀ᶠ z in 𝓝 (χ p), z ∈ χ.target ∧ χ.symm z ∈ Ψ.source :=
    (χ.open_target.eventually_mem (χ.map_source hχs)).and
      ((χ.continuousAt_symm (χ.map_source hχs)).eventually_mem
        (Ψ.open_source.mem_nhds (by rwa [χ.left_inv hχs])))
  have hord : HasOrder (fun z => F (χ.symm z)) (χ p) m := by
    have h1 : HasOrder (fun z => (Ψ ∘ χ.symm) z - 0) (χ p) 1 := by
      simp only [sub_zero]
      refine hasOrder_of_hasFDerivAt hdiff.hasFDerivAt hf0 (det_pos_at hΨ) ?_
      filter_upwards [nhdsWithin_le_nhds hev] with z hz
      exact (Ψ.continuousAt hz.2).comp (χ.continuousAt_symm hz.1)
    have h2 := hm.comp h1 (by
      have := hdiff.continuousAt.tendsto
      rw [hf0] at this
      exact this.mono_left nhdsWithin_le_nhds)
    rw [mul_one] at h2
    refine h2.congr ?_
    filter_upwards [nhdsWithin_le_nhds hev] with z hz
    simp only [hG, Function.comp_apply, Ψ.left_inv hz.2]
  refine ⟨_, m, hcc, hord, ?_⟩
  -- the value quarter by quarter
  set a := fieldSlope (fun q => (Ψ q).re) V p * fieldSlope (fun q => (Ψ q).im) V p
  set nq : ZMod 4 → ℤ := fun j => n (quadrantPoint (CornerChart.onUniv Ψ) j)
  have hsum : m = ∑ j ∈ Finset.range 4, nq (j : ZMod 4) * quarterTurn a j := by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hclean
    refine eq_sum_of_arcs hm (θ := fun j : ℕ => (j : ℝ) * (π / 2))
      (fun j _ => mul_le_mul_of_nonneg_right (by exact_mod_cast j.le_succ) (by positivity))
      (by push_cast; ring) ?_
    filter_upwards [eventually_quarter_angle hV.continuous hΨ hmodel hsre hsim,
      self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε),
      nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with r hA (hr0 : 0 < r) hrε hr1 j hj
    obtain ⟨hq0, A, ja, jb, hAc, hAq, hja, hjb, hk⟩ := hA j
    set z : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
    have hz0 : ∀ θ, z θ ≠ 0 := fun θ =>
      mul_ne_zero (Complex.ofReal_ne_zero.2 hr0.ne') (Complex.exp_ne_zero _)
    have hzd : ∀ θ, dist (z θ) 0 < ε := fun θ => by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
        Real.norm_of_nonneg hr0.le]
      exact hrε
    have hzt : ∀ θ, z θ ∈ Ψ.target := fun θ => (hball (hzd θ)).1
    have hX : ∀ θ, chartPoint Ψ r θ ∉ vertices H := fun θ =>
      hoff _ (hzt θ) (hball (hzd θ)).2.1 (hz0 θ)
    have hyc : Continuous fun θ => chartPoint Ψ r θ :=
      Ψ.continuousOn_symm.comp_continuous (by fun_prop) hzt
    have hqc : Continuous fun θ => gradientPairing h V (chartPoint Ψ r θ) :=
      (hh.continuous_gradientPairing hV.continuous).comp hyc
    have htc : Continuous fun θ => φ (chartPoint Ψ r θ) := hφc.comp_continuous hyc hX
    have hin : ∀ θ ∈ Ioo ((j : ℝ) * (π / 2)) ((j + 1 : ℕ) * (π / 2)),
        chartPoint Ψ r θ ∉ H.alphaSet ∪ H.betaSet ∧
          n (chartPoint Ψ r θ) = nq (j : ZMod 4) := by
      intro θ hθ
      have hmem := mem_sector_of_angle hj hr0 hr1 hθ
      refine ⟨?_, CornerChart.apply_eq_quadrantPoint hn hcc hmem⟩
      have hs := sign_quarter j hθ
      rintro (hK | hK)
      · have h1 := (hax _ (Ψ.map_target (hzt θ))).1.1 hK
        rw [Ψ.right_inv (hzt θ)] at h1
        simp [z, Complex.exp_ofReal_mul_I_im, hr0.ne'] at h1
        simp [h1] at hs
      · have h1 := (hax _ (Ψ.map_target (hzt θ))).2.1 hK
        rw [Ψ.right_inv (hzt θ)] at h1
        simp [z, Complex.exp_ofReal_mul_I_re, hr0.ne'] at h1
        simp [h1] at hs
    have hend : ∀ i : ℕ, chartPoint Ψ r ((i : ℝ) * (π / 2)) ∈ H.alphaSet ∪ H.betaSet := by
      intro i
      have h1 := hax _ (Ψ.map_target (hzt ((i : ℝ) * (π / 2))))
      rw [Ψ.right_inv (hzt _)] at h1
      rcases Nat.even_or_odd i with hi | hi
      · refine Or.inl (h1.1.2 ?_)
        show ((r : ℂ) * Complex.exp ((((i : ℝ) * (π / 2) : ℝ) : ℂ) * Complex.I)).im = 0
        rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, ((cos_sin_axis i).1 hi).1,
          mul_zero]
      · refine Or.inr (h1.2.2 ?_)
        show ((r : ℂ) * Complex.exp ((((i : ℝ) * (π / 2) : ℝ) : ℂ) * Complex.I)).re = 0
        rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ((cos_sin_axis i).2 hi).1,
          mul_zero]
    have hab : (j : ℝ) * (π / 2) < ((j + 1 : ℕ) : ℝ) * (π / 2) := by
      push_cast
      linarith [Real.pi_pos]
    obtain ⟨L, hLc, hLe, hLd⟩ := exists_arc_lift (q := fun θ => gradientPairing h V
      (chartPoint Ψ r θ)) (t := fun θ => φ (chartPoint Ψ r θ)) (A := A) hab (nq (j : ZMod 4))
      hqc.continuousOn hq0 htc.continuousOn (hφ1 _ (hend j)) (hφ1 _ (hend (j + 1)))
      (fun θ hθ => (hφ0 _ (hin θ hθ).1).imp_right fun h0 => hyc.continuousAt.eventually h0)
      hAc hAq hja hjb
    refine ⟨L, hLc, fun θ hθ => ?_, by rw [hLd, hk]⟩
    rw [hLe θ hθ, zero_add, hG, hF]
    change _ = domainTurn H V h φ n (chartPoint Ψ r θ) /
      ‖domainTurn H V h φ n (chartPoint Ψ r θ)‖
    rw [norm_domainTurn, Complex.ofReal_one, div_one, domainTurn]
    split_ifs with hK
    · rw [hφ1 _ hK, turnPower_one]
    · rw [(hin θ ⟨hθ.1.lt_of_ne fun e => hK (e ▸ hend j),
        hθ.2.lt_of_ne fun e => hK (e ▸ hend (j + 1))⟩).2]
  obtain ⟨Ψ', hΨ', hax', hjump⟩ := hxy p hp
  have hjump' : nq 0 - nq 1 + nq 2 - nq 3 = x.1.indicator 1 p - y.1.indicator 1 p :=
    (CornerChart.alternatingSum_eq_of_isStraightening hn (n := ⊤) (n' := 1) (by simp) one_ne_zero
      hΨ hΨ' hax hax').trans hjump
  rw [hsum, two_mul_sum_quarterTurn, hjump', turnTerm_eq_of_chart hp hΨ hax V]

end BorderedFloer.Strips.Adjunction

end
