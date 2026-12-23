/-
End profiles and the sides to which they turn the arcs near the puncture.
-/
import Canon.Lemmas.BorderedFloer.Gluing.RayArc
import Canon.Lemmas.BorderedFloer.Gluing.Velocity
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Push

/-!
# Profiles at the puncture

A profile takes prescribed values on finitely many rays, so it exists.  A point `z` of the ray of
an end is turned by it to `± i z` by the side of the end.  An arc runs outwards along one of its
two rays and inwards along the other, and their sides are opposite, so the turn leaves the whole
arc to one side.

## Main results

* `BorderedFloer.Strips.Adjunction.exists_isEndProfile`: profiles exist.
* `BorderedFloer.Strips.Adjunction.hasDerivAt_component_velocity`: the velocity of a curve in
  any chart is the derivative there.
* `BorderedFloer.Strips.Adjunction.exists_arc_side`: the turn is to one side of every arc.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.TransverseField
  BorderedFloer.DomainFiniteness

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- **There are end profiles.** -/
theorem exists_isEndProfile : ∃ f, IsEndProfile H f := by
  classical
  set d : Fin (4 * k) → ℂ := fun q => Complex.exp ((H.angle q : ℂ) * Complex.I) with hd
  have hinj : Function.Injective d := fun p q h => H.angle_spec.1.injective
    (EastInfinity.eq_angle_of_exp_eq ⟨(H.angle_spec.2 p).1, (H.angle_spec.2 p).2.le⟩ h)
  set P : Fin (4 * k) → ℂ → ℝ := fun q w =>
    ∏ p ∈ Finset.univ.erase q, ‖w - d p‖ with hP
  set g : ℂ → ℝ := fun w => ∑ q, (endSign Z q : ℝ) * (P q w / P q (d q)) with hg
  have hgc : Continuous g := by fun_prop
  have hval : ∀ q, g (d q) = endSign Z q := fun q => by
    rw [hg]
    simp only
    rw [Finset.sum_eq_single q]
    · rw [div_self, mul_one]
      exact Finset.prod_ne_zero_iff.2 fun p hp =>
        norm_ne_zero_iff.2 (sub_ne_zero.2 (hinj.ne (Finset.ne_of_mem_erase hp).symm))
    · intro p _ hp
      have : P p (d q) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hp.symm, Finset.mem_univ _⟩) (by simp)
      simp [this]
    · exact fun h => (h (Finset.mem_univ q)).elim
  refine ⟨fun z => clamp (g (z / (‖z‖ : ℂ))), ?_, fun z => abs_clamp_le _, fun q r hr => ?_⟩
  · refine (continuous_clamp.comp hgc).comp_continuousOn (continuousOn_id.div
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn fun z hz => ?_)
    simpa using hz
  · have hn : ‖(r : ℂ) * d q‖ = r := by
      simp [hd, Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
    show clamp (g ((r : ℂ) * d q / (‖(r : ℂ) * d q‖ : ℂ))) = endSign Z q
    rw [hn, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), hval]
    refine clamp_eq ?_
    rcases endSign_eq (Z := Z) q with h | h <;> simp [h]

section Velocity

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- The component of the velocity in a chart is the derivative of the curve in the chart. -/
theorem hasDerivAt_component_velocity {c : Circle → S} {θ : ℝ}
    (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c (Circle.exp θ)) {ψ : OpenPartialHomeomorph S ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hx : c (Circle.exp θ) ∈ ψ.source) :
    HasDerivAt (fun t : ℝ => ψ (c (Circle.exp t)))
      (component (fun _ => velocity c (Circle.exp θ)) ψ (c (Circle.exp θ))) θ := by
  set p := c (Circle.exp θ) with hp
  have h1 : HasDerivAt (fun t : ℝ => chartAt ℂ p (c (Circle.exp t)))
      (velocity c (Circle.exp θ)) θ := by
    have h := (Gluing.hasDerivAt_velocity hc).scomp_of_eq θ
      ((hasDerivAt_id θ).sub_const θ) (by simp)
    simpa [Function.comp_def, ← Circle.exp_add, hp] using h
  have h2 := ((ChartChange.hasStrictDerivAt (IsManifold.chart_mem_maximalAtlas p) hψ
    (mem_chart_source ℂ p) hx).hasDerivAt).comp θ h1
  refine h2.congr_of_eventuallyEq ?_
  have hct : ContinuousAt (fun t : ℝ => c (Circle.exp t)) θ :=
    hc.continuousAt.comp Circle.exp.continuous.continuousAt
  filter_upwards [hct.preimage_mem_nhds
    ((chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p))] with t ht
  simp only [Function.comp_apply]
  rw [(chartAt ℂ p).left_inv ht]

omit [RiemannSurface S] in
/-- The side of a field along a velocity may be read in any chart. -/
theorem im_conj_component_mul {ψ : OpenPartialHomeomorph S ℂ} (v : ℂ) (V : S → ℂ) (p : S) :
    (conj (component (fun _ => v) ψ p) * component V ψ p).im =
      Complex.normSq (deriv (ψ ∘ (chartAt ℂ p).symm) (chartAt ℂ p p)) * (conj v * V p).im := by
  rw [component, component, map_mul, mul_mul_mul_comm, ← Complex.normSq_eq_conj_mul_self,
    Complex.im_ofReal_mul]

end Velocity

/-- **Near the puncture the turn leaves every arc to one side.** -/
theorem exists_arc_side {f : ℂ → ℝ} (hf : IsEndProfile H f) :
    ∃ σ : Fin (2 * k) → ℝ, (∀ i, σ i ≠ 0) ∧ ∀ i s, s ≠ 1 → H.arc i s ∈ H.endChart.source →
      0 < σ i * (conj (component (fun _ => velocity (H.arc i) s) H.endChart (H.arc i s)) *
        (spin f (H.endChart (H.arc i s)) * H.endChart (H.arc i s))).im := by
  classical
  have hout : ∀ i, ∃ q, Z.matching q = i ∧
      StrictMonoOn (Gluing.rayParameter H q) (Ioo 0 1) := fun i => by
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < (Finset.univ.filter fun q =>
      Z.matching q = i).card by rw [Z.card_fiber i]; norm_num)
    obtain rfl : Z.matching q = i := (Finset.mem_filter.1 hq).2
    rcases Gluing.strictMono_or_strictAnti_rayParameter H q with h | h
    · exact ⟨q, rfl, h⟩
    · exact ⟨Z.partner q, Z.matching_partner q, (Gluing.rayParameter_opposite H
        (Z.matching_partner q).symm (Z.partner_ne q).symm).2 h⟩
  choose out hout hmono using hout
  refine ⟨fun i => endSign Z (out i), fun i => ?_, fun i s hs hsrc => ?_⟩
  · rcases endSign_eq (Z := Z) (out i) with h | h <;> simp [h]
  obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioo 0 (2 * π), Circle.exp θ = s := by
    refine ⟨Gluing.circleAngle s, ⟨(Gluing.circleAngle_mem s).1,
      lt_of_le_of_ne (Gluing.circleAngle_mem s).2 fun h => hs ?_⟩, Gluing.exp_circleAngle s⟩
    rw [← Gluing.exp_circleAngle s, h, Circle.exp_two_pi]
  have hne := Gluing.arc_exp_ne H i hθ
  obtain ⟨q, hq, hr₀, hpt⟩ := Gluing.exists_rayPoint H (mem_range_self _) hsrc hne
  set r₀ := ‖H.endChart (H.arc i (Circle.exp θ))‖ with hr₀def
  set ρ := Gluing.rayParameter H q with hρ
  have hρθ : ρ r₀ = θ := by
    have h := (Gluing.rayParameter_spec H q hr₀).2
    rw [hq, ← hpt] at h
    rw [hρ, ← Gluing.circleAngle_exp (Gluing.rayParameter_spec H q hr₀).1,
      (H.arc_spec.1 i).1.injective h, Gluing.circleAngle_exp hθ]
  have hchart : ∀ r ∈ Ioo (0 : ℝ) 1, H.endChart (H.arc i (Circle.exp (ρ r))) =
      (r : ℂ) * Complex.exp ((H.angle q : ℂ) * Complex.I) := fun r hr => by
    rw [← hq, (Gluing.rayParameter_spec H q hr).2, (Gluing.rayPoint_spec H q hr).2.2.1]
  -- the sign with which the radius grows along the arc
  obtain ⟨δ, hδ, hmon⟩ : ∃ δ : ℤ, endSign Z q = δ * endSign Z (out i) ∧
      ∀ a ∈ Ioo (0 : ℝ) 1, ∀ b ∈ Ioo (0 : ℝ) 1, a < b → 0 < (δ : ℝ) * (ρ b - ρ a) := by
    rcases Z.eq_or_eq_partner (hq.trans (hout i).symm) with h | h
    · refine ⟨1, by simp [h], fun a ha b hb hab => ?_⟩
      rw [hρ, h]
      simpa using hmono i ha hb hab
    · refine ⟨-1, by simp [h, endSign_partner], fun a ha b hb hab => ?_⟩
      have := (Gluing.rayParameter_opposite H (Z.matching_partner (out i)).symm
        (Z.partner_ne (out i)).symm).1 (hmono i) ha hb hab
      rw [hρ, h]
      simpa using this
  -- the parameters near `θ` are those of the ray
  have hnear : ∀ᶠ t in 𝓝 θ, ∃ r ∈ Ioo (0 : ℝ) 1, ρ r = t := by
    have ha : r₀ / 2 ∈ Ioo (0 : ℝ) 1 := ⟨half_pos hr₀.1, by linarith [hr₀.1, hr₀.2]⟩
    have hb : (r₀ + 1) / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
    have h1 := hmon _ ha _ hr₀ (by linarith [hr₀.1])
    have h2 := hmon _ hr₀ _ hb (by linarith [hr₀.2])
    rw [hρθ] at h1 h2
    have hnhds : uIcc (ρ (r₀ / 2)) (ρ ((r₀ + 1) / 2)) ∈ 𝓝 θ := by
      refine Icc_mem_nhds ?_ ?_
      · rcases le_or_gt (δ : ℝ) 0 with hd | hd
        · exact (min_le_right _ _).trans_lt (by nlinarith)
        · exact (min_le_left _ _).trans_lt (by nlinarith)
      · rcases le_or_gt (δ : ℝ) 0 with hd | hd
        · exact lt_of_lt_of_le (by nlinarith) (le_max_left _ _)
        · exact lt_of_lt_of_le (by nlinarith) (le_max_right _ _)
    have hsub : uIcc (r₀ / 2) ((r₀ + 1) / 2) ⊆ Ioo (0 : ℝ) 1 :=
      (ordConnected_Ioo.uIcc_subset ha hb)
    filter_upwards [hnhds] with t ht
    obtain ⟨r, hr, hrt⟩ := intermediate_value_uIcc
      ((Gluing.continuousOn_rayParameter H q).mono hsub) ht
    exact ⟨r, hsub hr, hrt⟩
  -- the curve in the chart and its radius
  set e := Complex.exp ((H.angle q : ℂ) * Complex.I) with he
  set z : ℝ → ℂ := fun t => H.endChart (H.arc i (Circle.exp t)) with hz
  set w := component (fun _ => velocity (H.arc i) (Circle.exp θ)) H.endChart
    (H.arc i (Circle.exp θ)) with hw
  have hd : HasDerivAt z w θ :=
    hasDerivAt_component_velocity ((H.arc_spec.1 i).2.2.1 _ hs).1 (endChart_mem H) hsrc
  have hw0 : w ≠ 0 := mul_ne_zero (ChartChange.deriv_ne_zero
    (IsManifold.chart_mem_maximalAtlas _) (endChart_mem H) (mem_chart_source ℂ _) hsrc)
    ((H.arc_spec.1 i).2.2.1 _ hs).2
  have hee : conj e * e = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, he,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  set R : ℝ → ℝ := fun t => (z t * conj e).re with hR
  have hRz : ∀ r ∈ Ioo (0 : ℝ) 1, R (ρ r) = r := fun r hr => by
    simp only [hR, hz, hchart r hr, mul_assoc]
    rw [mul_comm e, hee]
    simp
  have hRd : HasDerivAt R (w * conj e).re θ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ (hd.mul_const (conj e))
  have hRθ : R θ = r₀ := by rw [← hρθ, hRz _ hr₀]
  have hline : HasDerivAt (fun t => (R t : ℂ) * e) w θ := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hnear] with t ⟨r, hr, hrt⟩
    subst hrt
    rw [hRz r hr]
    exact (hchart r hr).symm
  have hwe : w = ((w * conj e).re : ℂ) * e :=
    hline.unique ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ hRd).mul_const e)
  set R' := (w * conj e).re with hR'
  have hR'0 : R' ≠ 0 := fun h => hw0 (by rw [hwe, h]; simp)
  have hnonneg : 0 ≤ (δ : ℝ) * R' := by
    refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hRd).const_mul (δ : ℝ)) ?_
    filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with t ⟨r, hr, hrt⟩ ht
    subst hrt
    rw [slope_def_field, hRz r hr, hRθ]
    rcases lt_trichotomy r r₀ with hlt | heq | hgt
    · have h := hmon r hr r₀ hr₀ hlt
      rw [hρθ] at h
      rcases le_or_gt (δ : ℝ) 0 with hd0 | hd0
      · exact mul_nonneg_of_nonpos_of_nonpos hd0
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by nlinarith))
      · exact mul_nonneg hd0.le (div_nonneg_of_nonpos (by linarith) (by nlinarith))
    · exact absurd (heq ▸ hρθ) ht
    · have h := hmon r₀ hr₀ r hr hgt
      rw [hρθ] at h
      rcases le_or_gt (δ : ℝ) 0 with hd0 | hd0
      · exact mul_nonneg_of_nonpos_of_nonpos hd0
          (div_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith))
      · exact mul_nonneg hd0.le (div_nonneg (by linarith) (by nlinarith))
  have hpos : 0 < (δ : ℝ) * R' := lt_of_le_of_ne hnonneg fun h => by
    rcases mul_eq_zero.1 h.symm with h0 | h0
    · rcases endSign_eq (Z := Z) q with hq' | hq' <;>
        simp [Int.cast_eq_zero.1 h0, hq'] at hδ
    · exact hR'0 h0
  have hzθ : z θ = (r₀ : ℂ) * e := by rw [← hρθ]; exact hchart r₀ hr₀
  show 0 < (endSign Z (out i) : ℝ) * (conj w * (spin f (z θ) * z θ)).im
  rw [hzθ, he, hf.spin_ray q hr₀.1, ← he, hwe, hδ]
  have hcalc : conj ((R' : ℂ) * e) *
      (((δ * endSign Z (out i) : ℤ) : ℂ) * Complex.I * ((r₀ : ℂ) * e)) =
      ((R' * ((δ * endSign Z (out i) : ℤ) : ℝ) * r₀ : ℝ) : ℂ) * Complex.I := by
    rw [map_mul, Complex.conj_ofReal]
    calc _ = (R' : ℂ) * ((δ * endSign Z (out i) : ℤ) : ℂ) * (r₀ : ℂ) * Complex.I *
          (conj e * e) := by ring
      _ = _ := by rw [hee]; push_cast; ring
  rw [hcalc, Complex.mul_I_im, Complex.ofReal_re]
  have hsq : (endSign Z (out i) : ℝ) * (endSign Z (out i) : ℝ) = 1 := by
    rcases endSign_eq (Z := Z) (out i) with h | h <;> simp [h]
  calc (0 : ℝ) < (δ : ℝ) * R' * r₀ := mul_pos hpos hr₀.1
    _ = _ := by push_cast; linear_combination (-(δ : ℝ) * R' * r₀) * hsq

end BorderedFloer.Strips.Adjunction
