/-
The arcs of a bordered diagram outside a disc about the puncture.
-/
import Canon.Lemmas.BorderedFloer.CompactDiagram.Curves
import Canon.Lemmas.BorderedFloer.CompactDiagram.Rim

/-!
# The arcs outside the disc

## Main results

* `BorderedFloer.IsDiscComplement.exists_arc`: an arc of a bordered diagram outside the disc.
-/

open Filter Function Metric Module Set Topology
open BorderedFloer.Gluing HeegaardFloer
open scoped ComplexConjugate Manifold ContDiff Real

noncomputable section

namespace BorderedFloer

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- Outside the disc an arc is one interval of its parameters, at whose ends the radius in the chart
increases into the interval. -/
theorem exists_arc_interval (i : Fin (2 * k)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ a c : ℝ, 0 < c ∧ 0 < a ∧ a + c < 2 * π ∧
      range (H.arc i) \ H.endChart.symm '' ball 0 r =
        (fun t => H.arc i (Circle.exp (a + t * c))) '' Icc 0 1 ∧
      ∀ t₀ : ℝ, t₀ = 0 ∨ t₀ = 1 → ∃ (q : Fin (4 * k)) (ρ : ℝ → ℝ), Z.matching q = i ∧ ρ t₀ = r ∧
        0 < (1 - 2 * t₀) * deriv ρ t₀ ∧ ∀ᶠ t in 𝓝 t₀, ρ t ∈ Ioo (0 : ℝ) 1 ∧
          H.arc i (Circle.exp (a + t * c)) = rayPoint H q (ρ t) ∧ ContDiffAt ℝ ∞ ρ t := by
  obtain ⟨q, hq, hmono⟩ : ∃ q, Z.matching q = i ∧ StrictMonoOn (rayParameter H q) (Ioo 0 1) := by
    obtain ⟨q, hq⟩ := Finset.card_pos.1 ((Z.card_fiber i).symm ▸ two_pos)
    have hq : Z.matching q = i := (Finset.mem_filter.1 hq).2
    obtain h | h := strictMono_or_strictAnti_rayParameter H q
    · exact ⟨q, hq, h⟩
    · exact ⟨Z.partner q, (Z.matching_partner q).trans hq,
        (rayParameter_opposite H (Z.matching_partner q).symm (Z.partner_ne q).symm).2 h⟩
  subst hq
  obtain ⟨hlt, himg⟩ := arc_diff_disc H hmono hr
  have hanti := (rayParameter_opposite H (Z.matching_partner q).symm (Z.partner_ne q).symm).1 hmono
  set A := rayParameter H q r with hA
  set B := rayParameter H (Z.partner q) r with hB
  have hc := sub_pos.2 hlt
  refine ⟨A, B - A, hc, (rayParameter_spec H q hr).1.1, ?_, ?_, ?_⟩
  · rw [add_sub_cancel]
    exact (rayParameter_spec H _ hr).1.2
  · rw [himg]
    ext x
    constructor
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨(θ - A) / (B - A), ⟨div_nonneg (sub_nonneg.2 hθ.1) hc.le,
        (div_le_one hc).2 (sub_le_sub_right hθ.2 A)⟩, ?_⟩
      show H.arc _ (Circle.exp (A + (θ - A) / (B - A) * (B - A))) = _
      rw [div_mul_cancel₀ _ hc.ne', add_sub_cancel]
    · rintro ⟨t, ht, rfl⟩
      exact ⟨_, ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, rfl⟩
  · rintro t₀ (rfl | rfl)
    · obtain ⟨ρ, h0, h⟩ := exists_radius H (q := q) (a := A) (c := B - A) (u₀ := 0) hr hc.ne'
        (by simp [hA])
      refine ⟨q, ρ, rfl, h0, ?_, h.mono fun t ht => ⟨ht.1, ht.2.1, ht.2.2.1⟩⟩
      simpa using (pos_iff_pos_of_mul_pos (h.self_of_nhds.2.2.2.1 hmono)).1 hc
    · obtain ⟨ρ, h0, h⟩ := exists_radius H (q := Z.partner q) (a := A) (c := B - A) (u₀ := 1) hr
        hc.ne' (by rw [← hB]; ring)
      refine ⟨Z.partner q, ρ, Z.matching_partner q, h0, ?_, h.mono fun t ht =>
        ⟨ht.1, ?_, ht.2.2.1⟩⟩
      · have := neg_of_mul_neg_right (h.self_of_nhds.2.2.2.2 hanti) hc.le
        linarith
      · rw [← ht.2.1, Z.matching_partner]

/-- The velocity of an arc whose parameter runs at the speed `c`. -/
theorem mfderiv_arc_exp (i : Fin (2 * k)) {a c t : ℝ} (ht : a + t * c ∈ Ioo 0 (2 * π)) :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun t => H.arc i (Circle.exp (a + t * c))) t ∧
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun t => H.arc i (Circle.exp (a + t * c))) t (1 : ℝ) =
        c • velocity (H.arc i) (Circle.exp (a + t * c)) ∧
      velocity (H.arc i) (Circle.exp (a + t * c)) ≠ 0 := by
  have hne : Circle.exp (a + t * c) ≠ 1 := fun h => arc_exp_ne H i ht (by
    rw [h, (H.arc_spec.1 i).2.1])
  obtain ⟨hsm, hv⟩ := (H.arc_spec.1 i).2.2.1 _ hne
  obtain ⟨h1, h2⟩ := mfderiv_circle_eq_velocity hsm
  have h3 : HasFDerivAt (fun u : ℝ => (u - t) * c) (ContinuousLinearMap.toSpanSingleton ℝ c) t := by
    simpa using (((hasDerivAt_id t).sub_const t).mul_const c).hasFDerivAt
  have h4 : (fun u : ℝ => H.arc i (Circle.exp (a + u * c))) =
      (fun θ : ℝ => H.arc i (Circle.exp (a + t * c) * Circle.exp θ)) ∘ fun u => (u - t) * c :=
    funext fun u => by
      rw [comp_apply, ← Circle.exp_add]
      ring_nf
  refine ⟨ContMDiffAt.comp (g := fun θ => H.arc i (Circle.exp θ)) (f := fun u : ℝ => a + u * c) t
    (arc_exp_regular H i ht).1
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contMDiff.contMDiffAt, ?_, hv⟩
  have h5 : (t - t) * c = 0 := by rw [sub_self, zero_mul]
  obtain ⟨M, hM, hM1⟩ : ∃ M : ℝ →L[ℝ] ℂ, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ)
      (fun θ : ℝ => H.arc i (Circle.exp (a + t * c) * Circle.exp θ)) ((t - t) * c) M ∧
        M 1 = velocity (H.arc i) (Circle.exp (a + t * c)) := by
    rw [h5]
    exact ⟨_, h1.hasMFDerivAt, h2⟩
  have h6 := HasMFDerivAt.comp t hM h3.hasMFDerivAt
  rw [h4, h6.mfderiv, ← hM1]
  refine (congrArg M ?_).trans (M.map_smul c 1)
  exact (one_mul c).trans (mul_one c).symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

omit H in
/-- The image of the velocity of a curve that starts or ends at `t`. -/
theorem mfderiv_apply_mfderivWithin {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] {a : ℝ → S}
    {f : S → Y} {g : ℝ → Y} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) a (Icc 0 1) t)
    (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) f (a t)) (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t)
    (h : f ∘ a =ᶠ[𝓝[Icc 0 1] t] g) {w : ℂ} (hw : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) g t (1 : ℝ) = w) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) f (a t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) a (Icc 0 1) t (1 : ℝ)) = w := by
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) t :=
    (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt
  have h1 := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t ha.hasMFDerivWithinAt
  have h2 := hg.hasMFDerivAt.hasMFDerivWithinAt.congr_of_eventuallyEq h (h.eq_of_nhdsWithin ht)
  exact (DFunLike.congr_fun (hu.eq h1 h2) (1 : ℝ)).trans hw

namespace IsDiscComplement

variable {H} {r : ℝ} {Φ : S → H.Surface}

/-- **The arcs.** Outside the disc an arc runs from boundary to boundary, transversely to it. -/
theorem exists_arc [IsManifold (𝓡∂ 2) ∞ S] (h : IsDiscComplement H r Φ) (hr : r ∈ Ioo (0 : ℝ) 1)
    (i : Fin (2 * k)) : ∃ a : ℝ → S,
      (ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ a (Icc 0 1) ∧ InjOn a (Icc 0 1) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, (𝓡∂ 2).IsBoundaryPoint (a t) ↔ t = 0 ∨ t = 1) ∧
        Manifold.IsOutwardPointing (𝓡∂ 2) (a 0)
          (-mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) a (Icc 0 1) 0 (1 : ℝ)) ∧
        Manifold.IsOutwardPointing (𝓡∂ 2) (a 1)
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) a (Icc 0 1) 1 (1 : ℝ))) ∧
      Φ '' (a '' Icc 0 1) = range (H.arc i) \ H.endChart.symm '' ball 0 r ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ (s : Circle) (c : ℝ), Φ (a t) = H.arc i s ∧ c ≠ 0 ∧
        velocity (H.arc i) s ≠ 0 ∧ mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ (a t)
          (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) a (Icc 0 1) t (1 : ℝ)) = c • velocity (H.arc i) s := by
  obtain ⟨a₀, c, hc, ha₀, hac, himg, hend⟩ := exists_arc_interval H i hr
  set b : ℝ → H.Surface := fun t => H.arc i (Circle.exp (a₀ + t * c))
  have hI : ∀ t ∈ Icc (0 : ℝ) 1, a₀ + t * c ∈ Ioo 0 (2 * π) := fun t ht =>
    ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x, Φ x = b t := fun t ht => by
    have h1 := himg.ge (mem_image_of_mem b ht)
    exact h.range_eq.ge h1.2
  have : Nonempty S := ⟨(hmem 0 ⟨le_rfl, zero_le_one⟩).choose⟩
  choose! a ha using hmem
  have hinj : InjOn b (Icc 0 1) := fun s hs t ht hst => by
    have h1 := congrArg circleAngle ((H.arc_spec.1 i).1.injective hst)
    rw [circleAngle_exp (hI s hs), circleAngle_exp (hI t ht)] at h1
    exact mul_right_cancel₀ hc.ne' (add_left_cancel h1)
  have hsm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ a (Icc 0 1) := fun t ht =>
    h.lift ((mfderiv_arc_exp H i (hI t ht)).1.contMDiffWithinAt.congr ha (ha t ht))
  have hvel : ∀ t ∈ Icc (0 : ℝ) 1, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) Φ (a t)
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) a (Icc 0 1) t (1 : ℝ)) =
        c • velocity (H.arc i) (Circle.exp (a₀ + t * c)) := fun t ht => by
    obtain ⟨h1, h2, -⟩ := mfderiv_arc_exp H i (hI t ht)
    exact mfderiv_apply_mfderivWithin ht ((hsm t ht).mdifferentiableWithinAt (by simp))
      (h.contMDiff.mdifferentiable (by simp) _) (h1.mdifferentiableAt (by simp))
      (eventuallyEq_of_mem self_mem_nhdsWithin ha) h2
  have h01 : ∀ t : ℝ, t = 0 ∨ t = 1 → t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  have hbd : ∀ t : ℝ, t = 0 ∨ t = 1 → (𝓡∂ 2).IsBoundaryPoint (a t) := fun t ht => by
    obtain ⟨q, ρ, -, hρ, -, h1⟩ := hend t ht
    have h2 : b t = rayPoint H q r := h1.self_of_nhds.2.1.trans (by rw [hρ])
    rw [h.isBoundaryPoint_iff, ha t (h01 t ht), h2]
    refine mem_image_of_mem _ (mem_sphere_zero_iff_norm.2 ?_)
    simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr.1]
  -- the ends point to the puncture
  have hout : ∀ t : ℝ, t = 0 ∨ t = 1 → ∀ v : TangentSpace (𝓡∂ 2) (a t),
      v = (2 * t - 1) • mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) a (Icc 0 1) t (1 : ℝ) →
        Manifold.IsOutwardPointing (𝓡∂ 2) (a t) v := fun t ht v hv => by
    obtain ⟨q, ρ, -, hρ, hpos, h1⟩ := hend t ht
    obtain ⟨hs, -⟩ := h.boundary_spec hr (hbd t ht)
    set E := Complex.exp ((H.angle q : ℂ) * Complex.I) with hE
    have h2 : HasDerivAt (fun s => (ρ s : ℂ) * E) (((deriv ρ t : ℝ) : ℂ) * E) t :=
      ((h1.self_of_nhds.2.2.differentiableAt (by simp)).hasDerivAt.ofReal_comp).mul_const E
    have h3 : (H.endChart ∘ Φ) ∘ a =ᶠ[𝓝[Icc 0 1] t] fun s => (ρ s : ℂ) * E := by
      filter_upwards [self_mem_nhdsWithin, h1.filter_mono nhdsWithin_le_nhds] with s hs h2
      have h3 : b s = rayPoint H q (ρ s) := h2.2.1
      rw [comp_apply, comp_apply, ha s hs, h3, (rayPoint_spec H q h2.1).2.2.1]
    have h4 := mfderiv_apply_mfderivWithin (h01 t ht)
      ((hsm t (h01 t ht)).mdifferentiableWithinAt (by simp))
      ((h.contMDiffAt_coordinate hs).mdifferentiableAt (by simp))
      h2.hasFDerivAt.hasMFDerivAt.mdifferentiableAt h3 (w := ((deriv ρ t : ℝ) : ℂ) * E) (by
        rw [h2.hasFDerivAt.hasMFDerivAt.mfderiv]
        exact one_smul ℝ _)
    refine h.isOutwardPointing hr (hbd t ht) (w := (2 * t - 1) • (((deriv ρ t : ℝ) : ℂ) * E)) ?_ ?_
    · rw [hv, map_smul]
      exact congrArg _ h4
    · have h5 : H.endChart (Φ (a t)) = r * E := (h3.eq_of_nhdsWithin (h01 t ht)).trans (by rw [hρ])
      have h6 : conj (r * E) * ((2 * t - 1) • (((deriv ρ t : ℝ) : ℂ) * E)) =
          ((r * ((2 * t - 1) * deriv ρ t) : ℝ) : ℂ) := by
        have h7 : conj E * E = 1 := by
          rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hE,
            Complex.norm_exp_ofReal_mul_I]
          simp
        rw [map_mul, Complex.conj_ofReal, Complex.real_smul]
        push_cast
        linear_combination (r * ((2 * t - 1) * ((deriv ρ t : ℝ) : ℂ)) : ℂ) * h7
      rw [h5, h6, Complex.ofReal_re]
      nlinarith [mul_pos hr.1 hpos]
  refine ⟨a, ⟨hsm, ?_, fun t ht => ⟨fun hx => ?_, hbd t⟩, ?_, ?_⟩, ?_, fun t ht =>
    ⟨_, c, ha t ht, hc.ne', (mfderiv_arc_exp H i (hI t ht)).2.2, hvel t ht⟩⟩
  · exact fun s hs t ht hst => hinj hs ht ((ha s hs).symm.trans ((congrArg Φ hst).trans (ha t ht)))
  · obtain ⟨hs, hn⟩ := h.boundary_spec hr hx
    rw [ha t ht] at hs hn
    obtain ⟨q, hq, -, hqt⟩ := exists_rayPoint H (mem_range_self _) hs (arc_exp_ne H i (hI t ht))
    obtain ⟨q₀, ρ₀, hq₀, hρ₀, -, h₀⟩ := hend 0 (Or.inl rfl)
    obtain ⟨q₁, ρ₁, hq₁, hρ₁, -, h₁⟩ := hend 1 (Or.inr rfl)
    have e₀ : b 0 = rayPoint H q₀ r := h₀.self_of_nhds.2.1.trans (by rw [hρ₀])
    have e₁ : b 1 = rayPoint H q₁ r := h₁.self_of_nhds.2.1.trans (by rw [hρ₁])
    have e : b t = rayPoint H q r := hqt.trans (by rw [hn])
    have hne : q₁ ≠ q₀ := fun he => zero_ne_one (hinj (h01 0 (Or.inl rfl)) (h01 1 (Or.inr rfl))
      (e₀.trans (by rw [e₁, he])))
    have h2 := (Z.eq_or_eq_partner (hq₁.trans hq₀.symm)).resolve_left hne
    obtain h3 | h3 := Z.eq_or_eq_partner (hq.trans hq₀.symm)
    · exact Or.inl (hinj ht (h01 0 (Or.inl rfl)) (by rw [e, e₀, h3]))
    · exact Or.inr (hinj ht (h01 1 (Or.inr rfl)) (by rw [e, e₁, h3, h2]))
  · exact hout 0 (Or.inl rfl) _ (by rw [mul_zero, zero_sub, neg_one_smul])
  · exact hout 1 (Or.inr rfl) _ (by norm_num)
  · rw [himg, image_image]
    exact image_congr ha

end IsDiscComplement

end BorderedFloer
