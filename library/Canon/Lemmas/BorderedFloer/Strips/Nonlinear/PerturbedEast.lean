/-
Perturbations that near east infinity are the limit times the exponential of something small.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedCurve
import Canon.Lemmas.BorderedFloer.EastInfinity
import Canon.Lemmas.BorderedFloer.CurveOccupancy

/-!
# Perturbations keeping the punctures at east infinity

Rays of different ends of arcs differ by the exponential of nothing small.  So a map that near a
puncture at east infinity is the limit times the exponential of something small runs along the
boundary on the same rays and, being holomorphic there, carries the same chord.  A perturbation
with the punctures of its limit and this property has curves with the chords of the limit as late
terms.

## Main definitions

* `BorderedFloer.Strips.IsExpNear`: the property.

## Main results

* `BorderedFloer.Strips.hasChord_of_argument`: chords from the argument.
* `BorderedFloer.Strips.hasChord_of_exp`: the chord is kept.
* `BorderedFloer.Strips.IsPerturbationFamily.eventually_chords`: families solving the equation
  near their punctures carry the chords.
* `BorderedFloer.Strips.IsPerturbation.eventually_isCurve_of_isExpNear`: the curves.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Metric HeegaardFloer StableMappingClass.Moduli

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

variable (H) in
/-- Two rays of ends of arcs that differ by the exponential of a small number are the same, and
the number is real. -/
theorem exists_ray_eq_of_exp : ∃ c > (0 : ℝ), c ≤ 1 ∧ ∀ (p p' : Fin (4 * k)) (r r' : ℝ) (w : ℂ),
    0 < r → 0 < r' → ‖w‖ < c →
    (r' : ℂ) * Complex.exp ((H.angle p' : ℂ) * Complex.I) =
      (r : ℂ) * Complex.exp ((H.angle p : ℂ) * Complex.I) * Complex.exp w → p = p' ∧ w.im = 0 := by
  have hπ := Real.pi_pos
  obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ : ∃ c, c ∈ Ioc (0 : ℝ) 1 ∧ ∀ p p' : Fin (4 * k), p ≠ p' →
      c < |H.angle p' - H.angle p| ∧ c < 2 * π - |H.angle p' - H.angle p| := by
    have h : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Ioc (0 : ℝ) 1 ∧ ∀ p p' : Fin (4 * k), p ≠ p' →
        c < |H.angle p' - H.angle p| ∧ c < 2 * π - |H.angle p' - H.angle p| := by
      refine Filter.Eventually.and (Ioc_mem_nhdsGT one_pos)
        (eventually_all.2 fun p => eventually_all.2 fun p' => ?_)
      by_cases hpp : p = p'
      · exact .of_forall fun c h => absurd hpp h
      obtain ⟨h1, h2⟩ := H.angle_spec.2 p
      obtain ⟨h3, h4⟩ := H.angle_spec.2 p'
      have ha : 0 < |H.angle p' - H.angle p| :=
        abs_pos.2 (sub_ne_zero.2 fun h => hpp (H.angle_spec.1.injective h.symm))
      have hb : |H.angle p' - H.angle p| < 2 * π := abs_lt.2 ⟨by linarith, by linarith⟩
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds ha),
        nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.2 hb))] with c h5 h6 _ using ⟨h5, h6⟩
    exact h.exists
  refine ⟨c, hc0, hc1, fun p p' r r' w hr hr' hw he => ?_⟩
  rw [← Real.exp_log hr, ← Real.exp_log hr', Complex.ofReal_exp, Complex.ofReal_exp,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add] at he
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  have him : H.angle p' = H.angle p + w.im + m * (2 * π) := by
    simpa [mul_assoc] using congrArg Complex.im hm
  have hwim := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw)
  have hm0 : p = p' → m = 0 := fun h => by
    subst h
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [Real.two_le_pi]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
      nlinarith [Real.two_le_pi]
  by_cases hpp : p = p'
  · obtain rfl : m = 0 := hm0 hpp
    subst hpp
    exact ⟨rfl, by simpa using him.symm⟩
  exfalso
  obtain ⟨h5, h6⟩ := hc p p' hpp
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
    nlinarith [neg_abs_le (H.angle p' - H.angle p)]
  · rw [Int.cast_zero, zero_mul, add_zero] at him
    rw [show H.angle p' - H.angle p = w.im by linarith] at h5
    exact absurd ((Complex.abs_im_le_norm w).trans_lt hw) h5.not_gt
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
    nlinarith [le_abs_self (H.angle p' - H.angle p)]

variable (H) in
/-- Two points of the chart on the rays, one the other times the exponential of a small number,
are on the same ray. -/
theorem exists_ray_of_exp : ∃ c > (0 : ℝ), c ≤ 1 ∧ ∀ (a a' : H.Surface) (w : ℂ), ‖w‖ < c →
    a ∈ H.endChart.source → a' ∈ H.endChart.source → a ≠ H.puncture →
    a ∈ H.alphaSet ∪ H.betaSet → a' ∈ H.alphaSet ∪ H.betaSet →
    H.endChart a' = H.endChart a * Complex.exp w →
      w.im = 0 ∧ ∀ i, a' ∈ range (H.arc i) ↔ a ∈ range (H.arc i) := by
  obtain ⟨c, hc, hc1, hray⟩ := exists_ray_eq_of_exp H
  refine ⟨c, hc, hc1, fun a a' w hw ha ha' hne hA hA' he => ?_⟩
  obtain ⟨hsrc, hctr, -, -, -⟩ := H.endChart_spec
  have hz : H.endChart a ≠ 0 := fun h => hne (H.endChart.injOn ha hsrc (h.trans hctr.symm))
  have hne' : a' ≠ H.puncture := fun h => by
    rw [h, hctr] at he
    exact mul_ne_zero hz (Complex.exp_ne_zero _) he.symm
  obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves ha hne hA
  obtain ⟨p', hp'⟩ := EastInfinity.exists_angle_of_mem_curves ha' hne' hA'
  obtain ⟨rfl, him⟩ := hray p p' ‖H.endChart a‖ ‖H.endChart a'‖ w (norm_pos_iff.2 hz)
    (norm_pos_iff.2 fun h => hne' (H.endChart.injOn ha' hsrc (h.trans hctr.symm))) hw
    (by rw [← hp, ← hp', he])
  have harc := CurveOccupancy.mem_arc_of_polar ha hp
  have harc' := CurveOccupancy.mem_arc_of_polar ha' hp'
  refine ⟨him, fun i => ?_⟩
  have huniq : ∀ {z : H.Surface}, z ≠ H.puncture → z ∈ range (H.arc (Z.matching p)) →
      z ∈ range (H.arc i) → i = Z.matching p := fun {z} hz h h' => by
    by_contra hi
    exact hz ((H.arc_spec.2 i _ hi).le ⟨h', h⟩)
  exact ⟨fun h => huniq hne' harc' h ▸ harc, fun h => huniq hne harc h ▸ harc'⟩

variable {X : Type} [TopologicalSpace X]

variable (H) in
/-- Near the points of `E` the maps are `u` times the exponential of something small. -/
def IsExpNear (E : Set X) (u : X → H.Surface) (U : ℕ → X → H.Surface) : Prop :=
  ∀ q ∈ E, ∀ ε > (0 : ℝ), ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, ∃ w : ℂ, ‖w‖ < ε ∧
    U a.1 a.2 ∈ H.endChart.source ∧
      H.endChart (U a.1 a.2) = H.endChart (u a.2) * Complex.exp w

/-- **A chord from the argument**: a map that near a boundary point is holomorphic in the chart
there, with an argument between the angles of the chord up to one, on the boundary among those of
the ends, and equal to those of the ends of the chord near the point, has this chord. -/
theorem hasChord_of_argument [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
    {g : X → H.Surface} {q : X} {c : Fin (4 * k) × Fin (4 * k)} (hlt : c.1 < c.2)
    (hqb : q ∈ (𝓡∂ 2).boundary X) (hg : Continuous g) (hgq : g q = H.puncture)
    {N : Set X} (hN : N ∈ 𝓝 q) {θ : X → ℝ} (hθc : ContinuousOn θ (N \ {q}))
    (hsrc : ∀ r ∈ N, g r ∈ H.endChart.source)
    (hθ : ∀ r ∈ N \ {q}, H.endChart (g r) ≠ 0 ∧
      H.endChart (g r) = (‖H.endChart (g r)‖ : ℂ) * Complex.exp ((θ r : ℂ) * Complex.I) ∧
      θ r ∈ Icc (H.angle c.2 - 1) (H.angle c.1 + 1))
    (hbd : ∀ r ∈ N \ {q}, r ∈ (𝓡∂ 2).boundary X → θ r ∈ range H.angle)
    (hends : ∀ U' ∈ 𝓝 q, ∀ a, a = c.1 ∨ a = c.2 →
      ∃ r ∈ (U' ∩ N ∩ (𝓡∂ 2).boundary X) \ {q}, θ r = H.angle a)
    (hhol : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e.target →
      param e z ∈ N → DifferentiableAt ℂ (fun a => H.endChart (g (param e a))) z) :
    H.HasChord g q c := by
  obtain ⟨-, hctr, -, -, -⟩ := H.endChart_spec
  obtain ⟨r, hr, e, he, x₀, hψ⟩ := EastInfinity.exists_halfDisc hqb hN
  set ψ := fun z : ℂ => e.symm (ofComplex (z + x₀)) with hψdef
  set S := Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} with hS
  obtain ⟨hψ0, htarget, hψc, hψm, hψi, hψb, hψn⟩ := hψ
  have h0S : (0 : ℂ) ∈ S := ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩
  have hne : ∀ z ∈ S, z ≠ 0 → ψ z ≠ q := fun z hz hz0 h =>
    hz0 (hψi hz h0S (h.trans hψ0.symm))
  obtain ⟨ρ, θR, θL, hρ, hρr, hRL, hR', hL', hin⟩ :=
    SectorPuncture.exists_argument_mem (f := fun z => H.endChart (g (ψ z)))
      (θ := fun z => θ (ψ z)) (Φ := range H.angle) hr
      (H.endChart.continuousOn.comp (hg.comp_continuousOn hψc) fun z hz => hsrc _ (hψm hz))
      (fun z hz => by
        have hz' : z ∈ S := ⟨hz.1, show (0 : ℝ) ≤ z.im from le_of_lt hz.2⟩
        exact ((hhol e he (z + x₀) (by simpa using hz.2) (htarget z hz')
          (hψm hz')).comp z (differentiableAt_id.add_const (x₀ : ℂ))
            ).differentiableWithinAt)
      (by simp only [hψ0, hgq, hctr])
      (fun z hz hz0 => (hθ _ ⟨hψm hz, hne z hz hz0⟩).1)
      (hθc.comp (hψc.mono sdiff_subset) fun z hz => ⟨hψm hz.1, hne z hz.1 hz.2⟩)
      (fun z hz hz0 => (hθ _ ⟨hψm hz, hne z hz hz0⟩).2)
      (finite_range _)
      (fun z hz him hz0 => hbd _ ⟨hψm ⟨hz, show (0 : ℝ) ≤ z.im from him.ge⟩,
        hne z ⟨hz, show (0 : ℝ) ≤ z.im from him.ge⟩ hz0⟩
        ((hψb z ⟨hz, show (0 : ℝ) ≤ z.im from him.ge⟩).2 him))
  have htaken : ∀ a, a = c.1 ∨ a = c.2 → H.angle a = θR ∨ H.angle a = θL := fun a ha => by
    obtain ⟨p, ⟨⟨⟨⟨z, hz, rfl⟩, -⟩, hpb⟩, hpq⟩, hθp⟩ :=
      hends (ψ '' (Metric.ball 0 r ∩ {z | 0 ≤ z.im})) (hψn _ hr le_rfl) a ha
    have him : z.im = 0 := (hψb z hz).1 hpb
    have hz0 : z ≠ 0 := fun h => hpq (by simp [h, ← hψ0, hψdef])
    rw [← hθp]
    rcases lt_or_gt_of_ne (fun h : z.re = 0 => hz0 (Complex.ext h him)) with h | h
    · exact .inr (hL' z hz.1 him h)
    · exact .inl (hR' z hz.1 him h)
  obtain ⟨hR2, hL1⟩ : H.angle c.2 = θR ∧ H.angle c.1 = θL := by
    have hcc := H.angle_spec.1 hlt
    rcases htaken c.1 (.inl rfl) with h1 | h1 <;> rcases htaken c.2 (.inr rfl) with h2 | h2 <;>
      first
      | exact ⟨h2, h1⟩
      | linarith
  refine ⟨hlt, N ∩ ψ '' (Metric.ball 0 ρ ∩ {z | 0 ≤ z.im}),
    inter_mem hN (hψn _ hρ hρr), θ, hθc.mono fun r hr => ⟨hr.1.1, hr.2⟩, ?_, ?_⟩
  · rintro _ ⟨⟨hrN, z, hz, rfl⟩, hrq⟩
    have hz0 : z ≠ 0 := fun h => hrq (by simp [h, ← hψ0, hψdef])
    exact ⟨hsrc _ hrN, (hθ _ ⟨hrN, hrq⟩).2.1, hR2 ▸ hL1 ▸ hin z hz.1 hz.2 hz0⟩
  · intro U' hU' a ha
    obtain ⟨p, ⟨⟨⟨hpU, hpN⟩, hpb⟩, hpq⟩, hθp⟩ := hends
      (U' ∩ (N ∩ ψ '' (Metric.ball 0 ρ ∩ {z | 0 ≤ z.im})))
      (inter_mem hU' (inter_mem hN (hψn _ hρ hρr))) a ha
    exact ⟨p, ⟨⟨hpU, hpb⟩, hpq⟩, hθp⟩

/-- **The chord is kept**: a map that near a puncture of a chord is holomorphic in the chart there
and is on a neighbourhood the map with the chord times the exponential of something small has the
same chord. -/
theorem hasChord_of_exp [ChartedSpace (EuclideanHalfSpace 2) X] [BorderedRiemannSurface X]
    {u g : X → H.Surface} {q : X}
    {c : Fin (4 * k) × Fin (4 * k)} (hqb : q ∈ (𝓡∂ 2).boundary X) (hu : H.HasChord u q c)
    (hg : Continuous g) (hgq : g q = H.puncture) {δ : ℝ}
    (hδ : δ ≤ 1) (hray : ∀ (a a' : H.Surface) (w : ℂ), ‖w‖ < δ →
      a ∈ H.endChart.source → a' ∈ H.endChart.source → a ≠ H.puncture →
      a ∈ H.alphaSet ∪ H.betaSet → a' ∈ H.alphaSet ∪ H.betaSet →
      H.endChart a' = H.endChart a * Complex.exp w →
        w.im = 0 ∧ ∀ i, a' ∈ range (H.arc i) ↔ a ∈ range (H.arc i))
    {N : Set X} (hN : N ∈ 𝓝 q) (huc : ContinuousOn u N)
    (hrel : ∀ r ∈ N, u r ∈ H.endChart.source ∧ (r ≠ q → u r ≠ H.puncture) ∧
      ∃ w : ℂ, ‖w‖ < δ ∧ g r ∈ H.endChart.source ∧
        H.endChart (g r) = H.endChart (u r) * Complex.exp w)
    (hbd : ∀ r ∈ N, r ≠ q → r ∈ (𝓡∂ 2).boundary X →
      u r ∈ H.alphaSet ∪ H.betaSet ∧ g r ∈ H.alphaSet ∪ H.betaSet)
    (hhol : ∀ e ∈ atlas (EuclideanHalfSpace 2) X, ∀ z : ℂ, 0 < z.im → ofComplex z ∈ e.target →
      param e z ∈ N → DifferentiableAt ℂ (fun a => H.endChart (g (param e a))) z) :
    H.HasChord g q c := by
  obtain ⟨hlt, N₀, hN₀, θ, hθc, hθ, hends⟩ := hu
  obtain ⟨hsrc₀, hctr, -, -, -⟩ := H.endChart_spec
  set ratio : X → ℂ := fun r => H.endChart (g r) / H.endChart (u r) with hratio
  have hu0 : ∀ r ∈ N, r ≠ q → H.endChart (u r) ≠ 0 := fun r hr hrq h =>
    (hrel r hr).2.1 hrq (H.endChart.injOn (hrel r hr).1 hsrc₀ (h.trans hctr.symm))
  have hlog : ∀ r ∈ N, r ≠ q → ∃ w : ℂ, ‖w‖ < δ ∧ ratio r = Complex.exp w ∧
      Complex.log (ratio r) = w ∧ ratio r ∈ Complex.slitPlane ∧
      H.endChart (g r) = H.endChart (u r) * Complex.exp w := fun r hr hrq => by
    obtain ⟨w, hw, -, he⟩ := (hrel r hr).2.2
    have hr' : ratio r = Complex.exp w := by
      show _ / _ = _
      rw [he, mul_div_cancel_left₀ _ (hu0 r hr hrq)]
    obtain ⟨hw1, hw2⟩ := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt (hw.trans_le hδ))
    refine ⟨w, hw, hr', ?_, ?_, he⟩
    · rw [hr', Complex.log_exp] <;> linarith [Real.two_le_pi]
    · rw [hr']
      refine Complex.mem_slitPlane_iff.2 (.inl ?_)
      rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩)
  set θ' : X → ℝ := fun r => θ r + (Complex.log (ratio r)).im with hθ'
  set M := N₀ ∩ interior N with hM
  have hMN : ∀ {r}, r ∈ M → r ∈ N := fun h => interior_subset h.2
  have hcont : ContinuousOn θ' (M \ {q}) := by
    refine (hθc.mono fun r hr => ⟨hr.1.1, hr.2⟩).add
      (Complex.continuous_im.comp_continuousOn (ContinuousOn.clog ?_ fun r hr => ?_))
    · refine ContinuousOn.div (H.endChart.continuousOn.comp hg.continuousOn fun r hr => ?_)
        (H.endChart.continuousOn.comp (huc.mono fun r hr => hMN hr.1)
          fun r hr => (hrel r (hMN hr.1)).1)
        fun r hr => hu0 r (hMN hr.1) hr.2
      obtain ⟨w, -, hs, -⟩ := (hrel r (hMN hr.1)).2.2
      exact hs
    · obtain ⟨w, -, -, -, hs, -⟩ := hlog r (hMN hr.1) hr.2
      exact hs
  have hpolar : ∀ r ∈ M \ {q}, g r ∈ H.endChart.source ∧
      H.endChart (g r) = (‖H.endChart (g r)‖ : ℂ) * Complex.exp ((θ' r : ℂ) * Complex.I) ∧
      θ' r ∈ Icc (H.angle c.2 - 1) (H.angle c.1 + 1) := fun r hr => by
    obtain ⟨w, hw, -, hwl, -, he⟩ := hlog r (hMN hr.1) hr.2
    obtain ⟨-, hpol, hI⟩ := hθ r ⟨hr.1.1, hr.2⟩
    obtain ⟨w', -, hs, -⟩ := (hrel r (hMN hr.1)).2.2
    refine ⟨hs, ?_, ?_⟩
    · rw [he, norm_mul, Complex.norm_exp, Complex.ofReal_mul, hθ']
      simp only [hwl, Complex.ofReal_add, add_mul, Complex.exp_add]
      conv_lhs => rw [hpol, ← Complex.re_add_im w, Complex.exp_add, ← Complex.ofReal_exp]
      ring
    · obtain ⟨hw1, hw2⟩ := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt (hw.trans_le hδ))
      simp only [hθ', hwl, mem_Icc]
      constructor <;> linarith [hI.1, hI.2]
  have hM0 : M ∈ 𝓝 q := inter_mem hN₀ (interior_mem_nhds.2 hN)
  have hboundary : ∀ r ∈ M \ {q}, r ∈ (𝓡∂ 2).boundary X →
      θ' r = θ r ∧ θ r ∈ range H.angle := fun r hr hrb => by
    obtain ⟨hmem, hq⟩ := hr
    obtain ⟨w, hw, -, hwl, -, he⟩ := hlog _ (hMN hmem) hq
    obtain ⟨hs, hune, w', -, hs', -⟩ := hrel _ (hMN hmem)
    obtain ⟨hA, hA'⟩ := hbd _ (hMN hmem) hq hrb
    refine ⟨?_, ?_⟩
    · simp only [hθ', hwl, (hray _ _ w hw hs hs' (hune hq) hA hA' he).1, add_zero]
    · obtain ⟨p, hp⟩ := EastInfinity.exists_angle_of_mem_curves hs (hune hq) hA
      obtain ⟨-, hpol, hI⟩ := hθ _ ⟨hmem.1, hq⟩
      have h1 := H.angle_spec.2 c.2
      have h2 := H.angle_spec.2 c.1
      exact ⟨p, (EastInfinity.eq_angle_of_exp_eq ⟨by linarith [hI.1, h1.1],
        by linarith [hI.2, h2.2]⟩ (mul_left_cancel₀
          (by simpa using norm_ne_zero_iff.2 (hu0 _ (hMN hmem) hq))
          (hpol.symm.trans hp))).symm⟩
  refine hasChord_of_argument hlt hqb hg hgq hM0 hcont
    (fun r hr => let ⟨_, _, hs, _⟩ := (hrel r (hMN hr)).2.2; hs)
    (fun r hr => ?_) (fun r hr hrb => ?_) (fun U' hU' a ha => ?_)
    fun e he z hz ht hzM => hhol e he z hz ht (hMN hzM)
  · obtain ⟨w, -, -, -, -, he⟩ := hlog r (hMN hr.1) hr.2
    exact ⟨he ▸ mul_ne_zero (hu0 r (hMN hr.1) hr.2) (Complex.exp_ne_zero _), (hpolar r hr).2⟩
  · obtain ⟨heq, hθr⟩ := hboundary r hr hrb
    exact heq ▸ hθr
  · obtain ⟨p, ⟨⟨⟨hpU, hpN⟩, hpb⟩, hpq⟩, hθp⟩ := hends (U' ∩ M) (inter_mem hU' hM0) a ha
    exact ⟨p, ⟨⟨⟨hpU.1, hpU.2⟩, hpb⟩, hpq⟩, (hboundary p ⟨hpU.2, hpq⟩ hpb).1.trans hθp⟩

/-- Small shifts keep the order of heights on the line at one. -/
theorem eventually_strictMono_heightShift {κ : Type*} [Fintype κ] {c : κ → ℂ}
    (ψ : ∀ l, ContDiffBump (c l)) :
    ∀ᶠ b in 𝓝 0, StrictMono fun t : ℝ => (heightShift ψ b (1 + t * Complex.I)).im := by
  filter_upwards [eventually_isHomeomorph_heightShift ψ] with b hhom
  set f : ℝ → ℝ := fun t => (heightShift ψ b (1 + t * Complex.I)).im
  have hline : ∀ t : ℝ, heightShift ψ b (1 + t * Complex.I) = 1 + f t * Complex.I :=
    fun t => Complex.ext (by simp) (by simp [f])
  have hinj : Function.Injective f := fun t t' h => by
    have := hhom.injective ((hline t).trans (h ▸ (hline t').symm))
    simpa using congrArg Complex.im this
  have hcont : Continuous f :=
    Complex.continuous_im.comp (hhom.continuous.comp (by fun_prop))
  refine (hcont.strictMono_of_inj hinj).resolve_right fun hanti => ?_
  set M := ∑ l, |b l|
  have hM : 0 ≤ M := Finset.sum_nonneg fun l _ => abs_nonneg _
  have hnear : ∀ t : ℝ, |f t - t| ≤ M := fun t => by
    have hf : f t - t = ∑ l, b l * ψ l (1 + t * Complex.I) := by
      simp [f, heightShift]
    rw [hf]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul, abs_of_nonneg (ψ l).nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) (ψ l).le_one
  have h := hanti (show (0 : ℝ) < 2 * M + 1 by linarith)
  linarith [(abs_le.1 (hnear 0)).2, (abs_le.1 (hnear (2 * M + 1))).1]

namespace IsPerturbationFamily

section Near

variable {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {E' : ℕ → Set X} {E₁ : Set X} (hU : IsPerturbationFamily H D V P₀ u Pm Pp E' P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

omit [BorderedRiemannSurface X] [Fintype ι] [Fintype κ] in
/-- Near a puncture of the limit the two maps take values in the chart. -/
theorem eventually_mem_source {q : X} (hq : q ∈ E) :
    ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, U a.1 a.2 ∈ H.endChart.source ∧ u a.2 ∈ H.endChart.source :=
  (hU.tendsto_pair hR q).eventually (prod_mem_nhds
    (H.endChart.open_source.mem_nhds ((hR.eq_puncture_iff q).2 hq ▸ H.endChart_spec.1))
    (H.endChart.open_source.mem_nhds ((hR.eq_puncture_iff q).2 hq ▸ H.endChart_spec.1)))

omit [BorderedRiemannSurface X] [Fintype ι] [Fintype κ] in
/-- Along the line at one late maps and the limit meet the same arcs. -/
theorem eventually_arcs_eq (hexp : IsExpNear H E₁ u U) {q : X} (hq : q ∉ Pm ∪ Pp)
    (hq₁ : q ∈ E → q ∈ E₁) :
    ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, a.2 ∈ (𝓡∂ 2).boundary X → a.2 ∉ E → (v a.2).re = 1 →
      ∀ i, U a.1 a.2 ∈ range (H.arc i) ↔ u a.2 ∈ range (H.arc i) := by
  have := hR.source.2
  have hP : ∀ᶠ r in 𝓝 q, r ∉ Pm ∪ Pp := hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hq
  by_cases hqE : q ∈ E
  swap
  · filter_upwards [hU.eventually_label hR fun h => hqE ((hR.eq_puncture_iff q).1 h),
      tendsto_snd.eventually hP] with a ha hP hb _ hre i
    exact (ha hb hP hre).2.2.2 i
  obtain ⟨δ, hδ, -, hray⟩ := exists_ray_of_exp H
  filter_upwards [hexp q (hq₁ hqE) δ hδ, hU.eventually_mem_source hR hqE, tendsto_snd.eventually hP]
    with a ⟨w, hw, _, he⟩ ⟨hs, hs'⟩ hP hb hE hre i
  have hE' : a.2 ∉ E' a.1 := fun h => by
    rw [(hU.eq_puncture_iff a.1 a.2).2 h, H.endChart_spec.2.1, eq_comm, mul_eq_zero,
      or_iff_left (Complex.exp_ne_zero _), ← H.endChart_spec.2.1] at he
    exact hE ((hR.eq_puncture_iff _).1 (H.endChart.injOn hs' H.endChart_spec.1 he))
  exact (hray _ _ w hw hs' hs (fun h => hE ((hR.eq_puncture_iff _).1 h))
    (by rcases hR.boundary a.2 ⟨hb, fun h => h.elim hP hE⟩ with h | h
        exacts [.inl h.2, .inr h.2])
    (by rcases hU.boundary a.1 a.2 ⟨hb, fun h => h.elim hP hE'⟩ with h | h
        exacts [.inl h.2, .inr h.2]) he).2 i

omit [BorderedRiemannSurface X] in
/-- Near two punctures of one height late terms separate the points. -/
theorem separates_of_isExpNear (hexp : IsExpNear H E₁ u U) {q q' : X} (hq : q ∈ E) (hq' : q' ∈ E)
    (hq₁ : q ∈ E₁) (hq₁' : q' ∈ E₁) (hne : q ≠ q') (hvv : v q = v q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E →
      D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 → U a.1 a.2.1 ≠ U a.1 a.2.2 := by
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (q, q') q rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (q, q') q' rfl).comp tendsto_snd)
  have := hR.source.2
  obtain ⟨c, hc, hapart⟩ := hR.apart q hq q' hq' hne hvv
  have hcore : ∀ {p}, p ∈ E → ∀ᶠ r in 𝓝 p, ∀ i, r ∉ D.core i := fun {p} hp => by
    filter_upwards [D.isClosed_iUnion_core.isOpen_compl.mem_nhds
      (show p ∈ (⋃ i, D.core i)ᶜ from fun h => let ⟨i, hi⟩ := mem_iUnion.1 h
        D.inside i p (D.core_subset i hi) (hR.punctures.2.1 (.inr hp)))] with r hr i hi
    exact hr (mem_iUnion.2 ⟨i, hi⟩)
  filter_upwards [hfst.eventually (hexp q hq₁ (c / 2) (half_pos hc)),
    hsnd.eventually (hexp q' hq₁' (c / 2) (half_pos hc)),
    tendsto_snd.eventually hapart,
    tendsto_fst.eventually (hU.tendsto_param.eventually
      (((continuous_snd).tendsto' (0 : D.Parameter) 0 rfl).eventually
        (eventually_isHomeomorph_heightShift D.bump))),
    tendsto_snd.eventually (((hcore hq).prod_inl_nhds q').and
      ((hcore hq').prod_inr_nhds q))] with a ⟨w, hw, _, he⟩ ⟨w', hw', _, he'⟩ hap hhom hcores
      h1 h2 hd hUU
  rw [D.deform_of_notMem_core _ hcores.1, D.deform_of_notMem_core _ hcores.2] at hd
  refine hap h1 h2 (hhom.injective hd) (w - w')
    ((norm_sub_le _ _).trans_lt (by linarith)) ?_
  rw [hUU, he'] at he
  rw [Complex.exp_sub, mul_div_assoc', ← he, mul_div_cancel_right₀ _ (Complex.exp_ne_zero _)]

omit [BorderedRiemannSurface X] in
/-- Near a puncture and another point of its height no arc is met twice at one height. -/
theorem arcs_of_isExpNear (hexp : IsExpNear H E₁ u U) (i : Fin (2 * k)) {q q' : X} (hq : q ∈ E)
    (hq' : q' ∉ Pm ∪ Pp) (hq₁ : q ∈ E₁) (hq₁' : q' ∈ E → q' ∈ E₁) (hne : q ≠ q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ E → a.2.2 ∉ E → (v a.2.1).re = 1 →
      D.deform (b a.1) a.2.1 = D.deform (b a.1) a.2.2 →
        U a.1 a.2.1 ∈ range (H.arc i) → U a.1 a.2.2 ∉ range (H.arc i) := by
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (q, q') q rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (q, q') q' rfl).comp tendsto_snd)
  have := hR.source.2
  have hqP : q ∉ Pm ∪ Pp := fun h => disjoint_left.1 hR.punctures.2.2.2 h hq
  have hcompl : ∀ {p}, p ∉ Pm ∪ Pp → ∀ᶠ r in 𝓝 p, r ∉ Pm ∪ Pp := fun hp =>
    hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hp
  filter_upwards [hfst.eventually (hU.eventually_arcs_eq hR hexp hqP fun _ => hq₁),
    hsnd.eventually (hU.eventually_arcs_eq hR hexp hq' hq₁'),
    tendsto_snd.eventually (((hcompl hqP).prod_inl_nhds q').and ((hcompl hq').prod_inr_nhds q)),
    tendsto_fst.eventually (hU.tendsto_param.eventually (D.eventually_exists_height hR.isStripMap)),
    tendsto_snd.eventually (show ∀ᶠ p : X × X in 𝓝 (q, q'), p.1 ≠ p.2 from
      (isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)]
    with a h1 h2 ⟨hP1, hP2⟩ hht hne' hE1 hE2 hre hd hi hi'
  have hb : ∀ {r : X}, (v r).re = 1 → r ∈ (𝓡∂ 2).boundary X := fun {r} h => by
    by_contra hr
    exact (hR.isStripMap.re_mem_Ioo hr).2.ne h
  have hd1 : D.deform (b a.1) a.2.1 = 1 + (D.deform (b a.1) a.2.1).im * Complex.I :=
    Complex.ext (by simp [D.deform_of_mem_boundary _ (hb hre), hre]) (by simp)
  obtain ⟨t', ht'⟩ := hht 1 (.inr rfl) (D.deform (b a.1) a.2.1).im
  simp only [Complex.ofReal_one] at ht'
  have hv1 := (ht' _ hP1).1 hd1
  have hv2 := (ht' _ hP2).1 (hd ▸ hd1)
  exact hne' ((hR.monotone t').2.2 i
    ⟨fun h => h.elim hP1 hE1, hv1, (h1 (hb hre) hE1 hre i).1 hi⟩
    ⟨fun h => h.elim hP2 hE2, hv2,
      (h2 (hb (by simp [hv2])) hE2 (by simp [hv2]) i).1 hi'⟩)

omit [BorderedRiemannSurface X] [Fintype ι] hR in
/-- Late deformed projections keep the order of heights on the line at one. -/
theorem eventually_strictMono_height :
    ∀ᶠ n in atTop, StrictMono fun t : ℝ =>
      (heightShift D.bump (b n).2 (1 + t * Complex.I)).im :=
  hU.tendsto_param.eventually (((continuous_snd).tendsto' (0 : D.Parameter) 0 rfl).eventually
    (eventually_strictMono_heightShift D.bump))

/-- A late term carries near a puncture the chord of the limit. -/
theorem hasChord_adapted {n : ℕ} (hreg : D.IsRegular (b n))
    (hC : IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)))
    (hvC : @IsStripMap X _ C (@DeformationData.deform X _ cs v ι κ _ D (b n)) Pm Pp)
    {δ : ℝ} (hδ : δ ≤ 1) (hray : ∀ (a a' : H.Surface) (w : ℂ), ‖w‖ < δ →
      a ∈ H.endChart.source → a' ∈ H.endChart.source → a ≠ H.puncture →
      a ∈ H.alphaSet ∪ H.betaSet → a' ∈ H.alphaSet ∪ H.betaSet →
      H.endChart a' = H.endChart a * Complex.exp w →
        w.im = 0 ∧ ∀ i, a' ∈ range (H.arc i) ↔ a ∈ range (H.arc i))
    {q : X} (hq : q ∈ E) {c : Fin (4 * k) × Fin (4 * k)} (hu : H.HasChord u q c)
    {N : Set X} (hN : N ∈ 𝓝 q)
    (hrel : ∀ r ∈ N, (r ≠ q → r ∉ Pm ∪ Pp ∪ E) ∧ u r ∈ H.endChart.source ∧ U n r ∈ V ∧
      ∃ w : ℂ, ‖w‖ < δ ∧ U n r ∈ H.endChart.source ∧
        H.endChart (U n r) = H.endChart (u r) * Complex.exp w)
    (hsol : ∀ r ∈ N, SolvesAt H D (P n) (b n) (U n) r) :
    H.HasChord (U n) q c := by
  have hiff := fun r => @IsAdapted.mem_boundary_iff X _ C cs inferInstance _ hC r
  have hsurf : @BorderedRiemannSurface X _ C := @IsAdapted.surface X _ C cs _ hC
  have hqb : q ∈ (𝓡∂ 2).boundary X := hR.punctures.2.1 (.inr hq)
  have hzero : ∀ r ∈ N, U n r = H.puncture ↔ u r = H.puncture := fun r hr => by
    obtain ⟨-, hs, -, w, -, hs', he⟩ := hrel r hr
    refine ⟨fun h => H.endChart.injOn hs H.endChart_spec.1 ?_,
      fun h => H.endChart.injOn hs' H.endChart_spec.1 ?_⟩
    · rw [h] at he
      simpa [H.endChart_spec.2.1, Complex.exp_ne_zero, eq_comm] using he
    · rw [he, h, H.endChart_spec.2.1, zero_mul]
  have hbd : ∀ r ∈ N, r ≠ q → r ∈ (𝓡∂ 2).boundary X →
      u r ∈ H.alphaSet ∪ H.betaSet ∧ U n r ∈ H.alphaSet ∪ H.betaSet := fun r hr hrq hb => by
    have hn := (hrel r hr).1 hrq
    refine ⟨?_, ?_⟩
    · rcases hR.boundary r ⟨hb, hn⟩ with h | h
      exacts [.inl h.2, .inr h.2]
    · rcases hU.boundary n r ⟨hb, fun h => h.elim (fun h => hn (.inl h)) fun h => hn (.inr
        ((hR.eq_puncture_iff r).1 ((hzero r hr).1 ((hU.eq_puncture_iff n r).2 h))))⟩ with h | h
      exacts [.inl h.2, .inr h.2]
  refine hasChord_congr hiff (@hasChord_of_exp k Z H X _ C hsurf u (U n) q c ((hiff q).2 hqb)
    (hasChord_congr (fun r => (hiff r).symm) hu) (hU.continuous n)
    ((hzero q (mem_of_mem_nhds hN)).2 ((hR.eq_puncture_iff q).2 hq)) δ hδ hray N hN
    hR.continuous.continuousOn
    (fun r hr => ⟨(hrel r hr).2.1, fun hrq h => (hrel r hr).1 hrq
      (.inr ((hR.eq_puncture_iff r).1 h)), (hrel r hr).2.2.2⟩)
    (fun r hr hrq hb => hbd r hr hrq ((hiff r).1 hb))
    fun e' he' z hz ht hzN => ?_)
  obtain ⟨-, -, hV, w, -, hs, -⟩ := hrel _ hzN
  have hnP : param e' z ∉ Pm ∪ Pp := fun h => hz.ne' (by
    have h1 := (@coord_im_eq_zero_iff X _ C _ _ he' _
      (param_mem_source e' ⟨hz.le, ht⟩)).2 (@IsStripMap.subset_boundary X _ C _ _ _ hvC _ h)
    rwa [coord_param e' ⟨hz.le, ht⟩] at h1)
  exact EastInfinity.differentiableAt_endChart_comp_of_eq (J := P n) (U := U n ∘ param e')
    ((hsol _ hzN).contMDiffAt_adapted hC he' hz ht)
    (((hU.split.2.2 n).2 _ (@IsStripMap.strip X _ C _ _ _ hvC _ hnP)).2 _ hV)
    ((hsol _ hzN).equation_adapted hR.isStripMap hreg hC he' hz ht) hs

omit [BorderedRiemannSurface X] in
/-- Late terms carry at a puncture the chord of the limit, if they are exponentially near it and
solve the equation near it. -/
theorem eventually_hasChord (hexp : IsExpNear H E₁ u U) {q : X} (hq : q ∈ E) (hq₁ : q ∈ E₁)
    (hsol : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, SolvesAt H D (P a.1) (b a.1) (U a.1) a.2) :
    ∀ᶠ n in atTop, ∀ c, H.HasChord u q c → H.HasChord (U n) q c := by
  obtain ⟨δ, hδ, hδ1, hray⟩ := exists_ray_of_exp H
  have := hR.source.2
  have hV : ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, U a.1 a.2 ∈ V :=
    (hU.tendsto q).eventually ((hR.eq_puncture_iff q).2 hq ▸ hU.split.1)
  have hiso : ∀ᶠ r : X in 𝓝 q, r ≠ q → r ∉ Pm ∪ Pp ∪ E := by
    filter_upwards [((hR.punctures.1.subset (sdiff_subset :
      (Pm ∪ Pp ∪ E) \ {q} ⊆ _)).isClosed.isOpen_compl).mem_nhds fun h => h.2 rfl]
      with r hr hne h using hr ⟨h, hne⟩
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1
    ((hexp q hq₁ δ hδ).and (hV.and ((hU.eventually_mem_source hR hq).and
      (((tendsto_snd : Tendsto Prod.snd (atTop ×ˢ 𝓝 q) _).eventually hiso).and hsol))))
  filter_upwards [hpa, hU.tendsto_param.eventually (D.eventually_exists_adapted hR.isStripMap),
    hU.tendsto_param.eventually D.eventually_regular] with n hn hC hreg c hc
  have hrel : ∀ r ∈ {r | pb r}, (r ≠ q → r ∉ Pm ∪ Pp ∪ E) ∧ u r ∈ H.endChart.source ∧ U n r ∈ V ∧
      ∃ w : ℂ, ‖w‖ < δ ∧ U n r ∈ H.endChart.source ∧
        H.endChart (U n r) = H.endChart (u r) * Complex.exp w := fun r hr => by
    obtain ⟨h1, h2, h3, h4, -⟩ := hP hn hr
    exact ⟨h4, h3.2, h2, h1⟩
  exact hC.elim fun C₁ h => @hasChord_adapted k Z H X _ C₁ cs _ v ι κ _ _ D V P₀ u Pm Pp E P b U
    x y ρs E' hU hR n hreg h.1 h.2 δ hδ1 hray q hq c hc _ hpb hrel
    fun r hr => (hP hn hr).2.2.2.2

end Near

section Terms

variable {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hU : IsPerturbationFamily H D V P₀ u Pm Pp (fun _ => E) P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

omit [BorderedRiemannSurface X] in
/-- Late terms carry the chords of the limit, if they solve the equation near their punctures. -/
theorem eventually_chords (hexp : IsExpNear H E u U) (hsol : ∀ q ∈ E,
      ∀ᶠ a : ℕ × X in atTop ×ˢ 𝓝 q, SolvesAt H D (P a.1) (b a.1) (U a.1) a.2) :
    ∀ᶠ n in atTop, ∃ (t : Fin ρs.length → ℝ)
      (lab : E → Fin ρs.length × (Fin (4 * k) × Fin (4 * k))),
      StrictMono t ∧ BijOn lab univ {l | l.2 ∈ ρs[(l.1 : ℕ)]} ∧
        ∀ q : E, D.deform (b n) q = 1 + t (lab q).1 * Complex.I ∧
          H.HasChord (U n) q (lab q).2 := by
  obtain ⟨t, lab, ht, hlab, hch⟩ := hR.chords
  have hfin : E.Finite := hR.punctures.1.subset subset_union_right
  have := hfin.to_subtype
  filter_upwards [eventually_all.2 fun q : E => hU.eventually_hasChord hR hexp q.2 q.2 (hsol q q.2),
    hU.eventually_strictMono_height] with n hn hmono
  refine ⟨fun l => (heightShift D.bump (b n).2 (1 + t l * Complex.I)).im, lab,
    hmono.comp ht, hlab, fun q => ⟨?_, hn q _ (hch q).2⟩⟩
  rw [D.deform_of_mem_boundary (b n) (hR.punctures.2.1 (.inr q.2)), (hch q).1]
  exact Complex.ext (by simp) (by simp)

end Terms

end IsPerturbationFamily

namespace IsPerturbation

variable {C : ChartedSpace (EuclideanHalfSpace 2) X} [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hU : IsPerturbation H D V P₀ u Pm Pp (fun _ => E) P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

/-- **Late terms are curves with the chords of the limit**, if the punctures are those of the limit
and near them the maps are the limit times the exponential of something small. -/
theorem eventually_isCurve_of_isExpNear (hexp : IsExpNear H E u U) :
    ∀ᶠ n in atTop, ∀ C : ChartedSpace (EuclideanHalfSpace 2) X,
      IsAdapted C (cy := cs) (@DeformationData.deform X _ cs v ι κ _ D (b n)) →
      @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C (P n) x y ρs Pm Pp E (U n)
        (@DeformationData.deform X _ cs v ι κ _ D (b n)) :=
  hU.eventually_isCurve hR
    (fun _ hq _ hq' hne hvv => hU.separates_of_isExpNear hR hexp hq hq' hq hq' hne hvv)
    (fun i _ hq _ hq' hne _ => hU.arcs_of_isExpNear hR hexp i hq hq' hq id hne) hR.nonempty_chords
    (hU.eventually_chords hR hexp fun _ _ => .of_forall fun a => hU.solvesAt a.1 a.2)

end IsPerturbation

end BorderedFloer.Strips
