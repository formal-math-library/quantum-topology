/-
The ends of an edge of a graph in star charts, for the smooth models of marked surfaces.
-/
import Canon.Lemmas.MarkedSurface.Crossings
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Star
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel.Compatible

/-!
# The ends of an edge

An edge of a graph that starts at the centre of a star chart runs, for a short time, along one
ray of the star, at increasing distance from the centre.  A thin rectangle round a piece of this
ray is, after a linear change of coordinates, a chart in which the graph is the real axis and
which has the same upper side as a given chart of the edge.

## Main results

* `Canon.exists_edgeGerm`: the ray at the start of an edge.
* `Canon.exists_endChart`: the rectangle.
-/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- The ray that an edge leaves along, in a chart centred at its start: the direction, the time
`δ` and the distance from the centre. -/
structure IsEdgeGerm (χ : OpenPartialHomeomorph X ℂ) (h : ℝ → X) (u : ℂ) (δ : ℝ) : Prop where
  pos : 0 < δ
  le_third : δ ≤ 1 / 3
  norm_eq_one : ‖u‖ = 1
  mem_source : ∀ t ∈ Icc 0 δ, h t ∈ χ.source
  apply_eq : ∀ t ∈ Icc 0 δ, χ (h t) = (‖χ (h t)‖ : ℂ) * u
  strictMonoOn : StrictMonoOn (fun t => ‖χ (h t)‖) (Icc 0 δ)
  norm_zero : ‖χ (h 0)‖ = 0

/-- **The ray at the start of an edge.** -/
theorem exists_edgeGerm [T2Space X] {L : Set X} {χ : OpenPartialHomeomorph X ℂ} {dirs : Finset ℂ}
    (hdirs : ∀ u ∈ dirs, ‖u‖ = 1)
    (hL : ∀ y ∈ χ.source, y ∈ L ↔ χ y ∈ _root_.MarkedSurface.star dirs)
    {h : ℝ → X} (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1))
    (hhL : h '' Icc 0 1 ⊆ L) (h0 : h 0 ∈ χ.source) (hχ0 : χ (h 0) = 0) :
    ∃ u ∈ dirs, ∃ δ, IsEdgeGerm χ h u δ := by
  obtain ⟨O, hOo, hO0, hOs⟩ := mem_nhdsWithin.1
    (hc 0 ⟨le_rfl, zero_le_one⟩ (χ.open_source.mem_nhds h0))
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hOo 0 hO0
  obtain ⟨δ, hδ, hδε, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < ε ∧ δ ≤ 1 / 3 :=
    ⟨min (ε / 2) (1 / 3), lt_min (half_pos hε) (by norm_num),
      (min_le_left _ _).trans_lt (half_lt_self hε), min_le_right _ _⟩
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (by linarith)
  have hsrc : ∀ t ∈ Icc 0 δ, h t ∈ χ.source := fun t ht => hOs ⟨hεO (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    exact ht.2.trans_lt hδε), hsub ht⟩
  have hcχ : ContinuousOn (fun t => χ (h t)) (Icc 0 δ) :=
    χ.continuousOn.comp (hc.mono hsub) hsrc
  have hne : ∀ t ∈ Ioc 0 δ, χ (h t) ≠ 0 := fun t ht h' =>
    ht.1.ne' (hi (hsub ⟨ht.1.le, ht.2⟩) ⟨le_rfl, zero_le_one⟩
      (χ.injOn (hsrc t ⟨ht.1.le, ht.2⟩) h0 (h'.trans hχ0.symm)))
  have hray : ∀ t ∈ Ioc 0 δ, ∃ u ∈ dirs, χ (h t) = (‖χ (h t)‖ : ℂ) * u := by
    intro t ht
    obtain ⟨u, hu, s, hs, heq⟩ := exists_pos_of_mem_star
      ((hL _ (hsrc t ⟨ht.1.le, ht.2⟩)).1 (hhL (mem_image_of_mem h (hsub ⟨ht.1.le, ht.2⟩))))
      (hne t ht)
    refine ⟨u, hu, ?_⟩
    rw [heq, norm_mul, hdirs u hu, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
  -- the direction is constant
  have hdirc : ContinuousOn (fun t => χ (h t) / (‖χ (h t)‖ : ℂ)) (Ioc 0 δ) :=
    (hcχ.mono Ioc_subset_Icc_self).div
      (Complex.continuous_ofReal.comp_continuousOn (hcχ.mono Ioc_subset_Icc_self).norm)
      fun t ht => by exact_mod_cast norm_ne_zero_iff.2 (hne t ht)
  have hdir : ∀ t ∈ Ioc 0 δ, ∀ u : ℂ, χ (h t) = (‖χ (h t)‖ : ℂ) * u →
      χ (h t) / (‖χ (h t)‖ : ℂ) = u := fun t ht u hu => by
    rw [div_eq_iff (by exact_mod_cast norm_ne_zero_iff.2 (hne t ht)), mul_comm]
    exact hu
  obtain ⟨u, hu, hu'⟩ := hray δ ⟨hδ, le_rfl⟩
  have hconst : ∀ t ∈ Ioc 0 δ, χ (h t) = (‖χ (h t)‖ : ℂ) * u := by
    intro t ht
    obtain ⟨v, hv, hv'⟩ := hray t ht
    have := isPreconnected_Ioc.constant_of_mapsTo dirs.finite_toSet.isDiscrete hdirc
      (fun s hs => by
        obtain ⟨w, hw, hw'⟩ := hray s hs
        show χ (h s) / (‖χ (h s)‖ : ℂ) ∈ (dirs : Set ℂ)
        rw [hdir s hs w hw']
        exact hw) ht ⟨hδ, le_rfl⟩
    rw [hdir t ht v hv', hdir δ ⟨hδ, le_rfl⟩ u hu'] at this
    rw [← this]
    exact hv'
  have hz : ‖χ (h 0)‖ = 0 := by simp [hχ0]
  have heq : ∀ t ∈ Icc 0 δ, χ (h t) = (‖χ (h t)‖ : ℂ) * u := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp [hχ0]
    · exact hconst t ⟨ht0, ht.2⟩
  refine ⟨u, hu, δ, hδ, hδ3, hdirs u hu, hsrc, heq, ?_, hz⟩
  refine ContinuousOn.strictMonoOn_of_injOn_Icc hδ.le (by simp [hχ0]) hcχ.norm ?_
  intro s hs t ht hst
  refine hi (hsub hs) (hsub ht) (χ.injOn (hsrc s hs) (hsrc t ht) ?_)
  rw [heq s hs, heq t ht]
  exact congrArg (fun r : ℝ => (r : ℂ) * u) hst

/-- The linear map of the plane taking the unit vector `u` to `1`, followed by the flips of the
real axis by `w` and of the imaginary axis by `v`. -/
def rayChart {u : ℂ} (hu : u ≠ 0) {w v : ℝ} (hw : w ≠ 0) (hv : v ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z => ⟨w * (z / u).re, v * (z / u).im⟩
      map_add' := fun z z' => by
        apply Complex.ext <;> simp [add_div, mul_add]
      map_smul' := fun c z => by
        apply Complex.ext <;> simp [mul_div_assoc, Complex.mul_re, Complex.mul_im] <;> ring
      invFun := fun z => (⟨z.re / w, z.im / v⟩ : ℂ) * u
      left_inv := fun z => by
        show (⟨w * (z / u).re / w, v * (z / u).im / v⟩ : ℂ) * u = z
        rw [mul_div_cancel_left₀ _ hw, mul_div_cancel_left₀ _ hv, Complex.eta, div_mul_cancel₀ _ hu]
      right_inv := fun z => by
        apply Complex.ext <;> simp [mul_div_cancel_right₀ _ hu, mul_div_cancel₀ _ hw,
          mul_div_cancel₀ _ hv] }

/-- The value of `Canon.rayChart`. -/
theorem rayChart_apply {u : ℂ} (hu : u ≠ 0) {w v : ℝ} (hw : w ≠ 0) (hv : v ≠ 0) (z : ℂ) :
    rayChart hu hw hv z = (⟨w * (z / u).re, v * (z / u).im⟩ : ℂ) := rfl

/-- A chart of the edge near a piece of its first ray: linear in the star chart, the graph the
real axis, the edge over an interval of times, the upper side that of `ψ`. -/
structure IsEndChartOn (L : Set X) (χ ψ : OpenPartialHomeomorph X ℂ) (h : ℝ → X) (w : ℝ)
    (t₁ t₂ : ℝ) (c : OpenPartialHomeomorph X ℂ) : Prop where
  agrees : ∀ q ∈ c.source, AgreesAffinely χ c q
  source_subset : c.source ⊆ χ.source ∩ ψ.source
  graph_iff : ∀ q ∈ c.source, q ∈ L ↔ (c q).im = 0
  mem_source_iff : ∀ t ∈ Icc (0 : ℝ) 1, h t ∈ c.source ↔ t ∈ Ioo t₁ t₂
  apply_eq : ∀ t ∈ Ioo t₁ t₂, c (h t) = ((w * ‖χ (h t)‖ : ℝ) : ℂ)
  pos_iff : ∀ q ∈ c.source, (0 < (c q).im ↔ 0 < (ψ q).im)

/-- **A chart round a piece of the first ray.** -/
theorem exists_endChart [T2Space X] {L : Set X} {χ ψ : OpenPartialHomeomorph X ℂ}
    {dirs : Finset ℂ} (hdirs : ∀ u ∈ dirs, ‖u‖ = 1)
    (hL : ∀ y ∈ χ.source, y ∈ L ↔ χ y ∈ _root_.MarkedSurface.star dirs)
    {h : ℝ → X} (hc : ContinuousOn h (Icc 0 1)) (hi : InjOn h (Icc 0 1))
    {u : ℂ} (hu : u ∈ dirs) {δ : ℝ} (hg : IsEdgeGerm χ h u δ)
    (hhL : h '' Icc 0 1 ⊆ L)
    (hψ : ∀ q ∈ ψ.source, q ∈ L ↔ (ψ q).im = 0) (hhψ : h '' Ioo 0 1 ⊆ ψ.source)
    {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h12 : t₁ < t₂) (h2 : t₂ < δ) {w : ℝ} (hw : w = 1 ∨ w = -1) :
    ∃ c, IsEndChartOn L χ ψ h w t₁ t₂ c := by
  classical
  have hu1 : ‖u‖ = 1 := hdirs u hu
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu1
    exact zero_ne_one hu1
  have hw0 : w ≠ 0 := by rcases hw with rfl | rfl <;> norm_num
  have hI : Icc t₁ t₂ ⊆ Icc 0 δ := Icc_subset_Icc h1.le h2.le
  have hsub : Icc 0 δ ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl (hg.le_third.trans (by norm_num))
  set r : ℝ → ℝ := fun t => ‖χ (h t)‖
  -- an open set round the segment, inside both charts and away from the other rays
  set O : Set ℂ := (χ.target ∩ χ.symm ⁻¹' ψ.source) ∩
    (_root_.MarkedSurface.star (dirs.erase u))ᶜ with hO
  have hOo : IsOpen O := (χ.isOpen_inter_preimage_symm ψ.open_source).inter
    (_root_.MarkedSurface.isClosed_star_of_ne_zero fun v hv => by
      intro h0
      have := hdirs v (Finset.mem_of_mem_erase hv)
      rw [h0, norm_zero] at this
      exact zero_ne_one this).isOpen_compl
  set seg : Set ℂ := (fun s : ℝ => (s : ℂ) * u) '' Icc (r t₁) (r t₂)
  have hr1 : 0 < r t₁ := by
    have := hg.strictMonoOn ⟨le_rfl, hg.pos.le⟩ (hI ⟨le_rfl, h12.le⟩) h1
    simpa only [hg.norm_zero] using this
  have hcr : ContinuousOn r (Icc t₁ t₂) :=
    (χ.continuousOn.comp (hc.mono (hI.trans hsub)) fun t ht => hg.mem_source t (hI ht)).norm
  have hivt : ∀ s ∈ Icc (r t₁) (r t₂), ∃ t ∈ Icc t₁ t₂, r t = s :=
    fun s hs => intermediate_value_Icc h12.le hcr hs
  have hsegO : seg ⊆ O := by
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, rfl⟩ := hivt s hs
    refine ⟨?_, ?_⟩
    · show ((r t : ℝ) : ℂ) * u ∈ χ.target ∩ χ.symm ⁻¹' ψ.source
      rw [show ((r t : ℝ) : ℂ) * u = χ (h t) from (hg.apply_eq t (hI ht)).symm]
      refine ⟨χ.map_source (hg.mem_source t (hI ht)), ?_⟩
      rw [mem_preimage, χ.left_inv (hg.mem_source t (hI ht))]
      exact hhψ (mem_image_of_mem h ⟨h1.trans_le ht.1,
        (ht.2.trans h2.le).trans_lt (hg.le_third.trans_lt (by norm_num))⟩)
    · rintro ⟨v, hv, s', hs', heq⟩
      have hpos : 0 < r t := hr1.trans_le hs.1
      have hs'0 : 0 < s' := hs'.lt_of_ne (by
        rintro rfl
        simp [hu0, hpos.ne'] at heq)
      exact Finset.ne_of_mem_erase hv
        (eq_and_eq_of_pos_mul_eq hu1 (hdirs v (Finset.mem_of_mem_erase hv)) hpos hs'0 heq).2.symm
  obtain ⟨η, hη, hηO⟩ := (isCompact_Icc.image
    (Complex.continuous_ofReal.mul continuous_const) : IsCompact seg).exists_thickening_subset_open
    hOo hsegO
  -- the open rectangle round the segment
  set R : Set ℂ := {z | (z / u).re ∈ Ioo (r t₁) (r t₂) ∧ (z / u).im ∈ Ioo (-η) η}
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_id.div_const u))).inter
      (isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_id.div_const u)))
  have hRO : R ⊆ O := fun z hz => hηO (mem_thickening_iff.2
    ⟨((z / u).re : ℂ) * u, mem_image_of_mem _ (Ioo_subset_Icc_self hz.1), by
      rw [dist_eq_norm]
      have : z - ((z / u).re : ℂ) * u = ((z / u).im : ℂ) * Complex.I * u := by
        linear_combination -(u * Complex.re_add_im (z / u)) - div_mul_cancel₀ z hu0
      rw [this, norm_mul, norm_mul, hu1, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_lt]
      exact hz.2⟩)
  set c₀ := chartWindow χ R hRo
  have hc₀ψ : c₀.source ⊆ ψ.source := fun q hq => by
    have : χ.symm (χ q) ∈ ψ.source := (hRO hq.2).1.2
    rwa [χ.left_inv hq.1] at this
  have hc₀L : ∀ q ∈ c₀.source, q ∈ L ↔ (χ q / u).im = 0 := by
    intro q hq
    rw [hL q hq.1]
    constructor
    · rintro ⟨v, hv, s, hs, heq⟩
      rcases eq_or_ne v u with rfl | hvu
      · rw [heq, mul_div_cancel_right₀ _ hu0, Complex.ofReal_im]
      · exact absurd ⟨v, Finset.mem_erase.2 ⟨hvu, hv⟩, s, hs, heq⟩ (hRO hq.2).2
    · intro him
      refine ⟨u, hu, (χ q / u).re, (hr1.trans hq.2.1.1).le, ?_⟩
      conv_lhs => rw [← div_mul_cancel₀ (χ q) hu0, ← Complex.re_add_im (χ q / u), him]
      simp
  -- the two halves of the rectangle each lie on one side of the curve in `ψ`
  set H : ℝ → Set X := fun e => χ.symm '' (R ∩ {z | 0 < e * (z / u).im})
  have hHsrc : ∀ e, ∀ q ∈ H e, q ∈ c₀.source ∧ 0 < e * (χ q / u).im := by
    rintro e _ ⟨z, hz, rfl⟩
    have hzt := (hRO hz.1).1.1
    refine ⟨⟨χ.map_target hzt, ?_⟩, ?_⟩
    · show χ (χ.symm z) ∈ R
      rw [χ.right_inv hzt]
      exact hz.1
    · rw [χ.right_inv hzt]
      exact hz.2
  have hmemH : ∀ e, ∀ q ∈ c₀.source, 0 < e * (χ q / u).im → q ∈ H e :=
    fun e q hq hpos => ⟨χ q, ⟨hq.2, hpos⟩, χ.left_inv hq.1⟩
  have hHc : ∀ e, IsPreconnected (H e) := fun e => by
    refine IsPreconnected.image ?_ _
      (χ.continuousOn_symm.mono fun z hz => (hRO hz.1).1.1)
    have hP : R ∩ {z | 0 < e * (z / u).im} = (fun z : ℂ => z * u) ''
        (({z : ℂ | z.re ∈ Ioo (r t₁) (r t₂)} ∩ {z | z.im ∈ Ioo (-η) η}) ∩
          {z | 0 < e * z.im}) := by
      ext z
      constructor
      · intro hz
        exact ⟨z / u, ⟨⟨hz.1.1, hz.1.2⟩, hz.2⟩, div_mul_cancel₀ z hu0⟩
      · rintro ⟨z', hz', rfl⟩
        simp only [R, mem_inter_iff, mem_ofPred_eq, mul_div_cancel_right₀ _ hu0]
        exact ⟨⟨hz'.1.1, hz'.1.2⟩, hz'.2⟩
    rw [hP]
    refine (Convex.isPreconnected ?_).image _ (continuous_id.mul continuous_const).continuousOn
    exact (((convex_Ioo _ _).linear_preimage Complex.reLm).inter
      ((convex_Ioo _ _).linear_preimage Complex.imLm)).inter
      ((convex_Ioi (0 : ℝ)).linear_preimage (e • Complex.imLm))
  have hψne : ∀ e, ∀ q ∈ H e, (ψ q).im ≠ 0 := fun e q hq h0 => by
    obtain ⟨hq1, hq2⟩ := hHsrc e q hq
    have := (hc₀L q hq1).1 ((hψ q (hc₀ψ hq1)).2 h0)
    rw [this, mul_zero] at hq2
    exact lt_irrefl _ hq2
  have hsame : ∀ e, ∀ q ∈ H e, ∀ q' ∈ H e, (0 < (ψ q).im → 0 < (ψ q').im) := by
    intro e q hq q' hq' hpos
    by_contra hneg
    obtain ⟨p, hp, hp0⟩ := (hHc e).intermediate_value hq' hq
      (Complex.continuous_im.comp_continuousOn
        (ψ.continuousOn.mono fun p hp => hc₀ψ (hHsrc e p hp).1)) ⟨not_lt.1 hneg, hpos.le⟩
    exact hψne e p hp hp0
  -- the image in `ψ` reaches both sides
  obtain ⟨tm, htm⟩ := exists_between h12
  have htm' : h tm ∈ c₀.source := by
    have hmI : tm ∈ Icc 0 δ := hI ⟨htm.1.le, htm.2.le⟩
    refine ⟨hg.mem_source tm hmI, ?_⟩
    show χ (h tm) ∈ R
    rw [hg.apply_eq tm hmI]
    simp only [R, mem_ofPred_eq, mul_div_cancel_right₀ _ hu0, Complex.ofReal_re,
      Complex.ofReal_im, mem_Ioo, neg_lt_zero, hη, and_self, and_true]
    exact ⟨hg.strictMonoOn (hI ⟨le_rfl, h12.le⟩) hmI htm.1,
      hg.strictMonoOn hmI (hI ⟨h12.le, le_rfl⟩) htm.2⟩
  have hboth : ∀ e : ℝ, e = 1 ∨ e = -1 → ∃ q ∈ c₀.source, 0 < e * (ψ q).im := by
    intro e he
    have hopen : IsOpen (ψ '' c₀.source) := ψ.isOpen_image_of_subset_source c₀.open_source hc₀ψ
    have h0 : (ψ (h tm)).im = 0 := (hψ _ (hc₀ψ htm')).1 ((hc₀L _ htm').2 (by
      rw [hg.apply_eq tm (hI ⟨htm.1.le, htm.2.le⟩)]
      simp [hu0]))
    have hcont : Tendsto (fun s : ℝ => ψ (h tm) + ((e * s : ℝ) : ℂ) * Complex.I) (𝓝[>] 0)
        (𝓝 (ψ (h tm))) :=
      (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨q, hq, hqs⟩, hs⟩ :=
      ((hcont.eventually (hopen.mem_nhds (mem_image_of_mem ψ htm'))).and
        self_mem_nhdsWithin).exists
    refine ⟨q, hq, ?_⟩
    rw [hqs]
    simp only [Complex.add_im, h0, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    rcases he with rfl | rfl <;> simpa using hs
  have hside : ∀ e : ℝ, e = 1 ∨ e = -1 → ∀ q ∈ c₀.source, 0 < e * (ψ q).im →
      (χ q / u).im ≠ 0 := fun e _ q hq hpos h0 => by
    rw [(hψ q (hc₀ψ hq)).1 ((hc₀L q hq).2 h0), mul_zero] at hpos
    exact lt_irrefl _ hpos
  -- the sign with which the upper half goes up
  obtain ⟨v, hv, hvpos⟩ : ∃ v : ℝ, (v = 1 ∨ v = -1) ∧
      ∀ q ∈ c₀.source, (0 < v * (χ q / u).im ↔ 0 < (ψ q).im) := by
    obtain ⟨p, hp, hp'⟩ := hboth 1 (Or.inl rfl)
    obtain ⟨m, hm, hm'⟩ := hboth (-1) (Or.inr rfl)
    rw [one_mul] at hp'
    rw [neg_one_mul, neg_pos] at hm'
    obtain ⟨v, hv, hvp⟩ : ∃ v : ℝ, (v = 1 ∨ v = -1) ∧ 0 < v * (χ p / u).im := by
      rcases lt_or_gt_of_ne (hside 1 (Or.inl rfl) p hp (by simpa using hp')) with h | h
      · exact ⟨-1, Or.inr rfl, by linarith⟩
      · exact ⟨1, Or.inl rfl, by linarith⟩
    have hup : ∀ q ∈ c₀.source, 0 < v * (χ q / u).im → 0 < (ψ q).im := fun q hq hpos =>
      hsame v p (hmemH v p hp hvp) q (hmemH v q hq hpos) hp'
    have hvm : 0 < -v * (χ m / u).im := by
      rcases lt_trichotomy (v * (χ m / u).im) 0 with h | h | h
      · linarith
      · rcases mul_eq_zero.1 h with h | h
        · rcases hv with rfl | rfl <;> norm_num at h
        · exact absurd h (hside (-1) (Or.inr rfl) m hm (by simpa using hm'))
      · linarith [hup m hm h]
    refine ⟨v, hv, fun q hq => ⟨hup q hq, fun hpos => ?_⟩⟩
    rcases lt_trichotomy (v * (χ q / u).im) 0 with h | h | h
    · have := hsame (-v) q (hmemH _ q hq (by linarith)) m (hmemH _ m hm hvm) hpos
      linarith
    · rcases mul_eq_zero.1 h with h | h
      · rcases hv with rfl | rfl <;> norm_num at h
      · exact absurd h (hside 1 (Or.inl rfl) q hq (by simpa using hpos))
    · exact h
  have hv0 : v ≠ 0 := by rcases hv with rfl | rfl <;> norm_num
  refine ⟨c₀.transHomeomorph (rayChart hu0 hw0 hv0).toHomeomorph, fun q hq => ?_,
    fun q hq => ⟨hq.1, hc₀ψ hq⟩, fun q hq => ?_, fun t ht => ?_, fun t ht => ?_, fun q hq => ?_⟩
  · exact ⟨rayChart hu0 hw0 hv0, 0, Eventually.of_forall fun y => (add_zero _).symm⟩
  · rw [hc₀L q hq]
    show _ ↔ v * (χ q / u).im = 0
    simp [hv0]
  · constructor
    · intro hts
      have hts' : h t ∈ c₀.source := hts
      obtain ⟨t', ht', hrt⟩ := hivt (χ (h t) / u).re (Ioo_subset_Icc_self hts'.2.1)
      have hne : χ (h t) = (‖χ (h t')‖ : ℂ) * u → t = t' := fun he => by
        refine hi ht (hsub (hI ht')) (χ.injOn hts'.1 (hg.mem_source t' (hI ht')) ?_)
        rw [he, ← hg.apply_eq t' (hI ht')]
      have him : (χ (h t) / u).im = 0 := (hc₀L _ hts').1 (hhL (mem_image_of_mem h ht))
      have heq : χ (h t) = (‖χ (h t')‖ : ℂ) * u := by
        conv_lhs => rw [← div_mul_cancel₀ (χ (h t)) hu0, ← Complex.re_add_im (χ (h t) / u), him]
        rw [← hrt]
        simp [r]
      obtain rfl := hne heq
      refine ⟨lt_of_le_of_ne ht'.1 ?_, lt_of_le_of_ne ht'.2 ?_⟩ <;> rintro rfl
      · exact lt_irrefl _ (hrt ▸ hts'.2.1.1)
      · exact lt_irrefl _ (hrt ▸ hts'.2.1.2)
    · intro ht'
      have hmI : t ∈ Icc 0 δ := hI (Ioo_subset_Icc_self ht')
      refine ⟨hg.mem_source t hmI, ?_⟩
      show χ (h t) ∈ R
      rw [hg.apply_eq t hmI]
      simp only [R, mem_ofPred_eq, mul_div_cancel_right₀ _ hu0, Complex.ofReal_re,
        Complex.ofReal_im, mem_Ioo, neg_lt_zero, hη, and_self, and_true]
      exact ⟨hg.strictMonoOn (hI ⟨le_rfl, h12.le⟩) hmI ht'.1,
        hg.strictMonoOn hmI (hI ⟨h12.le, le_rfl⟩) ht'.2⟩
  · show rayChart hu0 hw0 hv0 (χ (h t)) = _
    rw [hg.apply_eq t (hI (Ioo_subset_Icc_self ht)), rayChart_apply]
    apply Complex.ext <;> simp [hu0, hu1]
  · exact hvpos q hq

end Canon

end
