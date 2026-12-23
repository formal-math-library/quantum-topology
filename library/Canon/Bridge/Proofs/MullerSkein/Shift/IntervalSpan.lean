/-
An arc which spans a disc with a path over a strip at the boundary moves next to this path.
-/
import Canon.Bridge.Proofs.MullerSkein.Shift.ArcSpan
import Canon.Lemmas.Analysis.GermShear
import Canon.Lemmas.Jordan.ArcSlide
import Canon.Lemmas.Skein.MullerShift.StripChart

/-!
# An arc spanning a disc with a path over a boundary strip

Let the core of a band together with a path over a strip of the boundary bound a disc off a
closed set `X`.  A diffeomorphism which moves only points next to the path, away from `X`, slides
the ends of the band to the ends of a short vertical segment; a homeomorphism which fixes `X` and
the slid core, and the boundary off the path, carries the bottom of the slid disc onto the
segment.  Near the two ends it is conjugated by homeomorphisms which straighten the core, so
nothing is assumed on the way the band meets the boundary.  This reduces the statement to the
case of a disc with the segment over one point.

## Main statements

* `Skein.exists_isInteriorDiffeotopy_core_mem_strip`: an interior diffeotopy which fixes `X`
  moves the core into a given neighbourhood of the path.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {O : Set S} {k : S → ℝ × ℝ} {e : ℝ × ℝ → S}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The straightening of the core of a band at one of its ends, in the coordinates of a strip:
`r` runs into the band from the end. -/
private theorem exists_straighten_end (h : IsStripChart O k e) {β : ℝ × ℝ → S × ℝ}
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ β bandRect)
    (hinj : ∀ x ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) β bandRect x))
    (hbd : ∀ x ∈ bandRect, β x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ x.1 = 0 ∨ x.1 = 1)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) (hr' : deriv r 0 ≠ 0)
    (hrI : ∀ t ∈ Icc (0 : ℝ) (1 / 2), r t ∈ Icc (0 : ℝ) 1)
    (hrm : ∀ t ∈ Ioc (0 : ℝ) (1 / 2), r t ∈ Ioo (0 : ℝ) 1)
    {p : ℂ} (hp : β (r 0, 0) = ofStripBox e (0, p)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (G : ℝ × ℂ ≃ₜ ℝ × ℂ) (t₁ : ℝ), 0 < t₁ ∧ t₁ ≤ 1 / 2 ∧
      (∀ q, ε ≤ GermShear.length (q - (0, p)) ∨ q.1 = 0 → G q = q) ∧
      (∀ q, GermShear.length (G q - (0, p)) = GermShear.length (q - (0, p))) ∧
      (∀ q, 0 ≤ (G q).1 ↔ 0 ≤ q.1) ∧ (∀ q, (G q).1 = 0 → q.1 = 0) ∧
      ∀ t ∈ Icc 0 t₁, (β (r t, 0)).1 ∈ O ∧
        GermShear.length (toStripBox k (β (r t, 0)) - (0, p)) < ε ∧
        (G (toStripBox k (β (r t, 0)))).2 = p := by
  have h0box : ((0, p) : ℝ × ℂ) ∈ stripBox := ⟨le_rfl, zero_lt_one⟩
  set c : ℝ → S × ℝ := fun t => β (r t, 0)
  have hrect : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ((r t, 0) : ℝ × ℝ) ∈ bandRect := fun t ht =>
    ⟨hrI t ht, by norm_num, by norm_num⟩
  have hc : ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ c (Icc 0 (1 / 2)) :=
    hβ.comp (hr.prodMk contDiff_const).contMDiff.contMDiffOn hrect
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hcO : (c 0).1 ∈ O := by rw [show c 0 = _ from hp]; exact (h.ofStripBox_mem h0box).1
  have hev : ∀ᶠ t in 𝓝[Icc (0 : ℝ) (1 / 2)] 0, (c t).1 ∈ O ∧
      GermShear.length (toStripBox k (c t) - (0, p)) < ε := by
    have h1 : ∀ᶠ t in 𝓝[Icc (0 : ℝ) (1 / 2)] 0, c t ∈ Prod.fst ⁻¹' O :=
      (hc.continuousOn 0 h00).preimage_mem_nhdsWithin
        ((h.isOpen.preimage continuous_fst).mem_nhds hcO)
    have h2 : ContinuousWithinAt (fun t => GermShear.length (toStripBox k (c t) - (0, p)))
        (Icc (0 : ℝ) (1 / 2)) 0 :=
      ContinuousAt.comp_continuousWithinAt
        (g := fun v => GermShear.length (v - ((0, p) : ℝ × ℂ)))
        (GermShear.continuous_length.comp (continuous_id.sub continuous_const)).continuousAt
        ((h.contMDiffOn_toStripBox.continuousOn.continuousAt
          ((h.isOpen.preimage continuous_fst).mem_nhds hcO)).comp_continuousWithinAt
          (hc.continuousOn 0 h00))
    have h3 : GermShear.length (toStripBox k (c 0) - (0, p)) = 0 := by
      rw [show c 0 = _ from hp, (h.ofStripBox_mem h0box).2, sub_self, GermShear.length_eq_zero_iff]
    exact h1.and (h2.tendsto.eventually_lt_const (h3.symm ▸ hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set t₀ := min (δ / 2) (1 / 2)
  have ht₀ : 0 < t₀ := lt_min (by linarith) (by norm_num)
  have hsub : Icc 0 t₀ ⊆ Icc (0 : ℝ) (1 / 2) := Icc_subset_Icc_right (min_le_right _ _)
  have hgood : ∀ t ∈ Icc 0 t₀, (c t).1 ∈ O ∧
      GermShear.length (toStripBox k (c t) - (0, p)) < ε := fun t ht => hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    linarith [ht.2.trans (min_le_left (δ / 2) (1 / 2))], hsub ht⟩
  set γ : ℝ → ℝ × ℂ := fun t => toStripBox k (c t) - (0, p)
  have hγ : ContDiffOn ℝ ∞ γ (Icc 0 t₀) :=
    (contMDiffOn_iff_contDiffOn.1
      (h.contMDiffOn_toStripBox.comp (hc.mono hsub) fun t ht => (hgood t ht).1)).sub
      contDiffOn_const
  have hγ0 : γ 0 = 0 := by
    simp only [γ, show c 0 = _ from hp, (h.ofStripBox_mem h0box).2, sub_self]
  have hbox : ∀ t ∈ Icc 0 t₀, γ t + (0, p) ∈ stripBox := fun t ht => by
    simpa [γ] using (h.toStripBox_mem (hgood t ht).1).1
  have hγc : ∀ t, γ t + (0, p) = toStripBox k (c t) := fun t => sub_add_cancel _ _
  have hd : derivWithin γ (Icc 0 t₀) 0 ≠ 0 := by
    intro hzero
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc 0 t₀) (0 : ℝ) :=
      ((uniqueDiffOn_Icc ht₀) 0 ⟨le_rfl, ht₀.le⟩).uniqueMDiffWithinAt
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℂ) (fun t => γ t + (0, p)) (Icc 0 t₀) 0
        (0 : ℝ →L[ℝ] ℝ × ℂ) := by
      have := ((hγ.differentiableOn (by simp)) 0 ⟨le_rfl, ht₀.le⟩).hasDerivWithinAt
      rw [hzero] at this
      simpa using (this.add_const ((0, p) : ℝ × ℂ)).hasFDerivWithinAt.hasMFDerivWithinAt
    have he : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℂ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (ofStripBox e) stripBox
        (γ 0 + (0, p)) :=
      (h.contMDiffOn_ofStripBox _ (hbox 0 ⟨le_rfl, ht₀.le⟩)).mdifferentiableWithinAt (by simp)
    have hcd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c (Icc 0 t₀) 0 0 := by
      have := HasMFDerivWithinAt.comp (f := fun t => γ t + (0, p)) (u := stripBox) (0 : ℝ)
        he.hasMFDerivWithinAt h1 hbox
      refine (this.congr_of_eventuallyEq (eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
        ?_).congr_mfderiv (ContinuousLinearMap.comp_zero _)
      · show c t = ofStripBox e (γ t + (0, p))
        rw [hγc, (h.toStripBox_mem (hgood t ht).1).2]
      · show c 0 = ofStripBox e (γ 0 + (0, p))
        rw [hγc, (h.toStripBox_mem (hgood 0 ⟨le_rfl, ht₀.le⟩).1).2]
    have hL : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun t : ℝ => ((r t, 0) : ℝ × ℝ))
        (Icc 0 t₀) 0 (ContinuousLinearMap.toSpanSingleton ℝ ((deriv r 0, 0) : ℝ × ℝ)) :=
      ((((hr.differentiable (by simp)) 0).hasDerivAt.prodMk
        (hasDerivAt_const 0 (0 : ℝ))).hasFDerivAt.hasFDerivWithinAt).hasMFDerivWithinAt
    have hcb := ((hβ.mdifferentiableOn (by simp)) _ (hrect 0 h00)).hasMFDerivWithinAt.comp
      (f := fun t : ℝ => ((r t, 0) : ℝ × ℝ)) (0 : ℝ) hL fun t ht => hrect t (hsub ht)
    have key := DFunLike.congr_fun (hu.eq hcb hcd) (1 : ℝ)
    refine (show ((deriv r 0, 0) : ℝ × ℝ) ≠ 0 by simp [hr']) (hinj _ (hrect 0 h00) ?_)
    refine Eq.trans ?_ (map_zero _).symm
    exact (congrArg _ (one_smul ℝ _).symm).trans key
  obtain ⟨G, t₁, ht₁, ht₁', hfix, hlen, hnn, hzero, hline⟩ := GermShear.exists_homeomorph ht₀
    (hγ.of_le (by simp)) hγ0 hd (fun t ht => by
      obtain ⟨hO, -⟩ := hgood t (Ioc_subset_Icc_self ht)
      have hk := (h.toStripBox_mem hO).1
      refine lt_of_le_of_ne (by simpa [γ] using hk.1) fun he => ?_
      have hb := (h.ofStripBox_mem_boundary_iff hk).2 (by simpa [γ] using he.symm)
      rw [(h.toStripBox_mem hO).2] at hb
      have := hrm t ⟨ht.1, (hsub (Ioc_subset_Icc_self ht)).2⟩
      rcases (hbd _ (hrect t (hsub (Ioc_subset_Icc_self ht)))).1 hb with h' | h'
      · linarith [this.1, show r t = 0 from h']
      · linarith [this.2, show r t = 1 from h']) hε
  let T : ℝ × ℂ ≃ₜ ℝ × ℂ := Homeomorph.addRight (-((0, p) : ℝ × ℂ))
  have hT : ∀ q, (T.trans (G.trans T.symm)) q = G (q - (0, p)) + (0, p) := fun q => by
    show T.symm (G (T q)) = _
    rw [Homeomorph.symm_apply_eq]
    simp [T, sub_eq_add_neg, add_assoc]
  refine ⟨T.trans (G.trans T.symm), t₁, ht₁, ht₁'.trans (min_le_right _ _), fun q hq => ?_,
    fun q => ?_, fun q => ?_, fun q hq => ?_, fun t ht => ?_⟩
  · rw [hT, hfix _ (hq.imp id fun h => by simp [h]), sub_add_cancel]
  · rw [hT, add_sub_cancel_right, hlen]
  · rw [hT]
    have hq' := hnn (q - (0, p))
    rw [show (q - ((0, p) : ℝ × ℂ)).1 = q.1 from sub_zero q.1] at hq'
    simpa using hq'
  · rw [hT] at hq
    exact (sub_zero q.1).symm.trans (hzero (q - (0, p)) (by simpa using hq))
  · obtain ⟨hO, hlt⟩ := hgood t ⟨ht.1, ht.2.trans ht₁'⟩
    refine ⟨hO, hlt, ?_⟩
    rw [hT, Prod.snd_add, show toStripBox k (β (r t, 0)) - (0, p) = γ t from rfl, hline t ht,
      zero_add]

/-- **An arc spanning a disc with a path over a boundary strip.**  Let `b` be a band with
vertical ends, `D` a disc bounded by the core of `b` and a path over the boundary in the strip
`O`, and `X` a closed set off the disc and the band.  Then an interior diffeotopy which fixes
`X` moves the core into a given open neighbourhood of the path. -/
theorem exists_isInteriorDiffeotopy_core_mem_strip [T2Space S] [SecondCountableTopology S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (h : IsStripChart O k e) {b : ℝ × ℝ → S × ℝ}
    (hb : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b bandRect)
    (hinj : ∀ p ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect p))
    (hbinj : InjOn b bandRect)
    (hbd : ∀ p ∈ bandRect, b p ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ p.1 = 0 ∨ p.1 = 1)
    (hvert : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (b (t, s)).1 = (b (t, 0)).1)
    {D : ℝ × ℝ → S × ℝ} (hDc : ContinuousOn D (Icc 0 1 ×ˢ Icc 0 1))
    (htop : ∀ t ∈ Icc (0 : ℝ) 1,
      D (t, 1) = b (t, 0) ∧ (D (t, 0)).1 ∈ O ∩ (𝓡∂ 2).boundary S)
    (hside : ∀ u ∈ Icc (0 : ℝ) 1, D (0, u) = b (0, 0) ∧ D (1, u) = b (1, 0))
    (hDinj : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ∀ p' ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      D p = D p' → p = p' ∨ (p.1 = p'.1 ∧ (p.1 = 0 ∨ p.1 = 1)))
    {X : Set (S × ℝ)} (hX : IsClosed X) (hDX : Disjoint (D '' (Icc 0 1 ×ˢ Icc 0 1)) X)
    (hbX : Disjoint (b '' bandRect) X) {U : Set (S × ℝ)} (hU : IsOpen U)
    (hbottom : ∀ t ∈ Icc (0 : ℝ) 1, D (t, 0) ∈ U) :
    ∃ Φ : ℝ → S × ℝ → S × ℝ, IsInteriorDiffeotopy ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ ∧
      (∀ u, ∀ x ∈ X, Φ u x = x) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Φ 1 (b (t, 0)) ∈ U := by
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hbox0 : ∀ z : ℂ, ((0, z) : ℝ × ℂ) ∈ stripBox := fun z => ⟨le_rfl, zero_lt_one⟩
  have hιc : ContinuousOn (ofStripBox e) stripBox := h.contMDiffOn_ofStripBox.continuousOn
  -- the bottom in the plane
  set c : ℝ → ℂ := fun t => (toStripBox k (D (t, 0))).2
  have hDι : ∀ t ∈ Icc (0 : ℝ) 1, D (t, 0) = ofStripBox e (0, c t) := by
    intro t ht
    obtain ⟨hO, hB⟩ := (htop t ht).2
    obtain ⟨hk, he⟩ := h.toStripBox_mem hO
    have hx : (toStripBox k (D (t, 0))).1 = 0 := by
      refine (h.ofStripBox_mem_boundary_iff hk).1 ?_
      rw [he, TangleStack.mem_boundary_prod_real_iff]
      exact hB
    rw [show ((0, c t) : ℝ × ℂ) = toStripBox k (D (t, 0)) from Prod.ext hx.symm rfl]
    exact he.symm
  have hc : ContinuousOn c (Icc 0 1) :=
    continuous_snd.comp_continuousOn (h.contMDiffOn_toStripBox.continuousOn.comp
      (hDc.comp (by fun_prop) fun t ht => ⟨ht, le_rfl, zero_le_one⟩) fun t ht => ((htop t ht).2).1)
  have hcinj : InjOn c (Icc 0 1) := by
    intro u hu v hv he
    rcases hDinj (u, 0) ⟨hu, h0I⟩ (v, 0) ⟨hv, h0I⟩ (by rw [hDι u hu, hDι v hv, he]) with e | e
    · exact congrArg Prod.fst e
    · exact e.1
  set Ω : Set ℂ := {z | ofStripBox e (0, z) ∈ U ∩ Xᶜ}
  have hιplane : Continuous fun z : ℂ => ofStripBox e (0, z) :=
    hιc.comp_continuous (by fun_prop) hbox0
  have hΩ : IsOpen Ω := (hU.inter hX.isOpen_compl).preimage hιplane
  obtain ⟨sl, Λ, K, p, δ, hδ, hK, hKΩ, hsegK, hsl, hsl', hslK, hsl0, hsl₀, hsl₁, hΛc, hΛ, hΛ0,
    hΛ1⟩ := Jordan.exists_slide_arc hΩ hc hcinj (by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨by rw [← hDι t ht]; exact hbottom t ht, by
        rw [← hDι t ht]; exact hDX.notMem_of_mem_left ⟨(t, 0), ⟨ht, h0I⟩, rfl⟩⟩)
  set q : ℂ := p + (δ : ℂ) * Complex.I
  -- above the moved part of the plane nothing is in `X`
  obtain ⟨c₁, hc₁, hc₁h, hc₁X⟩ : ∃ c₁, 0 < c₁ ∧ c₁ ≤ 1 / 4 ∧
      ∀ v : ℝ × ℂ, v.1 ∈ Icc 0 c₁ → v.2 ∈ K → ofStripBox e v ∉ X := by
    have hev : ∀ᶠ x in 𝓝 (0 : ℝ), ∀ z ∈ K, ((x, z) : ℝ × ℂ) ∈ stripBox →
      ofStripBox e (x, z) ∉ X := by
      refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
      have hn : ∀ᶠ v in 𝓝[stripBox] ((0 : ℝ), z), ofStripBox e v ∉ X :=
        (hιc _ (hbox0 z)).preimage_mem_nhdsWithin (hX.isOpen_compl.mem_nhds (hKΩ hz).2)
      exact eventually_nhdsWithin_iff.1 hn
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (r / 2) (1 / 4), lt_min (by linarith) (by norm_num), min_le_right _ _,
      fun v hv hz => hball (y := v.1) ?_ v.2 hz ⟨hv.1, ?_⟩⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hv.1]
      linarith [hv.2.trans (min_le_left (r / 2) (1 / 4))]
    · linarith [hv.2.trans (min_le_right (r / 2) (1 / 4))]
  -- the slide as a diffeomorphism
  let φ : ℝ → ℝ := fun x => Real.smoothTransition (1 - x / c₁)
  let F : ℝ × ℂ → ℝ × ℂ := fun v => (v.1, sl (φ v.1) v.2)
  let F' : ℝ × ℂ → ℝ × ℂ := fun v => (v.1, (sl (φ v.1)).symm v.2)
  have hφ : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))
  have hφ0 : φ 0 = 1 := by simp [φ]
  set KH : Set (ℝ × ℂ) := Icc 0 c₁ ×ˢ K
  have hKH : IsCompact KH := isCompact_Icc.prod hK
  have hKHbox : KH ⊆ stripBox := fun v hv => ⟨hv.1.1, by linarith [hv.1.2]⟩
  have hmove : ∀ v ∈ stripBox, v ∉ KH → sl (φ v.1) v.2 = v.2 := by
    intro v hv hn
    by_cases hz : v.2 ∈ K
    · refine hsl0 _ (le_of_eq (Real.smoothTransition.zero_of_nonpos ?_)) _
      have : c₁ ≤ v.1 := le_of_not_ge fun hle => hn ⟨⟨hv.1, hle⟩, hz⟩
      rw [sub_nonpos, le_div_iff₀ hc₁, one_mul]
      exact this
    · exact hslK _ _ hz
  have hFid : ∀ v ∈ stripBox, v ∉ KH → F v = v := fun v hv hn => Prod.ext rfl (hmove v hv hn)
  have hF'id : ∀ v ∈ stripBox, v ∉ KH → F' v = v := fun v hv hn =>
    Prod.ext rfl ((sl (φ v.1)).symm_apply_eq.2 (hmove v hv hn).symm)
  have hFm : MapsTo F stripBox stripBox := fun v hv => hv
  have hF'm : MapsTo F' stripBox stripBox := fun v hv => hv
  let H : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ) :=
    { toFun := stripExtend O k e F
      invFun := stripExtend O k e F'
      left_inv := h.stripExtend_stripExtend hFm fun v _ => Prod.ext rfl ((sl _).symm_apply_apply _)
      right_inv := h.stripExtend_stripExtend hF'm fun v _ => Prod.ext rfl
        ((sl _).apply_symm_apply _)
      contMDiff_toFun := h.contMDiff_stripExtend hKH hKHbox hFid
        (contDiff_fst.prodMk (hsl.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd))) hFm
      contMDiff_invFun := h.contMDiff_stripExtend hKH hKHbox hF'id
        (contDiff_fst.prodMk (hsl'.comp ((hφ.comp contDiff_fst).prodMk contDiff_snd))) hF'm }
  have hHι : ∀ z : ℂ, H (ofStripBox e (0, z)) = ofStripBox e (0, sl 1 z) := fun z => by
    show stripExtend O k e F (ofStripBox e (0, z)) = _
    rw [h.stripExtend_ofStripBox (hbox0 z)]
    simp only [F, hφ0]
  have hHX : ∀ y ∈ X, H y = y := fun y hy => h.stripExtend_eq_self fun hO =>
    hFid _ (h.toStripBox_mem hO).1 fun hk =>
      hc₁X _ hk.1 hk.2 (by rw [(h.toStripBox_mem hO).2]; exact hy)
  have hHbd : ∀ y, H y ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      y ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun y => by
    rw [← ModelWithCorners.compl_interior, mem_compl_iff, mem_compl_iff]
    exact not_congr ((H.isLocalDiffeomorph y).isInteriorPoint_iff (by simp)).symm
  -- the moved band, thinned until its ends are vertical
  have hbend : ∀ t ∈ ({0, 1} : Set ℝ), b (t, 0) = ofStripBox e (0, c t) := by
    rintro t (rfl | rfl)
    · rw [← (hside 0 h0I).1, hDι 0 h0I]
    · rw [← (hside 0 h0I).2, hDι 1 h1I]
  have hvertical : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
      b (t, s) = ofStripBox e (0, ⟨(c t).re, (b (t, s)).2⟩) := by
    intro t ht s hs
    have e1 := hvert t ht s hs
    rw [hbend t ht] at e1
    exact Prod.ext e1 rfl
  obtain ⟨η, hη, hη1, hηsl⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ s ∈ Icc (-1 : ℝ) 1,
      (sl 1 ⟨(c 0).re, (b (0, η * s)).2⟩).re = p.re ∧
      (sl 1 ⟨(c 1).re, (b (1, η * s)).2⟩).re = p.re := by
    have hev : ∀ t ∈ ({0, 1} : Set ℝ), ∀ (a : ℂ), (∀ᶠ z in 𝓝 (c t), sl 1 z = z + (a - c t)) →
        ∀ᶠ s in 𝓝[Icc (-1 : ℝ) 1] 0, (sl 1 ⟨(c t).re, (b (t, s)).2⟩).re = a.re := by
      intro t ht a hP
      have hmaps : MapsTo (fun s : ℝ => ((t, s) : ℝ × ℝ)) (Icc (-1) 1) bandRect := fun s hs => by
        rcases ht with rfl | rfl
        · exact ⟨h0I, hs⟩
        · exact ⟨h1I, hs⟩
      have hz : ContinuousWithinAt (fun s : ℝ => (⟨(c t).re, (b (t, s)).2⟩ : ℂ)) (Icc (-1) 1) 0 :=
        Complex.equivRealProdCLM.symm.continuous.continuousAt.comp_continuousWithinAt
          (continuousWithinAt_const.prodMk (continuous_snd.continuousAt.comp_continuousWithinAt
            (hb.continuousOn.comp (by fun_prop) hmaps 0 ⟨by norm_num, by norm_num⟩)))
      have h0 : (⟨(c t).re, (b (t, 0)).2⟩ : ℂ) = c t := by
        rw [hbend t ht]
        rfl
      refine (hz.tendsto.eventually (h0.symm ▸ hP)).mono fun s hs => ?_
      rw [hs]
      simp
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hev 0 (Or.inl rfl) p hsl₀).and (hev 1 (Or.inr rfl) q hsl₁))
    refine ⟨min (r / 2) 1, lt_min (by linarith) one_pos, min_le_right _ _, fun s hs => ?_⟩
    have habs : |min (r / 2) 1 * s| ≤ min (r / 2) 1 := by
      rw [abs_mul, abs_of_pos (lt_min (by linarith) one_pos : (0 : ℝ) < min (r / 2) 1)]
      exact mul_le_of_le_one_right (le_min (by linarith) zero_le_one) (abs_le.2 hs)
    have h12 := hball (a := min (r / 2) 1 * s) ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith [min_le_left (r / 2) 1], abs_le.1 (habs.trans (min_le_right _ _))⟩
    exact ⟨h12.1, h12.2.trans (by simp [q])⟩
  set θ := thinMap fun _ : ℝ => η
  have hη01 : ∀ t : ℝ, (fun _ : ℝ => η) t ∈ Ioc (0 : ℝ) 1 := fun _ => ⟨hη, hη1⟩
  have hθm : MapsTo θ bandRect bandRect := fun x hx => thinMap_mem_bandRect hη01 hx
  set b' : ℝ × ℝ → S × ℝ := fun x => H (b (θ x))
  have hθ0 : ∀ t : ℝ, θ (t, 0) = (t, 0) := fun t => by simp [θ, thinMap]
  have hcore : ∀ t, b' (t, 0) = H (b (t, 0)) := fun t => by simp only [b', hθ0]
  have hb' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ b' bandRect :=
    H.contMDiff.comp_contMDiffOn
      (hb.comp (contDiff_thinMap contDiff_const).contMDiff.contMDiffOn hθm)
  have hinj' : ∀ x ∈ bandRect,
      Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b' bandRect x) := by
    intro x hx
    have hd1 : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) b bandRect (θ x) :=
      (hb.mdifferentiableOn (by simp)) _ (hθm hx)
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) θ x :=
      (contDiff_thinMap contDiff_const).contMDiff.mdifferentiableAt (by simp)
    have hu := TangleStack.uniqueMDiffOn_bandRect x hx
    show Injective (mfderivWithin _ _ (H ∘ (b ∘ θ)) bandRect x)
    rw [mfderiv_comp_mfderivWithin x (H.contMDiff.mdifferentiableAt (by simp))
        (hd1.comp x hd2.mdifferentiableWithinAt hθm) hu,
      mfderivWithin_comp x hd1 hd2.mdifferentiableWithinAt hθm hu,
      mfderivWithin_eq_mfderiv hu hd2]
    exact (H.mfderivToContinuousLinearEquiv (by simp) _).injective.comp
      ((hinj _ (hθm hx)).comp (injective_mfderiv_thinMap contDiff_const (fun _ => hη) x))
  have hbd' : ∀ x ∈ bandRect,
      b' x ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔ x.1 = 0 ∨ x.1 = 1 := fun x hx =>
    (hHbd _).trans (hbd _ (hθm hx))
  have hslp : sl 1 (c 0) = p := by rw [hsl₀.self_of_nhds, add_sub_cancel]
  have hslq : sl 1 (c 1) = q := by rw [hsl₁.self_of_nhds, add_sub_cancel]
  have hb'0 : b' (0, 0) = ofStripBox e (0, p) := by rw [hcore, hbend 0 (Or.inl rfl), hHι, hslp]
  have hb'1 : b' (1, 0) = ofStripBox e (0, q) := by rw [hcore, hbend 1 (Or.inr rfl), hHι, hslq]
  set x₀ : S := e (0, p.re)
  have hvert' : ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (b' (t, s)).1 = x₀ := by
    intro t ht s hs
    have hs' : η * s ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by
      rw [abs_mul, abs_of_pos hη]
      exact mul_le_one₀ hη1 (abs_nonneg s) (abs_le.2 hs))
    show (H (b (θ (t, s)))).1 = x₀
    rw [show θ (t, s) = (t, η * s) from rfl, hvertical t ht _ hs', hHι]
    rcases ht with rfl | rfl
    · exact congrArg (fun r => e (0, r)) (hηsl s hs).1
    · exact congrArg (fun r => e (0, r)) (hηsl s hs).2
  -- straightening next to the two ends
  obtain ⟨εX, hεX, hεXs⟩ : ∃ ε > 0, ∀ v : ℝ × ℂ, v ∈ stripBox →
      (GermShear.length (v - (0, p)) < ε ∨ GermShear.length (v - (0, q)) < ε) →
        ofStripBox e v ∉ X := by
    have hnear : ∀ a ∈ K, ∃ ε > 0, ∀ v : ℝ × ℂ, v ∈ stripBox →
        GermShear.length (v - (0, a)) < ε → ofStripBox e v ∉ X := by
      intro a ha
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
        ((hιc _ (hbox0 a)).preimage_mem_nhdsWithin (hX.isOpen_compl.mem_nhds (hKΩ ha).2))
      exact ⟨ε, hε, fun v hv hlt => hball ⟨by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (GermShear.norm_le_length _).trans_lt hlt, hv⟩⟩
    obtain ⟨ε₀, hε₀, h₀⟩ := hnear p (by simpa using hsegK 0 ⟨le_rfl, hδ.le⟩)
    obtain ⟨ε₁, hε₁, h₁⟩ := hnear q (hsegK δ ⟨hδ.le, le_rfl⟩)
    exact ⟨min ε₀ ε₁, lt_min hε₀ hε₁, fun v hv hor => hor.elim
      (fun hl => h₀ v hv (hl.trans_le (min_le_left _ _)))
      (fun hl => h₁ v hv (hl.trans_le (min_le_right _ _)))⟩
  set ε := min εX (min (1 / 4) (δ / 3))
  have hε : 0 < ε := lt_min hεX (lt_min (by norm_num) (by linarith))
  have hεX' : ε ≤ εX := min_le_left _ _
  have hε4 : ε ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ δ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  have hfar : ∀ v : ℝ × ℂ, GermShear.length (v - (0, p)) < ε →
      ε ≤ GermShear.length (v - (0, q)) := by
    intro v hv
    by_contra hq
    have h1 := (norm_snd_le (v - ((0, p) : ℝ × ℂ))).trans (GermShear.norm_le_length _)
    have h2 := (norm_snd_le (v - ((0, q) : ℝ × ℂ))).trans (GermShear.norm_le_length _)
    simp only [Prod.snd_sub] at h1 h2
    have h3 : ‖q - p‖ = δ := by
      simp [q, Complex.norm_real, abs_of_pos hδ]
    have h4 := norm_sub_le_norm_sub_add_norm_sub q v.2 p
    rw [h3, norm_sub_rev q v.2] at h4
    linarith [not_le.1 hq]
  obtain ⟨GA, t₀, ht₀, ht₀', hGAfix, hGAlen, hGAnn, hGAzero, hGA⟩ :=
    exists_straighten_end h hb' hinj' hbd' (r := fun t => t) contDiff_id
      (by rw [deriv_id'']; exact one_ne_zero) (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
      (fun t ht => ⟨ht.1, by linarith [ht.2]⟩) hb'0 hε
  obtain ⟨GB, t₁, ht₁, ht₁', hGBfix, hGBlen, hGBnn, hGBzero, hGB⟩ :=
    exists_straighten_end h hb' hinj' hbd' (r := fun t => 1 - t) (contDiff_const.sub contDiff_id)
      (by
        rw [(show HasDerivAt (fun t : ℝ => 1 - t) (-1) 0 from
          (hasDerivAt_id (0 : ℝ)).const_sub 1).deriv]
        norm_num)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (by rw [sub_zero]; exact hb'1) hε
  set G : ℝ × ℂ ≃ₜ ℝ × ℂ := GB.trans GA
  have hGnn : ∀ v, 0 ≤ (G v).1 ↔ 0 ≤ v.1 := fun v => (hGAnn _).trans (hGBnn v)
  have hGplane : ∀ v : ℝ × ℂ, v.1 = 0 → G v = v := fun v hv => by
    show GA (GB v) = v
    rw [hGBfix v (Or.inr hv), hGAfix v (Or.inr hv)]
  have hGmoved : ∀ v, G v ≠ v →
      GermShear.length (v - (0, p)) < ε ∨ GermShear.length (v - (0, q)) < ε := by
    intro v hv
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    apply hv
    show GA (GB v) = v
    rw [hGBfix v (Or.inl hcon.2), hGAfix v (Or.inl hcon.1)]
  -- the pieces of the core which are straight
  have hline : ∀ t, t ∈ Icc (0 : ℝ) 1 → t ≤ t₀ ∨ 1 - t₁ ≤ t →
      (b' (t, 0)).1 ∈ O ∧ ((G (toStripBox k (b' (t, 0)))).2 = p ∨
        (G (toStripBox k (b' (t, 0)))).2 = q) := by
    rintro t ht (h' | h')
    · obtain ⟨hO, hlt, he⟩ := hGA t ⟨ht.1, h'⟩
      refine ⟨hO, Or.inl ?_⟩
      show (GA (GB _)).2 = p
      rw [hGBfix _ (Or.inl (hfar _ hlt))]
      exact he
    · obtain ⟨hO, hlt, he⟩ := hGB (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rw [sub_sub_cancel] at hO hlt he
      refine ⟨hO, Or.inr ?_⟩
      show (GA (GB _)).2 = q
      rw [hGAfix _ (Or.inl ?_)]
      · exact he
      by_contra hlt'
      exact (hfar _ (not_le.1 hlt')).not_gt (by rwa [hGBlen])
  -- the depth of the second isotopy
  have hball : ∀ v : ℝ × ℂ, G v ≠ v → |v.1| < 1 / 4 := by
    intro v hv
    have key : ∀ a : ℂ, GermShear.length (v - (0, a)) < ε → |v.1| < 1 / 4 := fun a hlt => by
      have h1 := (norm_fst_le (v - ((0, a) : ℝ × ℂ))).trans (GermShear.norm_le_length _)
      rw [Prod.fst_sub, sub_zero, Real.norm_eq_abs] at h1
      linarith
    exact (hGmoved v hv).elim (key p) (key q)
  have hbox : ∀ c' ≤ (1 / 4 : ℝ), G ⁻¹' (Icc 0 c' ×ˢ K) ⊆ stripBox := by
    intro c' hc' v hv
    refine ⟨(hGnn v).1 hv.1.1, ?_⟩
    by_cases hv' : G v = v
    · rw [← hv']
      linarith [hv.1.2]
    · linarith [(abs_lt.1 (hball v hv')).2]
  have hcpt : ∀ c' : ℝ, IsCompact (G ⁻¹' (Icc 0 c' ×ˢ K)) := fun c' =>
    G.isCompact_preimage.2 (isCompact_Icc.prod hK)
  obtain ⟨c₂, hc₂, hc₂1, hmid⟩ : ∃ c₂, 0 < c₂ ∧ c₂ ≤ c₁ ∧ ∀ t, t₀ ≤ t → t ≤ 1 - t₁ →
      (b' (t, 0)).1 ∈ O → toStripBox k (b' (t, 0)) ∈ G ⁻¹' (Icc 0 c₁ ×ˢ K) →
      c₂ < (G (toStripBox k (b' (t, 0)))).1 := by
    set M : Set (S × ℝ) :=
      (fun t => b' (t, 0)) '' Icc t₀ (1 - t₁) ∩ ofStripBox e '' (G ⁻¹' (Icc 0 c₁ ×ˢ K))
    have hint : Icc t₀ (1 - t₁) ⊆ Icc 0 1 := Icc_subset_Icc ht₀.le (by linarith)
    have hM : IsCompact M :=
      (isCompact_Icc.image_of_continuousOn (hb'.continuousOn.comp (by fun_prop) fun t ht =>
        ⟨hint ht, by norm_num, by norm_num⟩)).inter_right
        ((hcpt c₁).image_of_continuousOn (hιc.mono (hbox c₁ hc₁h))).isClosed
    have hMO : M ⊆ Prod.fst ⁻¹' O := by
      rintro _ ⟨-, v, hv, rfl⟩
      exact (h.ofStripBox_mem (hbox c₁ hc₁h hv)).1
    have hf : ContinuousOn (fun y => (G (toStripBox k y)).1) M :=
      continuous_fst.comp_continuousOn
        (G.continuous.comp_continuousOn (h.contMDiffOn_toStripBox.continuousOn.mono hMO))
    have hpos : ∀ y ∈ M, 0 < (G (toStripBox k y)).1 := by
      rintro y hy
      obtain ⟨hk, he⟩ := h.toStripBox_mem (hMO hy)
      refine lt_of_le_of_ne ((hGnn _).2 hk.1) fun h0 => ?_
      have hB := (h.ofStripBox_mem_boundary_iff hk).2
        (hGBzero _ (hGAzero _ (show (GA (GB (toStripBox k y))).1 = 0 from h0.symm)))
      rw [he] at hB
      obtain ⟨t, ht, rfl⟩ := hy.1
      rcases (hbd' (t, 0) ⟨hint ht, by norm_num, by norm_num⟩).1 hB with h' | h'
      · linarith [ht.1, show t = 0 from h']
      · linarith [ht.2, show t = 1 from h']
    obtain ⟨m, hm, hmle⟩ : ∃ m > 0, ∀ y ∈ M, m ≤ (G (toStripBox k y)).1 := by
      rcases M.eq_empty_or_nonempty with hM0 | hM0
      · exact ⟨1, one_pos, fun y hy => absurd hy (by simp [hM0])⟩
      · obtain ⟨y₀, hy₀, hle⟩ := hM.exists_isMinOn hM0 hf
        exact ⟨_, hpos y₀ hy₀, fun y hy => hle hy⟩
    refine ⟨min c₁ (m / 2), lt_min hc₁ (by linarith), min_le_left _ _, fun t h' h'' hO hv => ?_⟩
    exact (lt_of_le_of_lt (min_le_right _ _) (by linarith)).trans_le
      (hmle _ ⟨mem_image_of_mem _ ⟨h', h''⟩, toStripBox k (b' (t, 0)), hv, (h.toStripBox_mem hO).2⟩)
  -- the second isotopy as a map
  let ψ : ℝ → ℝ := fun x => 1 - x / c₂
  let M : ℝ × ℂ → ℝ × ℂ := fun v => G.symm ((G v).1, Λ (ψ (G v).1) (G v).2)
  set KM := G ⁻¹' (Icc 0 c₂ ×ˢ K)
  have hc₂4 : c₂ ≤ 1 / 4 := hc₂1.trans hc₁h
  have hMid : ∀ v ∈ stripBox, v ∉ KM → M v = v := by
    intro v hv hn
    have hΛid : Λ (ψ (G v).1) (G v).2 = (G v).2 := by
      by_cases hz : (G v).2 ∈ K
      · refine hΛ0 _ ?_ _
        have : c₂ ≤ (G v).1 := le_of_not_ge fun hle => hn ⟨⟨(hGnn v).2 hv.1, hle⟩, hz⟩
        simp only [ψ, sub_nonpos, le_div_iff₀ hc₂, one_mul]
        exact this
      · exact (hΛ _).2.2.2 _ hz
    simp [M, hΛid]
  have hMinj : InjOn M stripBox := by
    intro v _ w _ he
    have he' := Prod.ext_iff.1 (G.symm.injective he)
    refine G.injective (Prod.ext he'.1 ?_)
    exact (hΛ _).1 (show Λ (ψ (G v).1) (G v).2 = Λ (ψ (G v).1) (G w).2 by
      refine he'.2.trans ?_
      rw [show (G w).1 = (G v).1 from he'.1.symm])
  have hMK : ∀ v ∈ KM, M v ∈ KM := by
    intro v hv
    show G (M v) ∈ Icc 0 c₂ ×ˢ K
    simp only [M, G.apply_symm_apply]
    refine ⟨hv.1, ?_⟩
    show Λ (ψ (G v).1) (G v).2 ∈ K
    by_contra hn
    have heq : Λ (ψ (G v).1) (G v).2 = (G v).2 := (hΛ _).1 ((hΛ _).2.2.2 _ hn)
    exact hn (heq.symm ▸ hv.2)
  have hMm : MapsTo M stripBox stripBox := by
    intro v hv
    by_cases hvK : v ∈ KM
    · exact hbox c₂ hc₂4 (hMK v hvK)
    · rw [hMid v hv hvK]
      exact hv
  have hMc : ContinuousOn M stripBox :=
    (G.symm.continuous.comp ((continuous_fst.comp G.continuous).prodMk
      (hΛc.comp ((((continuous_const.sub ((continuous_fst.comp G.continuous).div_const c₂)))).prodMk
        (continuous_snd.comp G.continuous))))).continuousOn
  set N := stripExtend O k e M
  have hN : Continuous N := h.continuous_stripExtend (hcpt c₂) (hbox c₂ hc₂4) hMid hMc hMm
  have hNinj : Injective N := h.injective_stripExtend hMm hMinj
  have hNX : ∀ y ∈ X, N y = y := by
    intro y hy
    refine h.stripExtend_eq_self fun hO => ?_
    obtain ⟨hk, he⟩ := h.toStripBox_mem hO
    refine hMid _ hk fun hv => ?_
    by_cases hmv : G (toStripBox k y) = toStripBox k y
    · refine hc₁X (toStripBox k y) ?_ ?_ (by rw [he]; exact hy)
      · rw [← hmv]
        exact ⟨hv.1.1, hv.1.2.trans hc₂1⟩
      · rw [← hmv]
        exact hv.2
    · refine hεXs _ hk ((hGmoved _ hmv).imp (fun hl => hl.trans_le hεX') fun hl =>
        hl.trans_le hεX') ?_
      rw [he]
      exact hy
  have hNcore : ∀ t ∈ Icc (0 : ℝ) 1, N (b' (t, 0)) = b' (t, 0) := by
    intro t ht
    refine h.stripExtend_eq_self fun hO => ?_
    obtain ⟨hk, -⟩ := h.toStripBox_mem hO
    by_cases hnear : t ≤ t₀ ∨ 1 - t₁ ≤ t
    · show G.symm ((G _).1, Λ _ (G _).2) = _
      have hfix : ∀ u, Λ u (G (toStripBox k (b' (t, 0)))).2 = (G (toStripBox k (b' (t, 0)))).2 := by
        intro u
        rcases (hline t ht hnear).2 with hz | hz <;> rw [hz]
        · exact (hΛ _).2.1
        · exact (hΛ _).2.2.1
      rw [hfix]
      exact G.symm_apply_apply _
    · rw [not_or, not_le, not_le] at hnear
      refine hMid _ hk fun hv => ?_
      exact (hmid t hnear.1.le hnear.2.le hO ⟨⟨hv.1.1, hv.1.2.trans hc₂1⟩, hv.2⟩).not_ge hv.1.2
  -- the moved disc
  set D' : ℝ × ℝ → S × ℝ := fun x => N (H (D x))
  have hD' : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, D' x ∉ X := fun x hx hmem => by
    have h1 : D' x = H (D x) := hNinj (hNX _ hmem)
    have h2 : H (D x) ∈ X := h1 ▸ hmem
    have h3 : H (D x) = D x := H.injective (hHX _ h2)
    exact hDX.notMem_of_mem_left ⟨x, hx, rfl⟩ (h3 ▸ h2)
  have hheights : uIcc (b' (0, 0)).2 (b' (1, 0)).2 = Icc p.im (p.im + δ) := by
    rw [hb'0, hb'1]
    show uIcc p.im q.im = _
    rw [show q.im = p.im + δ by simp [q], uIcc_of_le (by linarith)]
  obtain ⟨Φ, hΦ, hΦX, hΦU⟩ := exists_isInteriorDiffeotopy_core_mem o hb' hinj'
    (fun x hx y hy he => by
      have := hbinj (hθm hx) (hθm hy) (H.injective he)
      obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
      exact Prod.ext e1 (mul_left_cancel₀ hη.ne' e2))
    hbd' hvert'
    (by
      rw [hb'0, hb'1]
      show p.im ≠ q.im
      simp [q, hδ.ne'])
    (D := D') (hN.comp_continuousOn (H.continuous.comp_continuousOn hDc))
    (fun t ht => ⟨by
        show N (H (D (t, 1))) = _
        rw [(htop t ht).1, ← hcore, hNcore t ht], by
        show (N (H (D (t, 0)))).1 = x₀
        rw [hDι t ht, hHι, show N (ofStripBox e (0, sl 1 (c t))) =
          ofStripBox e (M (0, sl 1 (c t))) from
          h.stripExtend_ofStripBox (hbox0 _)]
        have e1 : M (0, sl 1 (c t)) = (0, Λ 1 (sl 1 (c t))) := by
          simp only [M, hGplane (0, sl 1 (c t)) rfl, ψ, zero_div, sub_zero]
          exact (G.symm_apply_eq).2 (hGplane _ rfl).symm
        rw [e1]
        exact congrArg (fun r => e (0, r)) (hΛ1 t ht).1⟩)
    (fun u hu => ⟨by
        show N (H (D (0, u))) = _
        rw [(hside u hu).1, ← hcore, hNcore 0 h0I], by
        show N (H (D (1, u))) = _
        rw [(hside u hu).2, ← hcore, hNcore 1 h1I]⟩)
    (fun x hx y hy he => hDinj x hx y hy (H.injective (hNinj he)))
    hX (disjoint_left.2 fun y ⟨x, hx, hxy⟩ hy => hD' x hx (hxy ▸ hy))
    (disjoint_left.2 fun y ⟨x, hx, hxy⟩ hy => by
      have h2 : H (b (θ x)) ∈ X := show b' x ∈ X by rwa [hxy]
      have h3 : H (b (θ x)) = b (θ x) := H.injective (hHX _ h2)
      exact hbX.notMem_of_mem_left ⟨θ x, hθm hx, rfl⟩ (h3 ▸ h2))
    (hU.preimage H.symm.continuous) (fun u hu => by
      rw [hheights] at hu
      show H.symm (x₀, u) ∈ U
      set z : ℂ := p + ((u - p.im : ℝ) : ℂ) * Complex.I
      have hzK : z ∈ K := hsegK _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [show ((x₀, u) : S × ℝ) = ofStripBox e (0, z) from Prod.ext (by simp [z, ofStripBox, x₀])
        (by simp [z, ofStripBox])]
      have hw : (sl 1).symm z ∈ K := by
        by_contra hn
        have := hslK 1 _ hn
        rw [(sl 1).apply_symm_apply] at this
        exact hn (this ▸ hzK)
      rw [show H.symm (ofStripBox e (0, z)) = ofStripBox e (0, (sl 1).symm z) from H.injective
        ((H.apply_symm_apply _).trans ((hHι _).trans (by rw [(sl 1).apply_symm_apply])).symm)]
      exact (hKΩ hw).1)
  refine ⟨fun u x => H.symm (Φ u (H x)), hΦ.conj H, fun u x hx => ?_, fun t ht => ?_⟩
  · show H.symm (Φ u (H x)) = x
    rw [hHX x hx, hΦX u x hx]
    exact H.injective ((H.apply_symm_apply _).trans (hHX x hx).symm)
  · have := hΦU t ht
    rwa [hcore] at this

end Skein
