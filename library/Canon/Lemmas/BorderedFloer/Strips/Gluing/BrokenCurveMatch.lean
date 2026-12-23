/-
The bands of the two levels of a long neck, matched sheet by sheet.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedDeform
import Canon.Lemmas.RiemannSurface.StripEnds

/-!
# Matching two levels over the neck

Two deformed maps to the strip, the first moved down and the second up by a long length `s`, have
over the band of heights of absolute value less than `2` one sheet for each puncture of the first
at its upper end and one for each of the second at its lower end.  A bijection of these punctures
matches the sheets, and maps that agree near matched punctures agree on matched points.

## Main results

* `BorderedFloer.Strips.DeformationData.exists_deform_eq_self`: nothing changes far up and down.
* `BorderedFloer.Strips.eventually_exists_match`: the bands are matched.
-/

open scoped Manifold Topology
open Set Filter Metric StripCover

noncomputable section

namespace BorderedFloer.Strips

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] {v : X → ℂ}
  {ι κ : Type*} [Finite ι] [Fintype κ]

/-- Far up and far down the deformations change nothing. -/
theorem DeformationData.exists_deform_eq_self (D : DeformationData v ι κ) :
    ∃ M : ℝ, ∀ (b : D.Parameter), ∀ p : X, M ≤ |(v p).im| → D.deform b p = v p := by
  obtain ⟨M₁, hM₁⟩ := (Set.finite_range fun l => |(D.centre l).im| + (D.bump l).rOut).bddAbove
  obtain ⟨M₂, hM₂⟩ :=
    (Set.finite_range fun i => |(D.value i).im| + (D.cut i).rOut ^ D.order i).bddAbove
  refine ⟨max M₁ M₂ + 1, fun b p hp => D.deform_eq_self b (fun i hi => ?_) fun l => ?_⟩
  · obtain ⟨z, hz, hzp⟩ := hi
    have hmem : p ∈ (D.disc i).source := D.core_subset i ⟨z, hz, hzp⟩
    have hz' : D.disc i p = z := hzp ▸ (D.disc i).right_inv (D.closedBall_subset i hz)
    rw [D.eq_pow i p hmem, hz', Complex.add_im] at hp
    have h1 := (Complex.abs_im_le_norm (z ^ D.order i)).trans_eq (norm_pow z _)
    have h2 : ‖z‖ ^ D.order i ≤ (D.cut i).rOut ^ D.order i :=
      pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hz) _
    linarith [hM₂ (mem_range_self i), le_max_right M₁ M₂, abs_add_le (D.value i).im
      (z ^ D.order i).im]
  · by_contra hlt
    rw [not_le, dist_eq_norm] at hlt
    have h1 := (Complex.abs_im_le_norm (v p - D.centre l)).trans_lt hlt
    rw [Complex.sub_im] at h1
    linarith [hM₁ (mem_range_self l), le_max_left M₁ M₂,
      abs_sub_abs_le_abs_sub (v p).im (D.centre l).im]

variable {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
  [ChartedSpace (EuclideanHalfSpace 2) X₁] [ChartedSpace (EuclideanHalfSpace 2) X₂]
  [BorderedRiemannSurface X₁] [BorderedRiemannSurface X₂] [CompactSpace X₁] [CompactSpace X₂]
  {v₁ : X₁ → ℂ} {v₂ : X₂ → ℂ} {Pm₁ Pp₁ : Set X₁} {Pm₂ Pp₂ : Set X₂}
  {ι₁ κ₁ ι₂ κ₂ : Type*} [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
  {D₁ : DeformationData v₁ ι₁ κ₁} {D₂ : DeformationData v₂ ι₂ κ₂}
  {S : Type*} {u₁ : X₁ → S} {u₂ : X₂ → S} {b₁ : ℕ → D₁.Parameter} {b₂ : ℕ → D₂.Parameter}
  {U₁ : ℕ → X₁ → S} {U₂ : ℕ → X₂ → S} {s : ℕ → ℝ}

/-- **The bands over the neck are matched.**  Late, the parts of the two levels over the band are
homeomorphic over the strip, and maps that agree near punctures with the same value agree there. -/
theorem eventually_exists_match (hv₁ : IsStripMap v₁ Pm₁ Pp₁) (hv₂ : IsStripMap v₂ Pm₂ Pp₂)
    (hb₁ : Tendsto b₁ atTop (𝓝 0)) (hb₂ : Tendsto b₂ atTop (𝓝 0)) (hs : Tendsto s atTop atTop)
    (h₁ : InjOn u₁ Pp₁) (h₂ : InjOn u₂ Pm₂) (himg : u₁ '' Pp₁ = u₂ '' Pm₂)
    (hagree : ∀ q ∈ Pp₁, ∀ q' ∈ Pm₂, u₁ q = u₂ q' →
      ∀ᶠ a : ℕ × X₁ × X₂ in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ Pp₁ → a.2.2 ∉ Pm₂ →
        D₁.deform (b₁ a.1) a.2.1 = D₂.deform (b₂ a.1) a.2.2 + 2 * s a.1 * Complex.I →
        |(D₁.deform (b₁ a.1) a.2.1).im - s a.1| < 2 → U₁ a.1 a.2.1 = U₂ a.1 a.2.2) :
    ∀ᶠ j in atTop, ∃ φ : OpenPartialHomeomorph X₁ X₂,
      φ.source = {r | r ∉ Pm₁ ∪ Pp₁ ∧ |(D₁.deform (b₁ j) r - s j * Complex.I).im| < 2} ∧
      φ.target = {r | r ∉ Pm₂ ∪ Pp₂ ∧ |(D₂.deform (b₂ j) r + s j * Complex.I).im| < 2} ∧
      (∀ r ∈ φ.source,
        D₂.deform (b₂ j) (φ r) + s j * Complex.I = D₁.deform (b₁ j) r - s j * Complex.I) ∧
      ∀ r ∈ φ.source, U₁ j r = U₂ j (φ r) := by
  classical
  obtain ⟨R₁, N₁, σ₁, hN₁, hd₁, hσc₁, hσ₁, hall₁, hlim₁⟩ := hv₁.exists_lifts_top
  obtain ⟨R₂, N₂, σ₂, hN₂, hd₂, hσc₂, hσ₂, hall₂, hlim₂⟩ := hv₂.exists_lifts_bot
  obtain ⟨M₁, hM₁⟩ := D₁.exists_deform_eq_self
  obtain ⟨M₂, hM₂⟩ := D₂.exists_deform_eq_self
  have hm : ∀ q : Pp₁, ∃ q' : Pm₂, u₂ q' = u₁ q := fun q => by
    obtain ⟨q', hq', he⟩ := himg.subset (mem_image_of_mem u₁ q.2)
    exact ⟨⟨q', hq'⟩, he⟩
  have hm' : ∀ q' : Pm₂, ∃ q : Pp₁, u₁ q = u₂ q' := fun q' => by
    obtain ⟨q, hq, he⟩ := himg.symm.subset (mem_image_of_mem u₂ q'.2)
    exact ⟨⟨q, hq⟩, he⟩
  choose m hm using hm
  choose m' hm' using hm'
  have hmm : ∀ q, m' (m q) = q := fun q =>
    Subtype.ext (h₁ (m' (m q)).2 q.2 ((hm' _).trans (hm q)))
  have hmm' : ∀ q', m (m' q') = q' := fun q' =>
    Subtype.ext (h₂ (m (m' q')).2 q'.2 ((hm _).trans (hm' q')))
  have : Finite Pp₁ := (hv₁.finite.subset subset_union_right).to_subtype
  -- near matched punctures the maps agree
  have hag : ∀ᶠ j in atTop, ∀ (q : Pp₁) (w : ℂ), w ∈ endStrip 1 R₁ →
      w - 2 * s j * Complex.I ∈ endStrip (-1) R₂ → |w.im - s j| < 2 →
      D₁.deform (b₁ j) (σ₁ q w) = w →
      D₂.deform (b₂ j) (σ₂ (m q) (w - 2 * s j * Complex.I)) = w - 2 * s j * Complex.I →
      U₁ j (σ₁ q w) = U₂ j (σ₂ (m q) (w - 2 * s j * Complex.I)) := by
    refine eventually_all.2 fun q => ?_
    obtain ⟨pa, hpa, pb, hpb, hab⟩ :=
      eventually_prod_iff.1 (hagree q q.2 (m q) (m q).2 (hm q).symm)
    obtain ⟨O₁, hO₁, O₂, hO₂, hO⟩ := mem_nhds_prod_iff.1 hpb
    obtain ⟨R₁', hR₁'⟩ := hlim₁ q O₁ hO₁
    obtain ⟨R₂', hR₂'⟩ := hlim₂ (m q) O₂ hO₂
    filter_upwards [hpa, hs.eventually_ge_atTop (R₁' + 2), hs.eventually_ge_atTop (R₂' + 2)]
      with j hj hs₁ hs₂ w hw hw' hwb e₁ e₂
    have hb := abs_lt.1 hwb
    have him : (w - 2 * s j * Complex.I).im = w.im - 2 * s j := by simp
    have h := hab hj (hO (mk_mem_prod (hR₁' w hw (by linarith))
      (hR₂' _ hw' (by rw [him]; linarith))))
    exact h (fun h' => (hσ₁ q w hw).1 (.inr h')) (fun h' => (hσ₂ _ _ hw').1 (.inl h'))
      (by rw [e₁, e₂]; ring) (by rwa [e₁])
  filter_upwards [hag, hb₁.eventually (D₁.eventually_dist_deform_le one_pos),
    hb₂.eventually (D₂.eventually_dist_deform_le one_pos),
    hs.eventually_ge_atTop (max (max R₁ R₂) (max |M₁| |M₂|) + 3)] with j hagj hd₁j hd₂j hsj
  set t : ℝ := s j
  set A₁ := {r | r ∉ Pm₁ ∪ Pp₁ ∧ |(D₁.deform (b₁ j) r - t * Complex.I).im| < 2}
  set A₂ := {r | r ∉ Pm₂ ∪ Pp₂ ∧ |(D₂.deform (b₂ j) r + t * Complex.I).im| < 2}
  have hR : R₁ + 3 ≤ t ∧ R₂ + 3 ≤ t ∧ |M₁| + 3 ≤ t ∧ |M₂| + 3 ≤ t :=
    ⟨by linarith [(le_max_left R₁ R₂).trans (le_max_left _ (max |M₁| |M₂|))],
      by linarith [(le_max_right R₁ R₂).trans (le_max_left _ (max |M₁| |M₂|))],
      by linarith [(le_max_left |M₁| |M₂|).trans (le_max_right (max R₁ R₂) _)],
      by linarith [(le_max_right |M₁| |M₂|).trans (le_max_right (max R₁ R₂) _)]⟩
  have heq₁ : ∀ r, |(D₁.deform (b₁ j) r - t * Complex.I).im| < 2 →
      D₁.deform (b₁ j) r = v₁ r := fun r hr => hM₁ _ r <| by
    have h1 := (Complex.abs_im_le_norm (D₁.deform (b₁ j) r - v₁ r)).trans
      ((dist_eq_norm _ _).symm.trans_le (hd₁j r))
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, zero_mul, add_zero] at hr h1
    linarith [(abs_lt.1 hr).1, (abs_le.1 h1).2, le_abs_self M₁, le_abs_self (v₁ r).im, hR.2.2.1]
  have heq₂ : ∀ r, |(D₂.deform (b₂ j) r + t * Complex.I).im| < 2 →
      D₂.deform (b₂ j) r = v₂ r := fun r hr => hM₂ _ r <| by
    have h1 := (Complex.abs_im_le_norm (D₂.deform (b₂ j) r - v₂ r)).trans
      ((dist_eq_norm _ _).symm.trans_le (hd₂j r))
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.ofReal_im, zero_mul, add_zero] at hr h1
    linarith [(abs_lt.1 hr).2, (abs_le.1 h1).1, le_abs_self M₂, neg_le_abs (v₂ r).im, hR.2.2.2]
  have hA₁ : ∀ r ∈ A₁, |(v₁ r).im - t| < 2 := fun r hr => by
    have h := hr.2
    rw [heq₁ r hr.2] at h
    simpa using h
  have hA₂ : ∀ r ∈ A₂, |(v₂ r).im + t| < 2 := fun r hr => by
    have h := hr.2
    rw [heq₂ r hr.2] at h
    simpa using h
  have hw₁ : ∀ r ∈ A₁, v₁ r ∈ endStrip 1 R₁ ∧ v₁ r - 2 * t * Complex.I ∈ endStrip (-1) R₂ :=
    fun r hr => by
      have h := abs_lt.1 (hA₁ r hr)
      exact ⟨⟨hv₁.strip r hr.1, by linarith⟩,
        ⟨by simpa using hv₁.strip r hr.1, by simp; linarith⟩⟩
  have hw₂ : ∀ r ∈ A₂, v₂ r ∈ endStrip (-1) R₂ ∧ v₂ r + 2 * t * Complex.I ∈ endStrip 1 R₁ :=
    fun r hr => by
      have h := abs_lt.1 (hA₂ r hr)
      exact ⟨⟨hv₂.strip r hr.1, by linarith⟩,
        ⟨by simpa using hv₂.strip r hr.1, by simp; linarith⟩⟩
  -- the matched point on the sheet of a point
  have hP : X₁ → Nonempty Pp₁ := fun r => by
    obtain ⟨d, h1, h2, -⟩ := hv₁.exists_degree
    obtain ⟨p, -, hp⟩ := hv₁.meets r
    have hpos : 0 < Pm₁.ncard :=
      (ncard_pos (hv₁.finite.subset subset_union_left)).2 ⟨p, hp⟩
    exact ((ncard_pos (hv₁.finite.subset subset_union_right)).1
      (h2.symm ▸ h1 ▸ hpos)).to_subtype
  have hP' : X₂ → Nonempty Pm₂ := fun r => by
    obtain ⟨p, -, hp⟩ := hv₂.meets r
    exact ⟨⟨p, hp⟩⟩
  let lab₁ : X₁ → Pp₁ := fun r =>
    if h : ∃ a, σ₁ a (v₁ r) = r then h.choose else (hP r).some
  let lab₂ : X₂ → Pm₂ := fun r =>
    if h : ∃ a, σ₂ a (v₂ r) = r then h.choose else (hP' r).some
  have hlab₁ : ∀ r ∈ A₁, σ₁ (lab₁ r) (v₁ r) = r := fun r hr => by
    have h := hall₁ r hr.1 (hw₁ r hr).1.2
    simp only [lab₁, dif_pos h]
    exact h.choose_spec
  have hlab₂ : ∀ r ∈ A₂, σ₂ (lab₂ r) (v₂ r) = r := fun r hr => by
    have h := hall₂ r hr.1 (hw₂ r hr).1.2
    simp only [lab₂, dif_pos h]
    exact h.choose_spec
  -- the label is the sheet of the neighbourhood
  have huniq₁ : ∀ r ∈ A₁, ∀ a, r ∈ N₁ a → lab₁ r = a := fun r hr a ha => by
    by_contra hne
    exact disjoint_left.1 (hd₁ hne)
      (by simpa only [hlab₁ r hr] using (hσ₁ (lab₁ r) _ (hw₁ r hr).1).2.1) ha
  have huniq₂ : ∀ r ∈ A₂, ∀ a, r ∈ N₂ a → lab₂ r = a := fun r hr a ha => by
    by_contra hne
    exact disjoint_left.1 (hd₂ hne)
      (by simpa only [hlab₂ r hr] using (hσ₂ (lab₂ r) _ (hw₂ r hr).1).2.1) ha
  set f : X₁ → X₂ := fun r => σ₂ (m (lab₁ r)) (v₁ r - 2 * t * Complex.I) with hfdef
  set g : X₂ → X₁ := fun r => σ₁ (m' (lab₂ r)) (v₂ r + 2 * t * Complex.I) with hgdef
  have hf : ∀ r ∈ A₁, f r ∈ A₂ ∧ v₂ (f r) = v₁ r - 2 * t * Complex.I ∧
      lab₂ (f r) = m (lab₁ r) ∧ D₂.deform (b₂ j) (f r) = v₁ r - 2 * t * Complex.I := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := hσ₂ (m (lab₁ r)) _ (hw₁ r hr).2
    have h4 : D₂.deform (b₂ j) (f r) = v₁ r - 2 * t * Complex.I := by
      have h := abs_lt.1 (hA₁ r hr)
      refine (hM₂ _ _ ?_).trans h3
      rw [show v₂ (f r) = _ from h3]
      refine le_trans ?_ (neg_le_abs _)
      simp only [Complex.sub_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      linarith [le_abs_self M₂, hR.2.2.2]
    have hmem : f r ∈ A₂ := by
      refine ⟨h1, ?_⟩
      rw [h4]
      simpa [two_mul, sub_add_eq_sub_sub] using hA₁ r hr
    exact ⟨hmem, h3, huniq₂ _ hmem _ h2, h4⟩
  have hg : ∀ r ∈ A₂, g r ∈ A₁ ∧ v₁ (g r) = v₂ r + 2 * t * Complex.I ∧
      lab₁ (g r) = m' (lab₂ r) := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := hσ₁ (m' (lab₂ r)) _ (hw₂ r hr).2
    have h4 : D₁.deform (b₁ j) (g r) = v₂ r + 2 * t * Complex.I := by
      have h := abs_lt.1 (hA₂ r hr)
      refine (hM₁ _ _ ?_).trans h3
      rw [show v₁ (g r) = _ from h3]
      refine le_trans ?_ (le_abs_self _)
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.re_ofNat,
        Complex.im_ofNat, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
      linarith [le_abs_self M₁, hR.2.2.1]
    have hmem : g r ∈ A₁ := by
      refine ⟨h1, ?_⟩
      rw [h4]
      simpa [two_mul, add_sub_assoc, add_assoc] using hA₂ r hr
    exact ⟨hmem, h3, huniq₁ _ hmem _ h2⟩
  have hA₁o : IsOpen A₁ := by
    refine isOpen_iff_mem_nhds.2 fun r hr => ?_
    have hc := hv₁.continuousOn.continuousAt (hv₁.finite.isClosed.isOpen_compl.mem_nhds hr.1)
    filter_upwards [hv₁.finite.isClosed.isOpen_compl.mem_nhds hr.1,
      ((Complex.continuous_im.continuousAt.comp hc).sub continuousAt_const).abs.eventually_lt
        continuousAt_const (hA₁ r hr)] with p hp hpt
    replace hpt : |(v₁ p).im - t| < 2 := hpt
    refine ⟨hp, ?_⟩
    rw [hM₁ _ p (by
      linarith [(abs_lt.1 hpt).1, le_abs_self M₁, le_abs_self (v₁ p).im, hR.2.2.1])]
    simpa using hpt
  have hA₂o : IsOpen A₂ := by
    refine isOpen_iff_mem_nhds.2 fun r hr => ?_
    have hc := hv₂.continuousOn.continuousAt (hv₂.finite.isClosed.isOpen_compl.mem_nhds hr.1)
    filter_upwards [hv₂.finite.isClosed.isOpen_compl.mem_nhds hr.1,
      ((Complex.continuous_im.continuousAt.comp hc).add continuousAt_const).abs.eventually_lt
        continuousAt_const (hA₂ r hr)] with p hp hpt
    replace hpt : |(v₂ p).im + t| < 2 := hpt
    refine ⟨hp, ?_⟩
    rw [hM₂ _ p (by
      linarith [(abs_lt.1 hpt).2, le_abs_self M₂, neg_le_abs (v₂ p).im, hR.2.2.2])]
    simpa using hpt
  refine ⟨{
    toFun := f
    invFun := g
    source := A₁
    target := A₂
    map_source' := fun r hr => (hf r hr).1
    map_target' := fun r hr => (hg r hr).1
    left_inv' := fun r hr => by
      show σ₁ (m' (lab₂ (f r))) (v₂ (f r) + 2 * t * Complex.I) = r
      rw [(hf r hr).2.2.1, hmm, (hf r hr).2.1, sub_add_cancel, hlab₁ r hr]
    right_inv' := fun r hr => by
      show σ₂ (m (lab₁ (g r))) (v₁ (g r) - 2 * t * Complex.I) = r
      rw [(hg r hr).2.2, hmm', (hg r hr).2.1, add_sub_cancel_right, hlab₂ r hr]
    open_source := hA₁o
    open_target := hA₂o
    continuousOn_toFun := fun r hr => ?_
    continuousOn_invFun := fun r hr => ?_ }, rfl, rfl, fun r hr => ?_, fun r hr => ?_⟩
  · have hN : N₁ (lab₁ r) ∈ 𝓝[A₁] r := mem_nhdsWithin_of_mem_nhds ((hN₁ _).1.mem_nhds
      (by have h := (hσ₁ (lab₁ r) _ (hw₁ r hr).1).2.1; rwa [hlab₁ r hr] at h))
    refine (((hσc₂ (m (lab₁ r))).comp (f := fun p => v₁ p - 2 * t * Complex.I)
      ((hv₁.continuousOn.mono fun p hp => hp.1).sub continuousOn_const) fun p hp => (hw₁ p hp).2)
        r hr).congr_of_eventuallyEq ?_ rfl
    filter_upwards [hN, self_mem_nhdsWithin] with p hpN hp
    show σ₂ (m (lab₁ p)) _ = _
    rw [huniq₁ p hp _ hpN]
    rfl
  · have hN : N₂ (lab₂ r) ∈ 𝓝[A₂] r := mem_nhdsWithin_of_mem_nhds ((hN₂ _).1.mem_nhds
      (by have h := (hσ₂ (lab₂ r) _ (hw₂ r hr).1).2.1; rwa [hlab₂ r hr] at h))
    refine (((hσc₁ (m' (lab₂ r))).comp (f := fun p => v₂ p + 2 * t * Complex.I)
      ((hv₂.continuousOn.mono fun p hp => hp.1).add continuousOn_const) fun p hp => (hw₂ p hp).2)
        r hr).congr_of_eventuallyEq ?_ rfl
    filter_upwards [hN, self_mem_nhdsWithin] with p hpN hp
    show σ₁ (m' (lab₂ p)) _ = _
    rw [huniq₂ p hp _ hpN]
    rfl
  · show D₂.deform (b₂ j) (f r) + t * Complex.I = _
    rw [(hf r hr).2.2.2, heq₁ r hr.2]
    ring
  · show U₁ j r = U₂ j (f r)
    conv_lhs => rw [← hlab₁ r hr]
    refine hagj (lab₁ r) (v₁ r) (hw₁ r hr).1 (hw₁ r hr).2 (hA₁ r hr) ?_ (hf r hr).2.2.2
    rw [hlab₁ r hr, heq₁ r hr.2]

end BorderedFloer.Strips
