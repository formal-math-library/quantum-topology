/-
Lifts on discs about exceptional points do not meet.
-/
import Canon.Lemmas.RiemannSurface.UnbranchedSheets
import Canon.Lemmas.BorderedFloer.Strips.Source.Atlas

/-!
# Lifts on two discs are disjoint

Two lifts of an open map to a branched cover of the disc, each on a disc over whose punctured
image the cover is unbranched, meet nowhere as soon as they meet at most inside smaller sets.
For the places where they meet are open and closed in the punctured discs, and at the centres a
punctured neighbourhood of a common value would be covered by each of them.

## Main results

* `DiscBranchedCover.exists_nhds_isPreconnected_diff`: punctured neighbourhoods.
* `DiscBranchedCover.IsDiscMap.image_mem_nhds_of_lift`: lifts are open off the branch values.
* `DiscBranchedCover.IsDiscMap.disjoint_lifts`: **the disjointness**.
* `BorderedFloer.Strips.DeformationData.eventually_image_mem_nhds`: deformed maps are open inside.
-/

noncomputable section

open Set Metric Filter Topology EuclideanHalfSpace
open scoped Manifold ContDiff

namespace DiscBranchedCover

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X]

/-- An inside point has small neighbourhoods that stay connected without it. -/
theorem exists_nhds_isPreconnected_diff {Q : X} (hQ : Q ∉ (𝓡∂ 2).boundary X) {M : Set X}
    (hM : M ∈ 𝓝 Q) : ∃ W ⊆ M, W ∈ 𝓝 Q ∧ IsPreconnected (W \ {Q}) := by
  set e := chartAt (EuclideanHalfSpace 2) Q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ Q
  have hQe : Q ∈ e.source := mem_chart_source _ Q
  set c := coord e Q
  have hc : 0 < c.im := (coord_im_nonneg e Q).lt_of_ne' fun h =>
    hQ ((coord_im_eq_zero_iff he hQe).1 h)
  obtain ⟨r, hr, hball⟩ := exists_half_disc e hQe hM
  obtain ⟨ε, hε, hεr, hεc⟩ : ∃ ε > 0, ε ≤ r ∧ ε ≤ c.im :=
    ⟨min r c.im, lt_min hr hc, min_le_left _ _, min_le_right _ _⟩
  have him : ∀ z ∈ ball c ε, 0 ≤ z.im := fun z hz => by
    have h1 := (Complex.abs_im_le_norm (z - c)).trans_lt (mem_ball_iff_norm.1 hz)
    rw [Complex.sub_im] at h1
    linarith [(abs_lt.1 h1).1]
  have hhalf : ∀ z ∈ ball c ε, z ∈ half e ∧ param e z ∈ M := fun z hz =>
    hball z (ball_subset_ball hεr hz) (him z hz)
  have hcontp : ContinuousOn (param e) (ball c ε) :=
    (continuousOn_param e).mono fun z hz => (hhalf z hz).1.2
  refine ⟨param e '' ball c ε, image_subset_iff.2 fun z hz => (hhalf z hz).2, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hQe, ((continuousOn_coord e).continuousAt
      (e.open_source.mem_nhds hQe)).preimage_mem_nhds (ball_mem_nhds c hε)] with s hs hsc
    exact ⟨coord e s, hsc, param_coord e hs⟩
  have heq : param e '' ball c ε \ {Q} = param e '' (ball c ε \ {c}) := by
    ext s
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hne⟩
      exact ⟨z, ⟨hz, fun h : z = c => hne (by rw [h]; exact param_coord e hQe)⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hzc⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, fun h : param e z = Q => hzc (show z = c from ?_)⟩
      rw [← coord_param e (hhalf z hz).1, h]
  have hpunct : ball c ε \ {c} =
      (fun p : ℝ × ℝ => c + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)) ''
        (Ioo 0 ε ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨hz, hzc⟩
      refine ⟨(‖z - c‖, Complex.arg (z - c)), ⟨⟨norm_pos_iff.2 (sub_ne_zero.2 hzc),
        mem_ball_iff_norm.1 hz⟩, mem_univ _⟩, ?_⟩
      show c + (‖z - c‖ : ℂ) * Complex.exp (Complex.arg (z - c) * Complex.I) = z
      rw [Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · simp [abs_of_pos hρ.1, hρ.2, Complex.norm_exp_ofReal_mul_I]
      · simp [hρ.1.ne', Complex.exp_ne_zero]
  rw [heq]
  refine IsPreconnected.image ?_ _ (hcontp.mono sdiff_subset)
  rw [hpunct]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)

namespace IsDiscMap

variable [CompactSpace X] {f : X → ℂ} (hf : IsDiscMap f) (hnc : IsNowhereConstant f) {d : ℕ}
  (hd : ∀ w : ℂ, ‖w‖ ≤ 1 → (f ⁻¹' {w}).ncard ≤ d) {Y : Type*} [TopologicalSpace Y] {g : Y → ℂ}
include hf hnc hd

/-- Where the fibre is full a continuous lift of an open map is open. -/
theorem image_mem_nhds_of_lift {F : Y → X} {K : Set Y} {p : Y} (hK : K ∈ 𝓝 p)
    (hFc : ContinuousOn F K) (hFv : ∀ r ∈ K, f (F r) = g r)
    (hgo : ∀ U ∈ 𝓝 p, g '' U ∈ 𝓝 (g p)) (hfull : (f ⁻¹' {g p}).ncard = d) :
    F '' K ∈ 𝓝 (F p) := by
  obtain ⟨U, -, hUo, hpU, hinj, -⟩ := hf.exists_injOn_of_ncard_eq hnc hd (q := F p)
    (by rw [hFv p (mem_of_mem_nhds hK)]; exact hfull) univ_mem
  have hU' : K ∩ F ⁻¹' U ∈ 𝓝 p :=
    inter_mem hK ((hFc.continuousAt hK).preimage_mem_nhds (hUo.mem_nhds hpU))
  refine mem_of_superset (inter_mem (hUo.mem_nhds hpU) (hf.continuous.continuousAt.preimage_mem_nhds
    (by rw [hFv p (mem_of_mem_nhds hK)]; exact hgo _ hU'))) ?_
  rintro s ⟨hsU, r, ⟨hrK, hrU⟩, hr⟩
  exact ⟨r, hrK, hinj hrU hsU ((hFv r hrK).trans hr)⟩

/-- **The disjointness.** -/
theorem disjoint_lifts [T2Space Y] {K K' : Set Y} (hK : IsCompact K) (hK' : IsCompact K')
    {F F' : Y → X} (hFc : ContinuousOn F K) (hFi : InjOn F K) (hFv : ∀ r ∈ K, f (F r) = g r)
    (hFc' : ContinuousOn F' K') (hFi' : InjOn F' K') (hFv' : ∀ r ∈ K', f (F' r) = g r)
    (hg1 : ∀ r ∈ K ∪ K', ‖g r‖ < 1) (hgo : ∀ r ∈ K ∪ K', ∀ U ∈ 𝓝 r, g '' U ∈ 𝓝 (g r))
    {r₀ r₀' : Y} (hr₀ : r₀ ∈ interior K) (hr₀' : r₀' ∈ interior K')
    (hfull : ∀ r ∈ K, r ≠ r₀ → (f ⁻¹' {g r}).ncard = d)
    (hfull' : ∀ r ∈ K', r ≠ r₀' → (f ⁻¹' {g r}).ncard = d)
    (hconn : IsPreconnected (interior K \ {r₀})) (hconn' : IsPreconnected (interior K' \ {r₀'}))
    (hacc : r₀ ∈ closure (interior K \ {r₀})) (hacc' : r₀' ∈ closure (interior K' \ {r₀'}))
    {A A' : Set Y} (hA : A ⊆ interior K) (hA' : A' ⊆ interior K')
    (hcoll : ∀ r ∈ K, ∀ r' ∈ K', F r = F' r' → r ∈ A ∧ r' ∈ A')
    (hne : ∃ r ∈ interior K \ {r₀}, r ∉ A) (hne' : ∃ r ∈ interior K' \ {r₀'}, r ∉ A') :
    ∀ r ∈ K, ∀ r' ∈ K', F r ≠ F' r' := by
  classical
  -- off the centres
  have hoff : ∀ {L L' : Set Y}, IsCompact L' → ∀ {G G' : Y → X}, ContinuousOn G L →
      (∀ r ∈ L, f (G r) = g r) → ContinuousOn G' L' → (∀ r ∈ L', f (G' r) = g r) →
      L ⊆ K ∪ K' → L' ⊆ K ∪ K' → ∀ {s : Y}, (∀ r ∈ L, r ≠ s → (f ⁻¹' {g r}).ncard = d) →
      IsPreconnected (interior L \ {s}) → ∀ {B B' : Set Y}, B ⊆ interior L → B' ⊆ interior L' →
      (∀ r ∈ L, ∀ r' ∈ L', G r = G' r' → r ∈ B ∧ r' ∈ B') →
      (∃ r ∈ interior L \ {s}, r ∉ B) → ∀ r ∈ L, r ≠ s → ∀ r' ∈ L', G r ≠ G' r' := by
    intro L L' hL' G G' hGc hGv hGc' hGv' hLK hLK' s hfullL hconnL B B' hB hB' hcollL hneL
      r hr hrs r' hr' he
    have hopen : IsOpen ((interior L \ {s}) ∩ G ⁻¹' (G' '' L')) := by
      refine isOpen_iff_mem_nhds.2 fun r ⟨hr, r', hr', he⟩ => ?_
      have hrL := interior_subset hr.1
      have hrB' := (hcollL r hrL r' hr' he.symm).2
      have hfr : g r' = g r := by rw [← hGv' r' hr', he, hGv r hrL]
      have hn : G' '' L' ∈ 𝓝 (G r) := he ▸ hf.image_mem_nhds_of_lift hnc hd
        (mem_interior_iff_mem_nhds.1 (hB' hrB')) hGc' hGv' (hgo r' (hLK' hr'))
        (hfr ▸ hfullL r hrL hr.2)
      exact inter_mem ((isOpen_interior.sdiff isClosed_singleton).mem_nhds hr)
        ((hGc.continuousAt (mem_interior_iff_mem_nhds.1 hr.1)).preimage_mem_nhds hn)
    have hclosed : IsOpen ((interior L \ {s}) \ G ⁻¹' (G' '' L')) :=
      (hGc.mono (sdiff_subset.trans interior_subset)).isOpen_inter_preimage
        (isOpen_interior.sdiff isClosed_singleton)
        ((hL'.image_of_continuousOn hGc').isClosed.isOpen_compl)
    obtain ⟨r₁, hr₁, hr₁B⟩ := hneL
    obtain ⟨z, -, hz, hz'⟩ := hconnL _ _ hopen hclosed
      (fun z hz => if h : G z ∈ G' '' L' then .inl ⟨hz, h⟩ else .inr ⟨hz, h⟩)
      ⟨r, ⟨hB (hcollL r hr r' hr' he).1, hrs⟩, ⟨hB (hcollL r hr r' hr' he).1, hrs⟩,
        r', hr', he.symm⟩
      ⟨r₁, hr₁, hr₁, fun ⟨r₂, hr₂, h⟩ =>
        hr₁B (hcollL r₁ (interior_subset hr₁.1) r₂ hr₂ h.symm).1⟩
    exact hz'.2 hz.2
  have hoff₁ := hoff (L := K) (L' := K') hK' hFc hFv hFc' hFv' subset_union_left subset_union_right
    (s := r₀) hfull hconn hA hA' hcoll hne
  have hoff₂ := hoff (L := K') (L' := K) hK hFc' hFv' hFc hFv subset_union_right subset_union_left
    (s := r₀') hfull' hconn' hA' hA (fun r hr r' hr' h => (hcoll r' hr' r hr h.symm).symm) hne'
  intro r hr r' hr' he
  obtain rfl : r = r₀ := by_contra fun h => hoff₁ r hr h r' hr' he
  obtain rfl : r' = r₀' := by_contra fun h => hoff₂ r' hr' h r hr he.symm
  -- at the centres
  have hQ : F r ∉ (𝓡∂ 2).boundary X := fun h => by
    have := hf.norm_boundary _ h
    rw [hFv r hr] at this
    exact (hg1 r (.inl hr)).ne this
  have hR : IsClosed (F '' (K \ interior K)) :=
    ((hK.diff isOpen_interior).image_of_continuousOn (hFc.mono sdiff_subset)).isClosed
  have hR' : IsClosed (F' '' (K' \ interior K')) :=
    ((hK'.diff isOpen_interior).image_of_continuousOn (hFc'.mono sdiff_subset)).isClosed
  have hQR : F r ∉ F '' (K \ interior K) := fun ⟨s, hs, h⟩ =>
    hs.2 (hFi hs.1 hr h ▸ hr₀)
  have hQR' : F r ∉ F' '' (K' \ interior K') := fun ⟨s, hs, h⟩ =>
    hs.2 (hFi' hs.1 hr' (h.trans he) ▸ hr₀')
  obtain ⟨W, hWsub, hW, hWc⟩ := exists_nhds_isPreconnected_diff hQ
    ((hR.union hR').isOpen_compl.mem_nhds fun h => h.elim hQR hQR')
  set W₀ := interior W \ {F r}
  have hcover : ∀ {L : Set Y}, IsCompact L → ∀ {G : Y → X}, ContinuousOn G L → InjOn G L →
      (∀ p ∈ L, f (G p) = g p) → L ⊆ K ∪ K' → ∀ {s : Y}, G s = F r → s ∈ interior L →
      (∀ p ∈ L, p ≠ s → (f ⁻¹' {g p}).ncard = d) → s ∈ closure (interior L \ {s}) →
      Disjoint W (G '' (L \ interior L)) → W \ {F r} ⊆ G '' L := by
    intro L hL G hGc hGi hGv hLK s hs hsL hfullL haccL hdisj z hz
    by_contra hzout
    have hnhds : G '' L ∩ (W \ {F r}) ⊆ interior (G '' L) := by
      rintro _ ⟨⟨p, hp, rfl⟩, hpW, hpne⟩
      have hpi : p ∈ interior L := by
        by_contra h
        exact disjoint_left.1 hdisj hpW (mem_image_of_mem G ⟨hp, h⟩)
      have hps : p ≠ s := fun h => hpne (h ▸ hs)
      exact mem_interior_iff_mem_nhds.2 (hf.image_mem_nhds_of_lift hnc hd
        (mem_interior_iff_mem_nhds.1 hpi) hGc hGv (hgo p (hLK hp)) (hfullL p hp hps))
    obtain ⟨p, hpW, hpL, hps⟩ := mem_closure_iff_nhds.1 haccL (L ∩ G ⁻¹' W)
      (inter_mem (mem_interior_iff_mem_nhds.1 hsL)
        ((hGc.continuousAt (mem_interior_iff_mem_nhds.1 hsL)).preimage_mem_nhds (hs.symm ▸ hW)))
    have hpne : G p ≠ F r := fun h =>
      hps (hGi hpW.1 (interior_subset hsL) (h.trans hs.symm))
    obtain ⟨z', hz', h1, h2⟩ := hWc (interior (G '' L)) (G '' L)ᶜ isOpen_interior
      (hL.image_of_continuousOn hGc).isClosed.isOpen_compl
      (fun z' hz' => if h : z' ∈ G '' L then .inl (hnhds ⟨h, hz'⟩) else .inr h)
      ⟨G p, ⟨hpW.2, hpne⟩, hnhds ⟨⟨p, hpW.1, rfl⟩, hpW.2, hpne⟩⟩ ⟨z, hz, hzout⟩
    exact h2 (interior_subset h1)
  have h₁ := hcover hK hFc hFi hFv subset_union_left rfl hr₀ hfull hacc
    (disjoint_left.2 fun z hz h => hWsub hz (.inl h))
  have h₂ := hcover hK' hFc' hFi' hFv' subset_union_right he.symm hr₀' hfull' hacc'
    (disjoint_left.2 fun z hz h => hWsub hz (.inr h))
  obtain ⟨p, hpW, hpL, hps⟩ := mem_closure_iff_nhds.1 hacc (K ∩ F ⁻¹' W)
    (inter_mem (mem_interior_iff_mem_nhds.1 hr₀)
      ((hFc.continuousAt (mem_interior_iff_mem_nhds.1 hr₀)).preimage_mem_nhds hW))
  obtain ⟨p', hp', he'⟩ := h₂ ⟨hpW.2, fun h => hps (hFi hpW.1 hr h)⟩
  exact hoff₁ p hpW.1 hps p' hp' he'.symm

end IsDiscMap

end DiscBranchedCover

namespace BorderedFloer.Strips.DeformationData

open DiscBranchedCover StripCover

variable {X : Type*} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type*} [Fintype ι] [Fintype κ]
  (D : DeformationData v ι κ) {P Q : Set X}

/-- For small parameters the completed deformed map takes inside points into the open disc and is
open at them. -/
theorem eventually_image_mem_nhds (hv : IsStripMap v P Q) :
    ∀ᶠ b in 𝓝 (0 : D.Parameter), ∀ r ∉ (𝓡∂ 2).boundary X,
      ‖completion (D.deform b) P Q r‖ < 1 ∧
        ∀ U ∈ 𝓝 r, completion (D.deform b) P Q '' U ∈ 𝓝 (completion (D.deform b) P Q r) := by
  filter_upwards [D.eventually_exists_adapted hv] with b hadapt r hr
  set h := completion (D.deform b) P Q with hdef
  obtain ⟨C, hC1, hC2⟩ := hadapt
  have hs := @BorderedRiemannSurface.IsAdapted.surface X _ C cs _ hC1
  have hb : r ∉ @ModelWithCorners.boundary ℝ _ _ _ _ _ _ (𝓡∂ 2) X _ C := fun h =>
    hr ((@BorderedRiemannSurface.IsAdapted.mem_boundary_iff X _ C cs _ _ hC1 r).1 h)
  have hf := @IsStripMap.isDiscMap X _ C _ _ _ hC2 hs
  have hnc := @IsStripMap.isNowhereConstant X _ C _ _ _ hC2 hs
  rw [← hdef] at hf hnc
  have hlt : ‖h r‖ < 1 := lt_of_le_of_ne (@IsDiscMap.norm_le X _ C _ hf r) fun he =>
    hb (@IsDiscMap.mem_boundary_of_norm_eq_one X _ C hs _ hf hnc r he)
  refine ⟨hlt, fun U hU => ?_⟩
  obtain ⟨m, hm, hspec⟩ := @IsDiscMap.exists_local_fibres X _ C hs _ hf hnc r
  obtain ⟨U', hU', -, hrU', -, -, hev⟩ := hspec U hU
  filter_upwards [hev, (isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z hz hz1
  rcases eq_or_ne z (h r) with rfl | hne
  · exact mem_image_of_mem _ (mem_of_mem_nhds hU)
  · obtain ⟨s, hs', hse⟩ := nonempty_of_ncard_ne_zero
      ((hz (le_of_lt hz1) hne).1.trans_ne hm.ne')
    exact ⟨s, hU' hs', hse⟩

end BorderedFloer.Strips.DeformationData
