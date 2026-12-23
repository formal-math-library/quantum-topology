import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Cells.HalfBall
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Agreement
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Move
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.Local
import Canon.Lemmas.BordismPresentation.StringNet.Value.Congr

/-!
# The centre leaves a disc along a free segment

The centre of a disc is carried out of the disc, fixing a closed set, when the segment from the
centre to the middle of the right side misses that set.  So a function that is local off some
points, of which the disc holds its centre alone, takes one value on two graphs if they agree
outside the disc, have one value in it and miss this segment: the disc moved back misses all the
points.

## Main results

* `BordismPresentation.StringNets.exists_isSurfaceAut_exit`: the centre leaves the disc.
* `BordismPresentation.StringNets.IsLocalIn.eq_of_free`: the two values are equal.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S} {g : ℂ → S}
  {P : Set S}

/-- The middle of the right side of the square. -/
noncomputable abbrev rightMiddle : ℂ := ⟨1, 1 / 2⟩

/-- **The centre leaves the disc**: if the segment from the centre to the middle of the right
side misses a closed set, an automorphism which fixes that set carries the centre out of the
disc. -/
theorem exists_isSurfaceAut_exit (hd : IsEmbeddedDisc σ univ g) {A : Set S} (hA : IsClosed A)
    (hfree : Disjoint (g '' segment ℝ squareCentre rightMiddle) A) :
    ∃ ψ : S ≃ₜ S, IsSurfaceAut σ ψ ∧ (∀ x ∈ A, ψ x = x) ∧
      ψ (g squareCentre) ∉ g '' unitSquare := by
  classical
  set m := rightMiddle with hm
  have hmS : m ∈ unitSquare := ⟨⟨by norm_num, le_rfl⟩, by norm_num, by norm_num⟩
  have hsq : segment ℝ squareCentre m ⊆ unitSquare :=
    isPiece_unitSquare.convex.segment_subset (interior_subset squareCentre_mem_interior) hmS
  -- a neighbourhood of the segment with no point over the set
  have hclosed : IsClosed (unitSquare ∩ g ⁻¹' A) :=
    (continuousOn_disc hd).preimage_isClosed_of_isClosed isCompact_unitSquare.isClosed hA
  have hcomp : IsCompact (segment ℝ squareCentre m) := by
    rw [segment_eq_image ℝ squareCentre m]
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hδsub⟩ := hcomp.exists_thickening_subset_open hclosed.isOpen_compl
    fun z hz hzA => hfree.le_bot ⟨mem_image_of_mem g hz, hzA.2⟩
  have hnear : ∀ z ∈ unitSquare, dist z m < δ → g z ∉ A := fun z hz hzd hzA =>
    hδsub (Metric.mem_thickening_iff.2 ⟨m, right_mem_segment ℝ _ _, hzd⟩) ⟨hz, hzA⟩
  -- a chart in which the disc is affine next to a point of the right side
  obtain ⟨e, he, hme⟩ := σ.exists_chart (g m)
  obtain ⟨r, hr, 𝒜, h𝒜, hsel⟩ := exists_positive_selection hd hmS he hme
  set ρ : ℝ := min (min (r / 3) (δ / 3)) (1 / 3) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hρr : ρ ≤ r / 3 := (min_le_left _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hρ1 : ρ ≤ 1 / 3 := min_le_right _ _
  set R := similarity Complex.I m with hR
  have hRre : ∀ w : ℂ, (R w).re = 1 - w.im := fun w => by
    simp [hR, similarity_apply, hm, sub_eq_neg_add]
  have hRim : ∀ w : ℂ, (R w).im = w.re + 1 / 2 := fun w => by simp [hR, similarity_apply, hm]
  have hbox : ∀ w ∈ Icc (-ρ) ρ ×ℂ Icc 0 ρ, R w ∈ unitSquare ∩ Metric.ball m r := by
    rintro w ⟨⟨w1, w2⟩, w3, w4⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> try (simp only [hRre, hRim]; linarith)
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, hRre, hRim, show m.re = 1 from rfl,
      show m.im = 1 / 2 from rfl, show 1 - w.im - 1 = -w.im by ring,
      show w.re + 1 / 2 - 1 / 2 = w.re by ring, abs_neg, abs_of_nonneg w3]
    have := abs_le.2 ⟨w1, w2⟩
    linarith
  have hopen : ∀ w ∈ Ioo (-ρ) ρ ×ℂ Ioo 0 ρ,
      PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) (e ∘ g ∘ R) w := by
    intro w hw
    refine ⟨Ioo (-ρ) ρ ×ℂ Ioo 0 ρ, (isOpen_Ioo.reProdIm isOpen_Ioo).mem_nhds hw,
      𝒜.image fun a => a.comp R, fun a ha => ?_, fun y hy => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
      rw [AffineMap.comp_linear, LinearMap.det_comp]
      have hI := det_similarity_linear_pos (d := Complex.I) Complex.I_ne_zero m
      simpa using mul_pos (h𝒜 b hb) hI
    · obtain ⟨a, ha, ea⟩ := (hsel _ (hbox y ⟨Ioo_subset_Icc_self hy.1,
        Ioo_subset_Icc_self hy.2⟩)).2
      exact ⟨_, Finset.mem_image_of_mem _ ha, ea⟩
  obtain ⟨x₀, hx₀, r₁, hr₁, T₀, hT₀, hfT₀⟩ := exists_halfBall_affine (f := e ∘ g ∘ R)
    (show -ρ < ρ by linarith) hρ0
    ((e.continuousOn.comp ((continuousOn_disc hd).mono inter_subset_left)
      fun z hz => (hsel z hz).1).comp R.continuous_of_finiteDimensional.continuousOn hbox)
    (𝒜.image fun a => a.comp R)
    (fun w hw => let ⟨a, ha, ea⟩ := (hsel _ (hbox w hw)).2
      ⟨a.comp R, Finset.mem_image_of_mem (fun b => b.comp R) ha, ea⟩) hopen
  set z₁ := R x₀ with hz₁
  set T := T₀.comp (similarity (-Complex.I) (Complex.I * m)) with hT
  have hTdet : 0 < LinearMap.det T.linear := by
    rw [hT, AffineMap.comp_linear, LinearMap.det_comp]
    exact mul_pos hT₀ (det_similarity_linear_pos (neg_ne_zero.2 Complex.I_ne_zero) _)
  have hTinj : Function.Injective T := by
    rw [← AffineMap.linear_injective_iff]
    exact (LinearMap.equivOfDetNeZero T.linear hTdet.ne').injective
  have hx₀' : (x₀ : ℂ) ∈ Icc (-ρ) ρ ×ℂ Icc 0 ρ :=
    ⟨by simpa using Ioo_subset_Icc_self hx₀, by simpa using hρ0.le⟩
  have hz₁S : z₁ ∈ unitSquare := (hbox _ hx₀').1
  have hz₁e : g z₁ ∈ e.source := (hsel _ (hbox _ hx₀')).1
  have hTg : ∀ z : ℂ, z.re ≤ 1 → ‖z - z₁‖ < r₁ → e (g z) = T z := by
    intro z hz hzd
    set w := -Complex.I * z + Complex.I * m with hw
    have hRw : R w = z := by
      simp only [hR, similarity_apply, hw]
      linear_combination (-z + m) * Complex.I_mul_I
    have hwn : ‖w - x₀‖ < r₁ := by
      rwa [← hRw, hz₁, hR, similarity_apply, similarity_apply, add_sub_add_right_eq_sub,
        ← mul_sub, norm_mul, Complex.norm_I, one_mul] at hzd
    have hwi : 0 ≤ w.im := by
      have := hRre w
      rw [hRw] at this
      linarith
    have := hfT₀ w hwn hwi
    rw [Function.comp_apply, Function.comp_apply, hRw] at this
    rw [this, hT, AffineMap.comp_apply, similarity_apply, ← hw]
  have hz₁re : z₁.re = 1 := by simp [hz₁, hRre]
  have hz₁d : dist z₁ m < min (min δ r) (1 / 3) := by
    rw [dist_eq_norm, hz₁, hR, similarity_apply, add_sub_cancel_right, norm_mul, Complex.norm_I,
      one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact lt_min (lt_min (by linarith [abs_lt.2 hx₀]) (by linarith [abs_lt.2 hx₀]))
      ((abs_lt.2 hx₀).trans_le hρ1)
  have hTz₁ : T z₁ = e (g z₁) := (hTg z₁ hz₁re.le (by simpa using hr₁)).symm
  -- a small square at that point
  have hgood : ∀ᶠ z in 𝓝 z₁, ‖z - z₁‖ < r₁ ∧ dist z m < min (min δ r) (1 / 3) ∧ T z ∈ e.target ∧
      e.symm (T z) ∉ A ∧ (e.symm (T z) ∈ g '' unitSquare →
        e.symm (T z) ∈ g '' (unitSquare ∩ Metric.ball z₁ r₁)) := by
    have h1 : ContinuousAt T z₁ := T.continuous_of_finiteDimensional.continuousAt
    have hback : e.symm (T z₁) = g z₁ := by rw [hTz₁, e.left_inv hz₁e]
    have htgt : T z₁ ∈ e.target := hTz₁ ▸ e.map_source hz₁e
    have h2 : Tendsto (fun z => e.symm (T z)) (𝓝 z₁) (𝓝 (g z₁)) :=
      hback ▸ ((e.continuousAt_symm htgt).comp h1).tendsto
    filter_upwards [Metric.ball_mem_nhds z₁ hr₁,
      (isOpen_lt (by fun_prop : Continuous fun z => dist z m) continuous_const).mem_nhds hz₁d,
      h1.preimage_mem_nhds (e.open_target.mem_nhds htgt),
      h2.eventually (hA.isOpen_compl.mem_nhds
        (hnear z₁ hz₁S (hz₁d.trans_le ((min_le_left _ _).trans (min_le_left _ _))))),
      h2.eventually (eventually_mem_image_imp hd isPiece_unitSquare hz₁S
        (Metric.ball_mem_nhds z₁ hr₁))] with z a b c d f
    exact ⟨by rwa [Metric.mem_ball, dist_eq_norm] at a, b, c, d, f⟩
  obtain ⟨s₀, hs₀, hs₀'⟩ := Metric.eventually_nhds_iff.1 hgood
  set s : ℝ := min (s₀ / 3) (1 / 10) with hs
  have hs0 : 0 < s := lt_min (by linarith) (by norm_num)
  have hs1 : s ≤ 1 / 10 := min_le_right _ _
  set B := similarity ((2 * s : ℝ) : ℂ) (z₁ - ((2 * s : ℝ) : ℂ) * squareCentre) with hB
  have hBre : ∀ w : ℂ, (B w).re = 1 + 2 * s * (w.re - 1 / 2) := fun w => by
    simp [hB, similarity_apply, hz₁re]
    ring
  have hBim : ∀ w : ℂ, (B w).im = z₁.im + 2 * s * (w.im - 1 / 2) := fun w => by
    simp [hB, similarity_apply]
    ring
  have hBmem : ∀ w ∈ unitSquare, dist (B w) z₁ < s₀ := by
    rintro w ⟨⟨w1, w2⟩, w3, w4⟩
    rw [dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    rw [Complex.sub_re, Complex.sub_im, hBre, hBim, hz₁re, add_sub_cancel_left,
      add_sub_cancel_left, abs_mul (2 * s), abs_mul (2 * s), abs_of_pos (by linarith : 0 < 2 * s)]
    have h1 : |w.re - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h2 : |w.im - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    nlinarith [min_le_left (s₀ / 3) (1 / 10 : ℝ)]
  have hin : MapsTo (T.comp B) unitSquare e.target := fun w hw => (hs₀' (hBmem w hw)).2.2.1
  set h₁ : ℂ → S := e.symm ∘ T.comp B with hh₁
  have hd₁ : IsEmbeddedDisc σ univ h₁ := isEmbeddedDisc_symm_comp he (T.comp B) (by
    rw [AffineMap.comp_linear, LinearMap.det_comp]
    exact mul_pos hTdet (det_similarity_linear_pos (by simpa using hs0.ne') _))
    hin (mapsTo_univ _ _)
  have hh₁A : ∀ w ∈ unitSquare, h₁ w ∉ A := fun w hw => (hs₀' (hBmem w hw)).2.2.2.1
  set a₁ : ℂ := ⟨1 / 4, 1 / 2⟩ with ha₁
  set b₁ : ℂ := ⟨3 / 4, 1 / 2⟩ with hb₁
  have ha₁o : a₁ ∈ openUnitSquare := ⟨⟨by norm_num [ha₁], by norm_num [ha₁]⟩,
    by norm_num [ha₁], by norm_num [ha₁]⟩
  have hb₁o : b₁ ∈ openUnitSquare := ⟨⟨by norm_num [hb₁], by norm_num [hb₁]⟩,
    by norm_num [hb₁], by norm_num [hb₁]⟩
  -- the centre goes to the inner point of the small square
  set q := B a₁ with hq
  have hqre : q.re = 1 - s / 2 := by rw [hq, hBre]; simp [ha₁]; ring
  have hqim : q.im = z₁.im := by rw [hq, hBim]; simp [ha₁]
  have hqd := (hs₀' (hBmem a₁ (openUnitSquare_subset ha₁o))).2.1
  rw [← hq] at hqd
  have hqo : q ∈ openUnitSquare := by
    have := abs_lt.1 ((Complex.abs_im_le_norm (q - m)).trans_lt
      (dist_eq_norm q m ▸ hqd.trans_le (min_le_right _ _)))
    simp only [Complex.sub_im, hm] at this
    exact ⟨⟨by rw [hqre]; linarith, by rw [hqre]; linarith⟩, by linarith, by linarith⟩
  have hgq : g q = h₁ a₁ := by
    show g q = e.symm (T q)
    rw [← hTg q hqo.1.2.le (hs₀' (hBmem a₁ (openUnitSquare_subset ha₁o))).1, e.left_inv]
    exact (hsel q ⟨openUnitSquare_subset hqo,
      Metric.mem_ball.2 (hqd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩).1
  have hseg₁ : segment ℝ squareCentre q ⊆
      openUnitSquare ∩ Metric.thickening δ (segment ℝ squareCentre m) := by
    refine (Convex.inter (interior_unitSquare ▸ isPiece_unitSquare.convex.interior)
      ((convex_segment squareCentre m).thickening δ)).segment_subset
      ⟨interior_unitSquare ▸ squareCentre_mem_interior,
        Metric.self_subset_thickening hδ _ (left_mem_segment ℝ _ _)⟩ ⟨hqo, ?_⟩
    exact Metric.mem_thickening_iff.2 ⟨m, right_mem_segment ℝ _ _,
      hqd.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
  obtain ⟨F₁, hF₁, hF₁c, hF₁fix, -⟩ := exists_isPlaneAut_segment
    (isOpen_openUnitSquare.inter Metric.isOpen_thickening) inter_subset_left hseg₁
  have hseg₂ : segment ℝ a₁ b₁ ⊆ openUnitSquare :=
    (interior_unitSquare ▸ isPiece_unitSquare.convex.interior).segment_subset ha₁o hb₁o
  obtain ⟨F₂, hF₂, hF₂a, -, -⟩ := exists_isPlaneAut_segment isOpen_openUnitSquare Subset.rfl hseg₂
  obtain ⟨φ₁, hφ₁, hφ₁in, hφ₁out⟩ := exists_discMove hd hF₁.isSquareMove hF₁.symm.isSquareMove
  obtain ⟨φ₂, hφ₂, hφ₂in, hφ₂out⟩ := exists_discMove hd₁ hF₂.isSquareMove hF₂.symm.isSquareMove
  refine ⟨φ₁.trans φ₂, hφ₁.trans hφ₂, fun x hx => ?_, ?_⟩
  · have h1 : φ₁ x = x := by
      by_cases hxo : x ∈ g '' openUnitSquare
      · obtain ⟨z, hz, rfl⟩ := hxo
        rw [hφ₁in z (openUnitSquare_subset hz), hF₁fix z fun hzO =>
          hδsub hzO.2 ⟨openUnitSquare_subset hz, hx⟩]
      · exact hφ₁out x hxo
    show φ₂ (φ₁ x) = x
    rw [h1, hφ₂out x]
    rintro ⟨w, hw, rfl⟩
    exact hh₁A w (openUnitSquare_subset hw) hx
  · show φ₂ (φ₁ (g squareCentre)) ∉ g '' unitSquare
    rw [hφ₁in _ (interior_subset squareCentre_mem_interior), hF₁c, hgq,
      hφ₂in _ (openUnitSquare_subset ha₁o), hF₂a]
    intro hmem
    obtain ⟨-, -, htgt, -, himp⟩ := hs₀' (hBmem b₁ (openUnitSquare_subset hb₁o))
    obtain ⟨v, ⟨hv, hvb⟩, hve⟩ := himp hmem
    rw [Metric.mem_ball, dist_eq_norm] at hvb
    have : T v = T (B b₁) := by
      rw [← hTg v hv.1.2 hvb, hve]
      exact e.right_inv htgt
    have h2 := congrArg Complex.re (hTinj this)
    rw [hBre] at h2
    norm_num [hb₁] at h2
    linarith [hv.1.2]

section Classes

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {M : Type*} [AddCommGroup M]
  [Module k M] {f : ColouredGraph C σ U → M}

/-- **Two graphs with one free segment have one value** under a function that is local off finitely
many points, if they agree outside a disc which holds only its centre of these points, and have one
value in it. -/
theorem IsLocalIn.eq_of_free (hf : IsLocalIn k Pᶜ f) (hP : P.Finite) (hd : IsEmbeddedDisc σ univ g)
    (hgP : g '' unitSquare ∩ P = {g squareCentre}) {G G' : ColouredGraph C σ U}
    (hag : G.AgreeOutside G'.toGraphData (g '' unitSquare))
    (hG : Disjoint (g '' segment ℝ squareCentre rightMiddle) G.support)
    (hG' : Disjoint (g '' segment ℝ squareCentre rightMiddle) G'.support) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData g unitSquare L c)
    (hv' : HasValue G'.toGraphData g unitSquare L c) : f G = f G' := by
  have hfreeP : Disjoint (g '' segment ℝ squareCentre rightMiddle) (P \ {g squareCentre}) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨hzP, hne⟩
    have hzS : z ∈ unitSquare :=
      isPiece_unitSquare.convex.segment_subset (interior_subset squareCentre_mem_interior)
        ⟨⟨by norm_num, le_rfl⟩, by norm_num, by norm_num⟩ hz
    exact hne (hgP.subset ⟨mem_image_of_mem g hzS, hzP⟩)
  obtain ⟨ψ, hψ, hfix, hout⟩ := exists_isSurfaceAut_exit hd
    ((isClosed_support G).union ((isClosed_support G').union hP.sdiff.isClosed))
    (hG.union_right (hG'.union_right hfreeP))
  have hsymm : ∀ x ∈ G.support ∪ (G'.support ∪ (P \ {g squareCentre})), ψ.symm x = x :=
    fun x hx => ψ.symm_apply_eq.2 (hfix x hx).symm
  have hd' : IsEmbeddedDisc σ Pᶜ (ψ.symm ∘ g) := by
    have := hψ.symm.disc hd
    refine ⟨this.isPLMap, this.injOn, fun z hz hzP => ?_, this.positive⟩
    have hp : g squareCentre ∈ P := (hgP.symm.subset rfl).2
    by_cases hne : ψ.symm (g z) = g squareCentre
    · exact hout ⟨z, hz, by rw [← hne, ψ.apply_symm_apply]⟩
    · have h1 := hfix _ (.inr (.inr ⟨hzP, hne⟩))
      rw [show (ψ.symm ∘ g) z = ψ.symm (g z) from rfl] at hzP
      rw [show (ψ.symm ∘ g) z = ψ.symm (g z) from rfl, ψ.apply_symm_apply] at h1
      exact hne (h1 ▸ hgP.subset ⟨⟨z, hz, rfl⟩, h1.symm ▸ hzP⟩ :)
  let G₁ : ColouredGraph C σ univ :=
    mapGraph hψ.symm (mapsTo_univ _ _) (G.ofSubset (subset_univ _))
  let G₁' : ColouredGraph C σ univ :=
    mapGraph hψ.symm (mapsTo_univ _ _) (G'.ofSubset (subset_univ _))
  have h₁ : G.AgreeOutside G₁.toGraphData ∅ :=
    agreeOutside_mapData_of_fix G (fun x hx => hsymm x (.inl hx)) ∅
  have h₁' : G'.AgreeOutside G₁'.toGraphData ∅ :=
    agreeOutside_mapData_of_fix G' (fun x hx => hsymm x (.inr (.inl hx))) ∅
  have key : ∀ {H : ColouredGraph C σ U} {H₁ : ColouredGraph C σ univ},
      H₁.AgreeOutside H.toGraphData ∅ →
      HasValue H₁.toGraphData (ψ.symm ∘ g) unitSquare L c →
      HasValue H.toGraphData (ψ.symm ∘ g) unitSquare L c := fun ha hv₁ =>
    hasValue_of_agreeOutside isClosed_empty ha hv₁ isPiece_unitSquare (disjoint_empty _)
  refine hf.eq_of_hasValue hd' (c := c)
    (key ⟨h₁.2, h₁.1⟩ (HasValue.mapData ψ.symm.injective hv))
    (key ⟨h₁'.2, h₁'.1⟩ (HasValue.mapData ψ.symm.injective hv')) ?_
  refine AgreeOutside.trans (agreeOutside_mono (empty_subset _) h₁)
    (AgreeOutside.trans ?_ (agreeOutside_mono (empty_subset _) ⟨h₁'.2, h₁'.1⟩))
  rw [image_comp]
  exact AgreeOutside.mapData hag

end Classes

end BordismPresentation.StringNets
