/-
Charts of a pair of pants in which a given arc between two of its circles is straight.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.PantsArcs
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.TorusBraiding
import Canon.Lemmas.FurtherNotions.LegoGraph.TripodForm.Legs

/-!
# Charts with a straight arc

The symmetries of the standard pair of pants permute its three circles arbitrarily, and all arcs
between the lowest points of the two holes are alike.  So a pair of pants of a marking with an arc
between the points of two of its circles has a chart in which the arc is the straight one between
the holes.

## Main results

* `AdditionalLemmas.Lego.exists_isModelMap_circles`: the symmetries.
* `AdditionalLemmas.Lego.injOn_chart`: when the closed pair of pants is embedded.
* `AdditionalLemmas.Lego.exists_chart_longitude`: the chart with a straight arc.
-/

open scoped Manifold ContDiff Topology
open Set Metric Surface Surface.Planar BordismPresentation BordismPresentation.Markings
open BordismPresentation.GenusZero FurtherNotions.LegoGraph

noncomputable section

namespace AdditionalLemmas.Lego

/-- **The half twist** is a symmetry of the standard pair of pants. -/
theorem isModelMap_halfTwist : IsModelMap halfTwist 2 pantsHoles := by
  have hinj : Function.Injective halfTwist := halfTwistHomeo.injective
  obtain ⟨h0, h1, h2⟩ := image_halfTwist
  refine ⟨halfTwistHomeo.continuous.continuousOn, ⟨fun z hz => ?_, hinj.injOn, fun z hz => ?_⟩,
    ⟨fun z hz => halfTwist_mem_iff.2 hz, hinj.injOn, halfTwist_image_open.ge⟩,
    fun z _ => isOrientationPreservingAt_halfTwist z, fun C hC => ?_, ?_⟩
  · simp only [mem_pants_iff, mem_pantsCircles, exists_eq_or_imp, exists_eq_left] at hz ⊢
    rw [halfTwist_mem_iff]
    refine hz.imp_right fun hz => ?_
    rcases hz with hz | hz | hz
    exacts [.inl (h0.le ⟨z, hz, rfl⟩), .inr (.inr (h2.le ⟨z, hz, rfl⟩)),
      .inr (.inl (h1.le ⟨z, hz, rfl⟩))]
  · simp only [mem_pants_iff, mem_pantsCircles, exists_eq_or_imp, exists_eq_left] at hz
    rcases hz with hz | hz | hz | hz
    · exact image_mono (openHoledDisc_subset 2 _) (halfTwist_image_open.ge hz)
    · exact image_mono (circle_subset outer_mem_circles) (h0.ge hz)
    · exact image_mono (circle_subset right_mem_circles) (h1.ge hz)
    · exact image_mono (circle_subset left_mem_circles) (h2.ge hz)
  · rw [mem_pantsCircles] at hC ⊢
    rcases hC with rfl | rfl | rfl
    exacts [.inl h0, .inr (.inr h2), .inr (.inl h1)]
  · rw [PantsModel.vertices_eq]
    rintro z (rfl | rfl | rfl) <;>
      simp [halfTwist_leftPoint, halfTwist_rightPoint, halfTwist_outerPoint]

/-- **The symmetries of the standard pair of pants** permute its circles arbitrarily. -/
theorem exists_isModelMap_circles {C D : Set ℂ} (hC : C ∈ circles 2 pantsHoles)
    (hD : D ∈ circles 2 pantsHoles) (h : C ≠ D) : ∃ ρ : ℂ → ℂ, IsModelMap ρ 2 pantsHoles ∧
      ρ '' holeCircle 1 = C ∧ ρ '' holeCircle (-1) = D := by
  obtain ⟨ρ, hc, hb, hbo, ho, h0, h1, h2, v0, v1, v2, -⟩ := exists_pantsRotation
  have hρ : IsModelMap ρ 2 pantsHoles := by
    refine ⟨hc, hb, hbo, ho, fun C hC => ?_, ?_⟩
    · rw [mem_pantsCircles] at hC ⊢
      rcases hC with rfl | rfl | rfl
      exacts [.inr (.inr h0), .inl h2, .inr (.inl h1)]
    · rw [PantsModel.vertices_eq]
      rintro z (rfl | rfl | rfl) <;> simp [v0, v1, v2]
  obtain ⟨t0, t1, t2⟩ := image_halfTwist
  have hH := isModelMap_halfTwist
  have hid : IsModelMap id 2 pantsHoles :=
    isModelMap_of_forall_notMem (k := Homeomorph.refl ℂ) fun _ _ => rfl
  simp only [holeCircle]
  rw [mem_pantsCircles] at hC hD
  rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl <;> try exact absurd rfl h
  · exact ⟨ρ ∘ halfTwist, hρ.comp hH, by simp only [image_comp, *], by simp only [image_comp, *]⟩
  · exact ⟨ρ ∘ ρ, hρ.comp hρ, by simp only [image_comp, *], by simp only [image_comp, *]⟩
  · exact ⟨ρ, hρ, h1, h2⟩
  · exact ⟨halfTwist, hH, t1, t2⟩
  · exact ⟨ρ ∘ ρ ∘ halfTwist, hρ.comp (hρ.comp hH), by simp only [image_comp, *],
      by simp only [image_comp, *]⟩
  · exact ⟨id, hid, image_id _, image_id _⟩

/-- An arc of the plane between points of the pair of pants, with inner points else. -/
theorem isPantsArc_of_isArc {A : Set ℂ} {p q : ℂ} (h : Jordan.IsArc A p q)
    (hi : A \ {p, q} ⊆ openHoledDisc 2 pantsHoles) : IsPantsArc A p q := by
  obtain ⟨γ, hγ, hγi, rfl, rfl, rfl⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine ⟨(Icc 0 1).domRestrict γ, ((continuousOn_iff_continuous_domRestrict.1 hγ).isClosedEmbedding
    (injOn_iff_injective.1 hγi)).isEmbedding, range_domRestrict _ _, rfl, rfl, fun t ht0 ht1 =>
      hi ⟨mem_image_of_mem γ t.2, ?_⟩⟩
  rintro (e | e)
  exacts [ht0 (Subtype.ext (hγi t.2 h0 e)), ht1 (Subtype.ext (hγi t.2 h1 e))]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M : Marking X} {P Q c c' A : Set S} {p p' : S}

/-- The chart of a pair of pants is injective if its three circles have different images. -/
theorem injOn_chart (hP : IsPants M P)
    (h : Function.Injective fun k => sideCurve ((⟨P, hP⟩, k) : Side M)) :
    InjOn hP.chart (holedDisc 2 pantsHoles) := by
  have hχ := hP.isPieceChart_chart
  have hout : ∀ k, Disjoint (sideCurve ((⟨P, hP⟩, k) : Side M)) P := fun k =>
    (disjoint_sideCurve_region _).mono_right (subset_region hP)
  have hmem : ∀ z ∈ openHoledDisc 2 pantsHoles, hP.chart z ∈ P := fun z hz =>
    hP.image_chart.le (mem_image_of_mem _ hz)
  intro x hx y hy e
  by_cases hx' : x ∈ openHoledDisc 2 pantsHoles <;> by_cases hy' : y ∈ openHoledDisc 2 pantsHoles
  · exact hχ.2.1 hx' hy' e
  · obtain ⟨k, v, hv, rfl⟩ := exists_side_of_notMem_openPants hy hy'
    exact absurd (hmem x hx') (disjoint_left.1 (hout k) (e ▸ mem_image_of_mem _ hv))
  · obtain ⟨k, v, hv, rfl⟩ := exists_side_of_notMem_openPants hx hx'
    exact absurd (hmem y hy') (disjoint_left.1 (hout k) (e ▸ mem_image_of_mem _ hv))
  · obtain ⟨k, v, hv, rfl⟩ := exists_side_of_notMem_openPants hx hx'
    obtain ⟨l, u, hu, rfl⟩ := exists_side_of_notMem_openPants hy hy'
    have hk : sideMap ((⟨P, hP⟩, k) : Side M) v ∈ sideCurve ((⟨P, hP⟩, k) : Side M) :=
      mem_image_of_mem _ hv
    have e' : sideMap ((⟨P, hP⟩, k) : Side M) v = sideMap ((⟨P, hP⟩, l) : Side M) u := e
    have hl : sideMap ((⟨P, hP⟩, k) : Side M) v ∈ sideCurve ((⟨P, hP⟩, l) : Side M) :=
      e' ▸ mem_image_of_mem _ hu
    obtain rfl : k = l := h (by
      show sideCurve _ = sideCurve _
      rcases sideCurve_mem ((⟨P, hP⟩, k) : Side M) with hc | ⟨y, -, hc⟩
      · exact (sideCurve_eq_of_mem hc hl hk).symm
      · rcases sideCurve_mem ((⟨P, hP⟩, l) : Side M) with hd | ⟨z, -, hd⟩
        · exact sideCurve_eq_of_mem hd hk hl
        · rw [hc] at hk ⊢
          rw [hd] at hl ⊢
          rw [connectedComponentIn_eq hk, connectedComponentIn_eq hl])
    exact (hχ.2.2.2.2.1 _ (image_sideModel_mem_circles k)).1 (mem_image_of_mem _ hv)
      (mem_image_of_mem _ hu) e

/-- **A pair of pants with an arc**: if its circles lie once each over the curves `c` and `c'`,
which the arc joins, then a chart has its right hole over `c`, its left one over `c'` and the arc as
the straight one between them. -/
theorem exists_chart_longitude (hP : IsPants M P) (hQ : IsPants M Q) (hPQ : P ≠ Q)
    (hc : c ∈ M.curves) (hc' : c' ∈ M.curves) (hd : Disjoint c c')
    (hA : Jordan.IsArc A p' p) (hAP : A \ {p', p} ⊆ P) (hp : p ∈ M.points) (hpc : p ∈ c)
    (hp' : p' ∈ M.points) (hpc' : p' ∈ c') (hpQ : p ∈ closure Q) (hpQ' : p' ∈ closure Q) :
    ∃ ψ, IsPieceChart X M.curves (M.points ∪ X.markedPoints) 2 pantsHoles ψ ∧
      ψ '' openHoledDisc 2 pantsHoles = P ∧ ψ '' holeCircle 1 = c ∧ ψ '' holeCircle (-1) = c' ∧
        ψ '' longitude = A := by
  have := X.t2Space
  have hside : ∀ {R : Set S} (hR : IsPants M R) {d : Set S}, d ∈ M.curves → ∀ {x}, x ∈ d →
      x ∈ closure R → ∃ k, sideCurve ((⟨R, hR⟩, k) : Side M) = d :=
        fun {R} hR {d} hd {x} hx hxR => by
    obtain ⟨k, hk⟩ := exists_sideCurve_of_mem_closure hR hxR fun h =>
      (mem_region.1 (subset_region hR h)).2 d hd hx
    exact ⟨k, sideCurve_eq_of_mem hd hk hx⟩
  have huniq : ∀ {d : Set S}, d ∈ M.curves → ∀ {x}, x ∈ d → x ∈ closure Q → ∀ k l,
      sideCurve ((⟨P, hP⟩, k) : Side M) = d → sideCurve ((⟨P, hP⟩, l) : Side M) = d → k = l := by
    intro d hd x hx hxQ k l hk hl
    by_contra hkl
    obtain ⟨m, hm⟩ := hside hQ hd hx hxQ
    have hop : AreOpposite d ((⟨P, hP⟩, k) : Side M) (⟨P, hP⟩, l) :=
      ⟨hd, hk, hl, fun e => hkl (Prod.ext_iff.1 e).2⟩
    rcases hop.eq_or_eq hm with e | e <;>
      exact hPQ (congrArg Subtype.val (Prod.ext_iff.1 e).1).symm
  have hcl : ∀ x ∈ closure (A \ {p', p}), x ∈ closure P := fun x hx => closure_mono hAP hx
  obtain ⟨k, hk⟩ := hside hP hc hpc (hcl p hA.right_mem_closure_diff)
  obtain ⟨l, hl⟩ := hside hP hc' hpc' (hcl p' hA.left_mem_closure_diff)
  have hkl : k ≠ l := fun e => disjoint_left.1 hd hpc (by rwa [← hl, ← e, hk])
  have hinj : InjOn hP.chart (holedDisc 2 pantsHoles) := by
    refine injOn_chart hP fun i j e => ?_
    beta_reduce at e
    have h1 := huniq hc hpc hpQ
    have h2 := huniq hc' hpc' hpQ'
    by_cases hik : i = k
    · exact h1 i j (hik ▸ hk) (e ▸ hik ▸ hk)
    by_cases hil : i = l
    · exact h2 i j (hil ▸ hl) (e ▸ hil ▸ hl)
    have hjk : j ≠ k := fun h => hik (h1 i k (by rw [e, h, hk]) hk)
    have hjl : j ≠ l := fun h => hil (h2 i l (by rw [e, h, hl]) hl)
    omega
  -- the holes over the curves
  have hkc : hP.chart '' (sideModel k '' sphere 0 1) = c := (image_image _ _ _).trans hk
  have hlc' : hP.chart '' (sideModel l '' sphere 0 1) = c' := (image_image _ _ _).trans hl
  obtain ⟨ρ, hρ, hρr, hρl⟩ := exists_isModelMap_circles (image_sideModel_mem_circles k)
    (image_sideModel_mem_circles l) fun e => disjoint_left.1 hd hpc (by rwa [← hlc', ← e, hkc])
  obtain ⟨hψ, hψP⟩ := hρ.isPieceChart hP.isPieceChart_chart
  set ψ := hP.chart ∘ ρ with hψdef
  have hψr : ψ '' holeCircle 1 = c := by rw [image_comp, hρr, hkc]
  have hψl : ψ '' holeCircle (-1) = c' := by rw [image_comp, hρl, hlc']
  have hψi : InjOn ψ (holedDisc 2 pantsHoles) := hinj.comp hρ.bijOn.injOn hρ.bijOn.mapsTo
  have hpr : p = ψ rightPoint := FurtherTheory.DistinguishedCircle.eq_vertex_of_mem hψ
    right_mem_circles (by simp [PantsModel.vertices_eq]) (by simp [rightPoint]) (.inl hp)
    (hψr.ge hpc)
  have hlc : leftPoint ∈ sphere (-1 : ℂ) (1 / 2) := by
    rw [mem_sphere_iff_norm, show leftPoint - -1 = -(Complex.I / 2) by rw [leftPoint]; ring]
    simp
  have hpl : p' = ψ leftPoint := FurtherTheory.DistinguishedCircle.eq_vertex_of_mem hψ
    left_mem_circles (by simp [PantsModel.vertices_eq]) hlc (.inl hp')
    (hψl.ge hpc')
  -- the arc read in the chart
  set g := Function.invFunOn ψ (holedDisc 2 pantsHoles)
  have hg : ∀ z ∈ holedDisc 2 pantsHoles, g (ψ z) = z := hψi.leftInvOn_invFunOn
  have hl' : leftPoint ∈ holedDisc 2 pantsHoles := circle_subset left_mem_circles hlc
  have hr' : rightPoint ∈ holedDisc 2 pantsHoles :=
    circle_subset right_mem_circles (by simp [rightPoint])
  have hAψ : A \ {p', p} ⊆ ψ '' openHoledDisc 2 pantsHoles :=
    hAP.trans (hψP.trans hP.image_chart).ge
  have hAK : A ⊆ ψ '' holedDisc 2 pantsHoles := fun x hx => by
    by_cases h : x ∈ ({p', p} : Set S)
    · rcases h with rfl | rfl
      exacts [⟨_, hl', hpl.symm⟩, ⟨_, hr', hpr.symm⟩]
    · exact image_mono (openHoledDisc_subset 2 _) (hAψ ⟨hx, h⟩)
  have hB : Jordan.IsArc (g '' A) (g p') (g p) :=
    hA.image ((Jordan.continuousOn_invFunOn isCompact_closedPants hψ.1 hψi).mono hAK)
    ((Function.invFunOn_injOn_image ψ _).mono hAK)
  rw [hpl, hpr, hg _ hl', hg _ hr'] at hB
  obtain ⟨T, hT, hTA⟩ := exists_homeomorph_pantsArc (isPantsArc_of_isArc hB (by
    rintro _ ⟨⟨x, hx, rfl⟩, hne⟩
    obtain ⟨z, hz, rfl⟩ := hAψ ⟨hx, by
      rintro (rfl | rfl)
      exacts [hne (.inl (hpl ▸ hg _ hl')), hne (.inr (hpr ▸ hg _ hr'))]⟩
    rwa [hg z (openHoledDisc_subset 2 _ hz)]))
  obtain ⟨hψ', hψP'⟩ := (isModelMap_of_forall_notMem_open hT).isPieceChart hψ
  have hcirc : ∀ C ∈ circles 2 pantsHoles, (ψ ∘ T) '' C = ψ '' C := fun C hC =>
    image_congr fun z hz => congrArg ψ (hT z fun h =>
      apply_notMem_region hψ hC hz (subset_region hψ.2.2.1 (mem_image_of_mem ψ h)))
  refine ⟨ψ ∘ T, hψ', hψP'.trans (hψP.trans hP.image_chart), (hcirc _ right_mem_circles).trans hψr,
    (hcirc _ left_mem_circles).trans hψl, ?_⟩
  rw [image_comp, longitude, hTA, image_image]
  exact (image_congr fun x hx => Function.invFunOn_eq (hAK hx)).trans (image_id' _)

end AdditionalLemmas.Lego
