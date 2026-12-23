/-
The set of points of a ribbon graph in a bordism is compact.
-/
import Canon.Lemmas.CGP.GraphCollar
import Canon.Lemmas.RibbonGraph.NearFace

/-!
# A ribbon graph in a bordism is a compact set

The points of a ribbon graph in a bordism between decorated surfaces are the image of the part
of the drawing in the open cube together with the marked points of the two ends.  Near a face of
the cube the drawing consists of vertical segments, which the embedding carries to the segments
of the collar over the marked points, so the set of these points is compact.

## Main results

* `CGP.CobordismGraph.isCompact_support`: the set of points of a graph is compact.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB RibbonGraphB.Diagram QuantumGroup.UnrolledSl2 Set Filter Manifold

noncomputable section

namespace CGP

variable {r : ℕ}

/-- The closed segment at a face: for a product end at `a` over `p` and a small `η`, a compact
set which contains the images of the vertical segment over `a` of depth less than `η` and
consists of such images of depth at most `η` and of the marked point on the end. -/
private theorem exists_end_segment {F : ClosedOrientedManifold 2} {X : Type*} [TopologicalSpace X]
    {c : EuclideanHalfSpace 1 × F.carrier → X} (hc : Continuous c) {N : Set (ℝ × ℝ × ℝ)}
    {φ : ℝ × ℝ × ℝ → X} {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × WeightModuleB r × Bool}
    {p : MarkedPoint r F} (h : IsProductEnd c N φ top a p) :
    ∃ η₀ > (0 : ℝ), ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ L : Set X, IsCompact L ∧
      (∀ t ∈ Ioo (0 : ℝ) η, φ (a.1.1, a.1.2, level top - outward top * t) ∈ L) ∧
      ∀ x ∈ L, x = c (halfLineMk 0, p.pt) ∨ ∃ t ∈ Ioc (0 : ℝ) η, 
        x = φ (a.1.1, a.1.2, level top - outward top * t) := by
  obtain ⟨-, -, g, k, U, δ, -, haU, hδ, hk, hk01, hlim, hg, -, hq⟩ := h
  obtain ⟨η₀, hη₀, hcov⟩ := exists_eq_height_near_face (half_pos hδ)
    (hk.mono (Ioo_subset_Ioo_right (half_le_self hδ.le)))
    (fun u hu => hk01 u ⟨hu.1, hu.2.trans (half_lt_self hδ)⟩) top hlim
  refine ⟨η₀, hη₀.1, fun η hη => ?_⟩
  classical
  set d : ℝ → ℝ := fun u => outward top * (level top - Function.update k 0 (level top) u) with hd
  have hupd : ∀ u, 0 < u → d u = outward top * (level top - k u) := fun u hu => by
    simp [hd, Function.update_of_ne hu.ne']
  have hdc : ContinuousOn d (Icc 0 (δ / 2)) := by
    refine ((continuousOn_const.sub ?_).const_smul (outward top))
    intro u hu
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [ContinuousWithinAt, Function.update_self]
      intro V hV
      rw [mem_map, mem_nhdsWithin_iff_exists_mem_nhds_inter]
      obtain ⟨u', hu', hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
        (hlim hV : k ⁻¹' V ∈ 𝓝[>] (0 : ℝ))
      refine ⟨u', hu', fun v ⟨hv, hvI⟩ => ?_⟩
      rcases hvI.1.eq_or_lt with rfl | hv0
      · simpa using mem_of_mem_nhds hV
      · simpa [Function.update_of_ne hv0.ne'] using hsub ⟨hv, hv0⟩
    · refine (ContinuousAt.congr ((hk.continuousAt (Ioo_mem_nhds hu0
        (hu.2.trans_lt (half_lt_self hδ))))) ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hu0] with v hv
      exact (Function.update_of_ne hv.ne' _ _).symm
  refine ⟨(fun u => c (halfLineMk u, p.pt)) '' (Icc 0 (δ / 2) ∩ d ⁻¹' Iic η),
    (isCompact_Icc.of_isClosed_subset
      (hdc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left).image
      (hc.comp (continuous_halfLineMk.prodMk continuous_const)), fun t ht => ?_, ?_⟩
  · obtain ⟨u, hu, hku⟩ := hcov t ⟨ht.1, ht.2.trans_le hη.2⟩
    refine ⟨u, ⟨Ioo_subset_Icc_self hu, ?_⟩, ?_⟩
    · show d u ≤ η
      rw [hupd u hu.1, hku]
      have : outward top * (outward top * t) = t := by cases top <;> simp [outward]
      linarith [ht.2]
    · rw [← hku, (hq a.1 haU u ⟨hu.1, hu.2.trans (half_lt_self hδ)⟩).2, hg]
  · rintro _ ⟨u, ⟨hu, hdu⟩, rfl⟩
    rcases hu.1.eq_or_lt with rfl | hu0
    · exact Or.inl rfl
    have huδ : u ∈ Ioo (0 : ℝ) δ := ⟨hu0, hu.2.trans_lt (half_lt_self hδ)⟩
    have h01 := hk01 u huδ
    refine Or.inr ⟨outward top * (level top - k u), ⟨?_, hupd u hu0 ▸ hdu⟩, ?_⟩
    · cases top <;> simp [outward, level] <;> linarith [h01.1, h01.2]
    · have : level top - outward top * (outward top * (level top - k u)) = k u := by
        cases top <;> simp [outward, level]
      rw [this, (hq a.1 haU u huδ).2, hg]

namespace CobordismGraph

variable [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}

/-- The set of points of a ribbon graph in a bordism is compact. -/
theorem isCompact_support (T : CobordismGraph (S := S) (S' := S') W) : IsCompact T.support := by
  have hmarks : IsCompact (W.inEnd '' (MarkedPoint.pt '' S.marks) ∪
      W.outEnd '' (MarkedPoint.pt '' S'.marks)) :=
    (((S.finite_marks.image _).image _).union ((S'.finite_marks.image _).image _)).isCompact
  by_cases h : T.nhd.Nonempty
  swap
  · have : T.support = W.inEnd '' (MarkedPoint.pt '' S.marks) ∪
        W.outEnd '' (MarkedPoint.pt '' S'.marks) := by
      rw [CobordismGraph.support, iUnion_eq_empty.2 fun h' => absurd h' h, empty_union]
    rwa [this]
  -- the segments at the two faces
  have htop : ∀ a ∈ T.top.pts, ∃ x ∈ W.outEnd '' (MarkedPoint.pt '' S'.marks), ∃ η₀ > (0 : ℝ),
      ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ L, IsCompact L ∧
        (∀ t ∈ Ioo (0 : ℝ) η, T.chart h (a.1.1, a.1.2, level true - outward true * t) ∈ L) ∧
        ∀ y ∈ L, y = x ∨ ∃ t ∈ Ioc (0 : ℝ) η, 
          y = T.chart h (a.1.1, a.1.2, level true - outward true * t) := by
    intro a ha
    obtain ⟨p, hp, _, hend⟩ := T.top_end a ha
    obtain ⟨η₀, hη₀, hL⟩ := exists_end_segment W.isLocalDiffeomorph_outCollar.contMDiff.continuous
      hend
    exact ⟨W.outEnd p.pt, ⟨p.pt, ⟨p, hp, rfl⟩, rfl⟩, η₀, hη₀, hL⟩
  have hbot : ∀ a ∈ T.bottom.pts, ∃ x ∈ W.inEnd '' (MarkedPoint.pt '' S.marks), ∃ η₀ > (0 : ℝ),
      ∀ η ∈ Ioc (0 : ℝ) η₀, ∃ L, IsCompact L ∧
        (∀ t ∈ Ioo (0 : ℝ) η, T.chart h (a.1.1, a.1.2, level false - outward false * t) ∈ L) ∧
        ∀ y ∈ L, y = x ∨ ∃ t ∈ Ioc (0 : ℝ) η, 
          y = T.chart h (a.1.1, a.1.2, level false - outward false * t) := by
    intro a ha
    obtain ⟨p, hp, _, hend⟩ := T.bottom_end a ha
    obtain ⟨η₀, hη₀, hL⟩ := exists_end_segment W.isLocalDiffeomorph_inCollar.contMDiff.continuous
      hend
    exact ⟨W.inEnd p.pt, ⟨p.pt, ⟨p, hp, rfl⟩, rfl⟩, η₀, hη₀, hL⟩
  choose! xT hxT ηT hηT hLT using htop
  choose! xB hxB ηB hηB hLB using hbot
  obtain ⟨η₁, hη₁, hvert₁, hplaque₁, hcov₁⟩ := T.diagram.exists_nearFace true
  obtain ⟨η₂, hη₂, hvert₂, hplaque₂, hcov₂⟩ := T.diagram.exists_nearFace false
  obtain ⟨η, hη, hle₁, hle₂, hleT, hleB⟩ : ∃ η > (0 : ℝ), η < η₁ ∧ η < η₂ ∧
      (∀ a ∈ T.top.pts, η ≤ ηT a) ∧ ∀ a ∈ T.bottom.pts, η ≤ ηB a := by
    have hlt : ∀ x : ℝ, 0 < x → ∀ᶠ η in 𝓝[>] (0 : ℝ), η < x := fun x hx =>
      nhdsWithin_le_nhds (Iio_mem_nhds hx)
    obtain ⟨η, ⟨h1, h2, h3, h4⟩, hpos⟩ := (((hlt _ hη₁.1).and ((hlt _ hη₂.1).and
      (((eventually_all_finite T.top.finite).2 fun a ha => hlt _ (hηT a ha)).and
        ((eventually_all_finite T.bottom.finite).2 fun a ha => hlt _ (hηB a ha))))).and
      self_mem_nhdsWithin).exists
    exact ⟨η, hpos, h1, h2, fun a ha => (h3 a ha).le, fun a ha => (h4 a ha).le⟩
  choose! LT hLTc hLT1 hLT2 using fun a ha => hLT a ha η ⟨hη, hleT a ha⟩
  choose! LB hLBc hLB1 hLB2 using fun a ha => hLB a ha η ⟨hη, hleB a ha⟩
  -- the middle
  set K : Set (ℝ × ℝ × ℝ) :=
    T.diagram.support ∩ {z | η ≤ depth true z ∧ η ≤ depth false z} with hK
  have hKc : IsCompact K := by
    refine IsCompact.inter_right ?_ ((isClosed_le continuous_const (continuous_depth true)).inter
      (isClosed_le continuous_const (continuous_depth false)))
    exact (isCompact_iUnion fun ρ => isCompact_Icc.image
      (T.diagram.strand_contDiff ρ).continuous).union (isCompact_iUnion fun c =>
      (isCompact_Icc.prod isCompact_Icc).image (T.diagram.plaque_contDiff c).continuous)
  have hKcube : K ⊆ T.diagram.support ∩ openCube := by
    rintro z ⟨hz, hz1, hz0⟩
    refine ⟨hz, ?_⟩
    rcases hz with hz | hz
    · obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hz
      refine T.diagram.strand_mem_openCube ρ s hs fun e he hse => ?_
      obtain ⟨top', a, -, -, -, hend⟩ := T.diagram.free_end (ρ, e) he
      have h1 : (T.diagram.strand ρ s).2.2 = level top' := by rw [hse, hend.1]
      rw [depth, h1] at hz1 hz0
      cases top' <;> simp [level, outward] at hz1 hz0 <;> linarith
    · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
      exact T.diagram.plaque_mem_openCube c q hq
  have hsupp : T.support = T.chart h '' K ∪ (⋃ a ∈ T.top.pts, LT a) ∪ (⋃ a ∈ T.bottom.pts, LB a) ∪
      (W.inEnd '' (MarkedPoint.pt '' S.marks) ∪ W.outEnd '' (MarkedPoint.pt '' S'.marks)) := by
    ext x
    constructor
    · rintro ((hx | hx) | hx)
      · obtain ⟨_, z, ⟨hz, hcube⟩, rfl⟩ := mem_iUnion.1 hx
        by_cases hd : η ≤ depth true z ∧ η ≤ depth false z
        · exact Or.inl (Or.inl (Or.inl ⟨z, ⟨hz, hd⟩, rfl⟩))
        rcases hz with hz | hz
        swap
        · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hz
          exact absurd ⟨hle₁.le.trans (hplaque₁ c q hq), hle₂.le.trans (hplaque₂ c q hq)⟩ hd
        obtain ⟨ρ, s, hs, rfl⟩ := mem_iUnion.1 hz
        rcases not_and_or.1 hd with hd | hd <;> rw [not_le] at hd
        · obtain ⟨a, ha, hx, hy, -⟩ := hvert₁ ρ s hs hcube (hd.trans hle₁)
          refine Or.inl (Or.inl (Or.inr (mem_biUnion ha ?_)))
          convert hLT1 a ha _ ⟨depth_pos true hcube, hd⟩ using 2
          exact Prod.ext hx (Prod.ext hy (by simp [depth, level, outward]))
        · obtain ⟨a, ha, hx, hy, -⟩ := hvert₂ ρ s hs hcube (hd.trans hle₂)
          refine Or.inl (Or.inr (mem_biUnion ha ?_))
          convert hLB1 a ha _ ⟨depth_pos false hcube, hd⟩ using 2
          exact Prod.ext hx (Prod.ext hy (by simp [depth, level, outward]))
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    · rintro (((⟨z, hz, rfl⟩ | hx) | hx) | (hx | hx))
      · exact Or.inl (Or.inl (mem_iUnion.2 ⟨h, z, hKcube hz, rfl⟩))
      · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
        rcases hLT2 a ha x hxa with rfl | ⟨t, ht, rfl⟩
        · exact Or.inr (hxT a ha)
        · obtain ⟨ρ, s, hs, hz⟩ := hcov₁ a ha t ⟨ht.1, ht.2.trans_lt hle₁⟩
          refine Or.inl (Or.inl (mem_iUnion.2 ⟨h, _, ⟨Or.inl (mem_iUnion.2
            ⟨ρ, s, Ioo_subset_Icc_self hs, rfl⟩), ?_⟩, congrArg (T.chart h) hz⟩))
          exact T.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => by
            cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
      · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.1 hx
        rcases hLB2 a ha x hxa with rfl | ⟨t, ht, rfl⟩
        · exact Or.inl (Or.inr (hxB a ha))
        · obtain ⟨ρ, s, hs, hz⟩ := hcov₂ a ha t ⟨ht.1, ht.2.trans_lt hle₂⟩
          refine Or.inl (Or.inl (mem_iUnion.2 ⟨h, _, ⟨Or.inl (mem_iUnion.2
            ⟨ρ, s, Ioo_subset_Icc_self hs, rfl⟩), ?_⟩, congrArg (T.chart h) hz⟩))
          exact T.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ he => by
            cases e <;> simp [level] at he <;> linarith [hs.1, hs.2]
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
  rw [hsupp]
  exact (((hKc.image_of_continuousOn ((T.contMDiffOn_chart h).continuousOn.mono
    (hKcube.trans T.support_subset_nhd))).union (T.top.finite.isCompact_biUnion hLTc)).union
      (T.bottom.finite.isCompact_biUnion hLBc)).union hmarks

end CobordismGraph

end CGP
