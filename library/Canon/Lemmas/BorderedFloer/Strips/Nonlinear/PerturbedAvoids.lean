/-
Late terms of a perturbation avoid the region of the basepoint.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.PerturbedInjective
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves

/-!
# Late terms of a perturbation avoid the region of the basepoint

A map to the surface that solves the equation of a curve inside, takes the boundary to the curves of
the diagram and has a point of the boundary in each component is nowhere constant over the regions,
so it is open there, and a connected set off the curves is either covered or missed.  The region of
the basepoint is the component of one point of its ray, which late terms miss.

## Main results

* `BorderedFloer.Strips.notMem_baseRegion_of_open`: maps open over the regions avoid it.
* `BorderedFloer.Strips.IsPerturbationFamily.eventually_ne_middle`: late terms miss that point.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace BorderedFloer.Strips

open EuclideanHalfSpace DiscBranchedCover BorderedRiemannSurface StripCover

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

variable (H) in
/-- The region of the basepoint is the region of the middle of its ray. -/
theorem baseRegion_subset :
    H.baseRegion ⊆ connectedComponentIn (H.alphaSet ∪ H.betaSet)ᶜ
      (H.endChart.symm ((1 / 2 : ℝ) : ℂ)) := by
  have hpre : IsPreconnected H.baseRay := by
    refine isPreconnected_Ioo.image _ (H.endChart.continuousOn_symm.comp
      Complex.continuous_ofReal.continuousOn fun r hr => ?_)
    rw [H.endChart_spec.2.2.1]
    simp [abs_lt, hr.2, show (-1 : ℝ) < r by linarith [hr.1]]
  have hsub : H.baseRay ⊆ (H.alphaSet ∪ H.betaSet)ᶜ := fun a ha h => by
    obtain ⟨hsrc, hα⟩ := DomainFiniteness.baseRay_subset H ha
    rcases h with h | h
    · exact hα h
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (H.circle_spec.1 j).2 hj hsrc
  have hray := hpre.subset_connectedComponentIn (x := H.endChart.symm ((1 / 2 : ℝ) : ℂ))
    ⟨1 / 2, by norm_num, rfl⟩ hsub
  refine iUnion₂_subset fun a ha => ?_
  rw [connectedComponentIn_eq (hray ha)]

/-- A map that solves the equation of a curve inside, takes the boundary to the curves and has a
point of the boundary in each component is open over the regions. -/
theorem range_mem_nhds_of_notMem [BorderedRiemannSurface X] {v : X → ℂ}
    {J : H.StructureFamily} {U : X → H.Surface}
    (hcont : Continuous U)
    (hhol : ∀ e ∈ atlas (EuclideanHalfSpace 2) X,
      CauchyTransform.IsSurfaceCurveOn J (U ∘ param e) (fun z => v (param e z))
        {z | 0 < z.im ∧ ofComplex z ∈ e.target})
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X, U q ∈ H.alphaSet ∪ H.betaSet)
    (hmeet : ∀ q : X, (connectedComponent q ∩ (𝓡∂ 2).boundary X).Nonempty)
    {q : X} (hq : U q ∉ H.alphaSet ∪ H.betaSet) : range U ∈ 𝓝 (U q) := by
  have : T2Space H.Surface := RiemannSurface.toT2Space
  set a := U q
  have htri : ∀ p, U p = a → (∀ᶠ r in 𝓝 p, U r = a) ∨
      (∀ᶠ r in 𝓝[≠] p, U r ≠ a) ∧ range U ∈ 𝓝 a := fun p hp => by
    have hpb : p ∉ (𝓡∂ 2).boundary X := fun h => hq (hp ▸ hbd p h)
    set e := chartAt (EuclideanHalfSpace 2) p
    have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ p
    have hpe : p ∈ e.source := mem_chart_source _ p
    have hz : coord e p ∈ {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} :=
      ⟨(coord_im_nonneg e p).lt_of_ne' fun h => hpb ((coord_im_eq_zero_iff he hpe).1 h),
        (coord_mem_half e hpe).2⟩
    have hback : ∀ᶠ r in 𝓝 p, param e (coord e r) = r ∧ (coord e r = coord e p → r = p) := by
      filter_upwards [e.open_source.mem_nhds hpe] with r hr
      exact ⟨param_coord e hr, fun h => by rw [← param_coord e hr, h, param_coord e hpe]⟩
    have hc : Tendsto (coord e) (𝓝 p) (𝓝 (coord e p)) :=
      (continuousOn_coord e).continuousAt (e.open_source.mem_nhds hpe)
    rcases CauchyTransform.surface_trichotomy (hhol e he) hz with h | ⟨h1, h2, -⟩
    · left
      filter_upwards [hc.eventually h, hback] with r hr hb
      simpa [Function.comp_apply, hb.1, param_coord e hpe, hp] using hr
    · refine .inr ⟨?_, mem_of_superset ?_ (?_ : (U ∘ param e) '' univ ⊆ range U)⟩
      · rw [eventually_nhdsWithin_iff] at h1 ⊢
        filter_upwards [hc.eventually h1, hback] with r hr hb hrp
        have := hr fun h => hrp (hb.2 h)
        simpa [Function.comp_apply, hb.1, param_coord e hpe, hp] using this
      · simpa [Function.comp_apply, param_coord e hpe, hp] using h2 univ univ_mem
      · rw [image_univ]
        exact range_comp_subset_range _ _
  -- the interior of the fibre is closed
  set K := interior {p | U p = a}
  have hK : IsClopen K := by
    refine ⟨closure_subset_iff_isClosed.1 fun p hp => ?_, isOpen_interior⟩
    have hpa : U p = a := closure_minimal interior_subset
      (isClosed_eq hcont continuous_const) hp
    rcases htri p hpa with h | ⟨h, -⟩
    · exact mem_interior_iff_mem_nhds.2 h
    · obtain ⟨N, hN, hNo, hpN⟩ := _root_.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h)
      obtain ⟨r, hrN, hrK⟩ := mem_closure_iff_nhds.1 hp N (hNo.mem_nhds hpN)
      rcases eq_or_ne r p with rfl | hrp
      · exact hrK
      · exact absurd (interior_subset hrK) (hN r hrN hrp)
  rcases htri q rfl with h | h
  · obtain ⟨r, hr, hrb⟩ := hmeet q
    have := hK.connectedComponent_subset (mem_interior_iff_mem_nhds.2 h) hr
    have hra : U r = a := (interior_subset this : r ∈ {p | U p = a})
    exact absurd (hbd r hrb) (hra ▸ hq)
  · exact h.2

/-- A map of a compact space that is open over the regions and misses the middle of the ray of
the basepoint avoids its region. -/
theorem notMem_baseRegion_of_open {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {U : Y → H.Surface} (hU : Continuous U)
    (hopen : ∀ p, U p ∉ H.alphaSet ∪ H.betaSet → range U ∈ 𝓝 (U p))
    (hne : ∀ q, U q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ)) (q : Y) : U q ∉ H.baseRegion := by
  intro hq
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hqW := baseRegion_subset H hq
  have hclosed : IsClosed (range U) := (isCompact_range hU).isClosed
  have hmid := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨_, hqW⟩)
  obtain ⟨a, -, ha, ha'⟩ := isPreconnected_connectedComponentIn (interior (range U)) (range U)ᶜ
    isOpen_interior hclosed.isOpen_compl
    (fun a ha => by
      by_cases h : a ∈ range U
      · obtain ⟨p, rfl⟩ := h
        exact .inl (mem_interior_iff_mem_nhds.2 (hopen p (connectedComponentIn_subset _ _ ha)))
      · exact .inr h)
    ⟨_, hqW, mem_interior_iff_mem_nhds.2 (hopen q (connectedComponentIn_subset _ _ hqW))⟩
    ⟨_, hmid, fun ⟨p, hp⟩ => hne p hp⟩
  exact ha' (interior_subset ha)

namespace IsPerturbationFamily

variable [BorderedRiemannSurface X] {v : X → ℂ} {ι κ : Type} [Fintype κ]
  {D : DeformationData v ι κ} {V : Set H.Surface}
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {u : X → H.Surface} {Pm Pp E : Set X}
  {E' : ℕ → Set X}
  {P : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {b : ℕ → D.Parameter} {U : ℕ → X → H.Surface}
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hU : IsPerturbationFamily H D V P₀ u Pm Pp E' P b U)
  (hR : IsEmbeddedReference H D x y ρs Pm Pp E u)
include hU hR

omit [Fintype κ] [BorderedRiemannSurface X] in
/-- Late terms miss the middle of the ray of the basepoint. -/
theorem eventually_ne_middle :
    ∀ᶠ n in atTop, ∀ q, U n q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := by
  have := hR.source.1
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hoff : ∀ q, u q ≠ H.endChart.symm ((1 / 2 : ℝ) : ℂ) := fun q h => by
    have hray : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay := ⟨1 / 2, by norm_num, rfl⟩
    have hn : H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∉ H.alphaSet ∪ H.betaSet := by
      obtain ⟨hsrc, hα⟩ := DomainFiniteness.baseRay_subset H hray
      rintro (h' | h')
      · exact hα h'
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h'
        exact disjoint_left.1 (H.circle_spec.1 j).2 hj hsrc
    exact hR.avoids q (h ▸ mem_iUnion₂.2 ⟨_, hray, mem_connectedComponentIn hn⟩)
  exact eventually_forall_of_compactSpace fun q => (hU.tendsto q).eventually_ne (hoff q)

omit [Fintype κ] [BorderedRiemannSurface X] in
/-- Along the boundary the maps meet only the curves. -/
theorem mem_curves_of_mem_boundary {n : ℕ} {q : X} (hq : q ∈ (𝓡∂ 2).boundary X) :
    U n q ∈ H.alphaSet ∪ H.betaSet := by
  by_cases hP : q ∈ Pm ∪ Pp
  · rw [hU.eq_of_puncture n hP]
    rcases hP with h | h
    · exact .inl (x.2.1 (hR.asymptotic.1.2 ▸ mem_image_of_mem u h)).1.1
    · exact .inl (y.2.1 (hR.asymptotic.2.2 ▸ mem_image_of_mem u h)).1.1
  by_cases hE : q ∈ E' n
  · exact .inl (.inl (.inl ((hU.eq_puncture_iff n q).2 hE)))
  rcases hU.boundary n q ⟨hq, fun h => h.elim hP hE⟩ with h | h
  exacts [.inl h.2, .inr h.2]

end IsPerturbationFamily

end BorderedFloer.Strips
