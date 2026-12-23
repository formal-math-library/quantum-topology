/-
Local degree of the surface projection of a weakly boundary monotone curve, and the domain it has.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.WeakCurve
import Canon.Lemmas.RiemannSurface.Similarity.SurfaceCurves

/-!
# The surface projection of a weakly boundary monotone curve

Off the curves of the diagram every point of a curve is interior and the surface projection is
not constant near it; so fibres there are finite, critical values are isolated, and at the other
values the number of preimages is locally constant.  Hence every curve has a domain, it is
non-negative, and it vanishes where the curve does not pass.

## Main results

* `BorderedFloer.IsWeakCurve.mem_curves_of_mem_boundary`: the boundary of the source goes to the
  curves of the diagram.
* `BorderedFloer.IsWeakCurve.local_cases`: constant, or isolated, open and regular nearby.
* `BorderedFloer.IsWeakCurve.finite_fibre`: finite fibres off the curves.
* `BorderedFloer.IsWeakCurve.exists_isDomain`: every curve has a domain.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer EuclideanHalfSpace

noncomputable section

namespace BorderedFloer.CurveLocalDegree

/-- A set every point of which has a neighbourhood without further points of it is countable in a
second countable space. -/
theorem countable_of_isolated {S : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    {B : Set S} (h : ∀ a ∈ B, ∀ᶠ b in 𝓝[≠] a, b ∉ B) : B.Countable := by
  choose! V hV ha hVB using fun a ha => (TopologicalSpace.isBasis_countableBasis S).mem_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (h a ha))
  refine MapsTo.countable_of_injOn (t := TopologicalSpace.countableBasis S) (f := V) hV ?_
    (TopologicalSpace.countable_countableBasis S)
  intro a ha' b hb hab
  by_contra hne
  exact hVB b hb (hab ▸ ha a ha') hne ha'

/-- A map of a compact space which is injective near and open at the points of a finite fibre has
as many preimages at all nearby values. -/
theorem eventually_ncard_fibre {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace S] [T2Space S] {f : X → S} (hf : Continuous f) {a : S}
    (hfin : (f ⁻¹' {a}).Finite)
    (hloc : ∀ r, f r = a → (∃ N ∈ 𝓝 r, InjOn f N) ∧ map f (𝓝 r) = 𝓝 a) :
    ∀ᶠ b in 𝓝 a, (f ⁻¹' {b}).Finite ∧ (f ⁻¹' {b}).ncard = (f ⁻¹' {a}).ncard := by
  obtain ⟨W, hW, hdisj⟩ := hfin.t2_separation
  choose N hN hinj using fun r : f ⁻¹' {a} => (hloc r r.2).1
  set T : f ⁻¹' {a} → Set X := fun r => W r ∩ interior (N r)
  have hT : ∀ r, IsOpen (T r) := fun r => (hW r).2.inter isOpen_interior
  have hrT : ∀ r : f ⁻¹' {a}, (r : X) ∈ T r := fun r =>
    ⟨(hW r).1, mem_interior_iff_mem_nhds.2 (hN r)⟩
  have hK : IsClosed (f '' (⋃ r, T r)ᶜ) :=
    ((isOpen_iUnion hT).isClosed_compl.isCompact.image hf).isClosed
  have haK : a ∉ f '' (⋃ r, T r)ᶜ := by
    rintro ⟨r, hr, hra⟩
    exact hr (mem_iUnion.2 ⟨⟨r, hra⟩, hrT _⟩)
  have : Finite (f ⁻¹' {a}) := hfin.to_subtype
  have himg : ∀ r : f ⁻¹' {a}, f '' T r ∈ 𝓝 a := fun r => by
    rw [← (hloc r r.2).2]
    exact image_mem_map ((hT r).mem_nhds (hrT r))
  filter_upwards [hK.isOpen_compl.mem_nhds haK, (iInter_mem.2 himg : (⋂ r, f '' T r) ∈ 𝓝 a)]
    with b hb hb'
  choose g hg hgb using fun r => mem_iInter.1 hb' r
  have hfib : f ⁻¹' {b} = range g := by
    refine subset_antisymm (fun x hx => ?_) (range_subset_iff.2 hgb)
    obtain ⟨r, hr⟩ := mem_iUnion.1 (not_not.1 fun hx' => hb ⟨x, hx', hx⟩)
    exact ⟨r, hinj r (interior_subset (hg r).2) (interior_subset hr.2)
      ((hgb r).trans (hx : f x = b).symm)⟩
  have hginj : Function.Injective g := fun r r' h => by
    by_contra hne
    exact disjoint_left.1 (hdisj r.2 r'.2 fun e => hne (Subtype.ext e)) (hg r).1
      (h ▸ (hg r').1)
  rw [hfib, ncard_range_of_injective hginj, Nat.card_coe_set_eq]
  exact ⟨finite_range g, rfl⟩

/-- A point of a surface is not isolated and has small punctured neighbourhoods that are
connected. -/
theorem exists_punctured_preconnected {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] (a : S)
    {N : Set S} (hN : N ∈ 𝓝[≠] a) :
    (𝓝[≠] a).NeBot ∧ ∃ P ∈ 𝓝[≠] a, IsPreconnected P ∧ P ⊆ N := by
  set φ := chartAt ℂ a
  have ha := mem_chart_source ℂ a
  have hlim : Tendsto φ.symm (𝓝[≠] (φ a)) (𝓝[≠] a) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h := φ.continuousAt_symm (φ.map_source ha)
      rw [ContinuousAt, φ.left_inv ha] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (φ.open_target.mem_nhds (φ.map_source ha)),
        self_mem_nhdsWithin] with z hz hne he
      exact hne (by rw [mem_singleton_iff, ← φ.right_inv hz, he])
  have hne : (𝓝[≠] (φ a)).NeBot := inferInstance
  refine ⟨hne.map _ |>.mono hlim, ?_⟩
  obtain ⟨O, hO, hON⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
  have hpre : φ.target ∩ φ.symm ⁻¹' O ∈ 𝓝 (φ a) :=
    inter_mem (φ.open_target.mem_nhds (φ.map_source ha))
      ((φ.continuousAt_symm (φ.map_source ha)).preimage_mem_nhds (by rwa [φ.left_inv ha]))
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨φ.symm '' (Metric.ball (φ a) ε \ {φ a}), ?_,
    (CauchyTransform.isPreconnected_ball_diff_center _ hε).image _
      (φ.continuousOn_symm.mono fun z hz => (hεO hz.1).1), ?_⟩
  · refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨φ.source ∩ φ ⁻¹' Metric.ball (φ a) ε,
      inter_mem (φ.open_source.mem_nhds ha)
        ((φ.continuousAt ha).preimage_mem_nhds (Metric.ball_mem_nhds _ hε)), ?_⟩
    rintro x ⟨⟨hx, hxb⟩, hxa⟩
    exact ⟨φ x, ⟨hxb, fun e => hxa (φ.injOn hx ha e)⟩, φ.left_inv hx⟩
  · rintro _ ⟨z, ⟨hz, hza⟩, rfl⟩
    refine hON ⟨(hεO hz).2, fun e => hza ?_⟩
    rw [mem_singleton_iff, ← φ.right_inv (hεO hz).1, mem_singleton_iff.1 e]

end BorderedFloer.CurveLocalDegree

namespace BorderedFloer.IsWeakCurve

open DiscBranchedCover CurveLocalDegree

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z} {V : Set H.Surface}
  {J : H.StructureFamily} {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {Pm Pp E : Set X} {u : X → H.Surface} {v : X → ℂ}

/-- The boundary of the source goes to the curves of the diagram, also at the punctures. -/
theorem mem_curves_of_mem_boundary (h : IsWeakCurve H J Pm Pp E u v) {q : X}
    (hq : q ∈ (𝓡∂ 2).boundary X) : u q ∈ H.alphaSet ∪ H.betaSet := by
  have := h.source.2
  by_contra hu
  have hfin : ((Pm ∪ Pp ∪ E) \ {q}).Finite := h.punctures.1.subset sdiff_subset
  obtain ⟨r, hr, e, -, x₀, h0, -, -, hmaps, hinj, hb, -⟩ := EastInfinity.exists_halfDisc hq
    (inter_mem (h.continuous.1.continuousAt.preimage_mem_nhds
        (((DomainFiniteness.isClosed_alphaSet H).union
          (DomainFiniteness.isClosed_betaSet H)).isOpen_compl.mem_nhds hu))
      (hfin.isClosed.isOpen_compl.mem_nhds fun h' => h'.2 rfl))
  have hD : ((r / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} := by
    refine ⟨?_, show (0 : ℝ) ≤ Complex.im ((r / 2 : ℝ) : ℂ) from (Complex.ofReal_im _).ge⟩
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  obtain ⟨h1, h2⟩ := hmaps hD
  refine h1 ((h.boundary _ ⟨(hb _ hD).2 (Complex.ofReal_im _), fun h' => h2 ⟨h', fun e => ?_⟩⟩).elim
    (fun h' => Or.inl h'.2) fun h' => Or.inr h'.2)
  have h4 := hinj hD ⟨Metric.mem_ball_self hr, le_refl (0 : ℝ)⟩
    ((mem_singleton_iff.1 e).trans h0.symm)
  exact (by positivity : r / 2 ≠ 0) (by exact_mod_cast h4)

/-- A point whose image is off the curves is interior. -/
theorem notMem_boundary (h : IsWeakCurve H J Pm Pp E u v) {q : X}
    (hq : u q ∉ H.alphaSet ∪ H.betaSet) : q ∉ (𝓡∂ 2).boundary X :=
  fun hb => hq (h.mem_curves_of_mem_boundary hb)

variable [CompactSpace X] [BorderedRiemannSurface X]

variable (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
include hJ

omit [CompactSpace X] in
/-- In a chart the surface projection is a curve into the surface. -/
theorem isSurfaceCurveOn_param (h : IsWeakCurve H J Pm Pp E u v)
    {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
    (he : e ∈ atlas (EuclideanHalfSpace 2) X) :
    CauchyTransform.IsSurfaceCurveOn J (u ∘ param e) (v ∘ param e)
      {z | 0 < z.im ∧ ofComplex z ∈ e.target} where
  path := hJ.1
  positive t ht a w hw := (hJ.2 t ht).1 a w hw
  isOpen := (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_preimage_target e)
  smooth := (h.holomorphic e he).1
  holomorphic := (h.holomorphic e he).2.1
  strip z hz := h.isStripMap.re_mem_Ioo fun hb => by
    have hz' : z ∈ half e := ⟨hz.1.le, hz.2⟩
    have h0 := (coord_im_eq_zero_iff he (param_mem_source e hz')).2 hb
    rw [coord_param e hz'] at h0
    exact hz.1.ne' h0
  equation z hz := (h.holomorphic e he).2.2 z hz

omit [CompactSpace X] in
/-- **Local behaviour inside**: the surface projection is constant near an interior point, or the
point is isolated in its fibre, the map is open there and is a local homeomorphism at the other
nearby points. -/
theorem local_cases (h : IsWeakCurve H J Pm Pp E u v) {q : X}
    (hq : q ∉ (𝓡∂ 2).boundary X) :
    (∀ᶠ r in 𝓝 q, u r = u q) ∨ (∀ᶠ r in 𝓝[≠] q, u r ≠ u q) ∧
      (∀ N ∈ 𝓝 q, u '' N ∈ 𝓝 (u q)) ∧
      ∀ᶠ r in 𝓝[≠] q, (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 (u r) := by
  set e := chartAt (EuclideanHalfSpace 2) q
  have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ _
  have hqe : q ∈ e.source := mem_chart_source _ _
  set s := {z : ℂ | 0 < z.im ∧ ofComplex z ∈ e.target} with hs
  set z₀ := coord e q with hz₀
  have hz₀s : z₀ ∈ s := ⟨lt_of_le_of_ne (coord_im_nonneg e q) fun h0 =>
    hq ((coord_im_eq_zero_iff he hqe).1 h0.symm), (coord_mem_half e hqe).2⟩
  have hcurve := h.isSurfaceCurveOn_param hJ he
  have hcoord : ∀ {r}, r ∈ e.source → ContinuousAt (coord e) r := fun hr =>
    (continuousOn_coord e).continuousAt (e.open_source.mem_nhds hr)
  have hmap : ∀ z ∈ s, map (param e) (𝓝 z) = 𝓝 (param e z) := by
    intro z hz
    have hzh : z ∈ half e := ⟨hz.1.le, hz.2⟩
    refine le_antisymm ((continuousOn_param e).continuousAt
      ((isOpen_preimage_target e).mem_nhds hz.2)) fun M hM => ?_
    have hr := param_mem_source e hzh
    have hpre : coord e ⁻¹' (param e ⁻¹' M) ∈ 𝓝 (param e z) :=
      (hcoord hr).preimage_mem_nhds (by rw [coord_param e hzh]; exact hM)
    filter_upwards [hpre, e.open_source.mem_nhds hr] with r hr1 hr2
    rw [← param_coord e hr2]
    exact hr1
  have hq0 : param e z₀ = q := param_coord e hqe
  have hto : Tendsto (coord e) (𝓝[≠] q) (𝓝[≠] z₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(hcoord hqe).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (e.open_source.mem_nhds hqe), self_mem_nhdsWithin]
      with r hr hne he'
    exact hne (by rw [mem_singleton_iff, ← param_coord e hr, he', hq0])
  have hnear : ∀ᶠ r in 𝓝 q, r ∈ e.source ∧ coord e r ∈ s :=
    (eventually_mem_set.2 (e.open_source.mem_nhds hqe)).and
      ((hcoord hqe).eventually (eventually_mem_set.2 (hcurve.isOpen.mem_nhds hz₀s)))
  rcases CauchyTransform.surface_trichotomy hcurve hz₀s with hc | ⟨h1, h2, h3⟩
  · refine Or.inl ?_
    filter_upwards [(hcoord hqe).eventually hc, hnear] with r hr hr'
    simpa [Function.comp_apply, param_coord e hr'.1, hq0] using hr
  refine Or.inr ⟨?_, fun N hN => ?_, ?_⟩
  · filter_upwards [hto.eventually h1, nhdsWithin_le_nhds hnear] with r hr hr'
    simpa [Function.comp_apply, param_coord e hr'.1, hq0] using hr
  · rw [← hq0, ← hmap z₀ hz₀s] at hN
    have h' := h2 (param e ⁻¹' N) hN
    rw [image_comp, Function.comp_apply, hq0] at h'
    exact mem_of_superset h' (image_mono (image_preimage_subset _ _))
  · filter_upwards [hto.eventually h3, nhdsWithin_le_nhds hnear] with r hr hr'
    obtain ⟨⟨N, hN, hinj⟩, hm⟩ := hr
    have hr0 := param_coord e hr'.1
    rw [← Filter.map_map, hmap _ hr'.2, Function.comp_apply, hr0] at hm
    refine ⟨⟨coord e ⁻¹' N ∩ e.source, inter_mem ((hcoord hr'.1).preimage_mem_nhds hN)
      (e.open_source.mem_nhds hr'.1), ?_⟩, hm⟩
    intro a ha b hb hab
    rw [← param_coord e ha.2, ← param_coord e hb.2] at hab ⊢
    rw [hinj ha.1 hb.1 hab]

omit [CompactSpace X] in
/-- Near a point over a point off the curves the surface projection is not constant. -/
theorem not_eventually_eq (h : IsWeakCurve H J Pm Pp E u v) {q : X}
    (hq : u q ∉ H.alphaSet ∪ H.betaSet) : ¬∀ᶠ r in 𝓝 q, u r = u q := by
  intro hc
  set a := u q
  set Ω := {r | ∀ᶠ r' in 𝓝 r, u r' = a} with hΩ
  have hopen : IsOpen Ω := isOpen_setOfPred_eventually_nhds
  have hclosed : IsClosed Ω := by
    refine isClosed_of_closure_subset fun r hr => ?_
    have hra : u r = a := by
      have hsub : closure Ω ⊆ u ⁻¹' {a} :=
        closure_minimal (fun p hp => hp.self_of_nhds) (isClosed_singleton.preimage h.continuous.1)
      exact hsub hr
    rcases h.local_cases hJ (h.notMem_boundary (hra ▸ hq)) with h1 | ⟨h1, -, -⟩
    · exact h1.mono fun p hp => hp.trans hra
    · obtain ⟨p, hp, hpΩ⟩ := mem_closure_iff_nhds.1 hr _ (eventually_nhdsWithin_iff.1 h1)
      by_cases hpr : p = r
      · exact hpr ▸ hpΩ
      · exact absurd (hpΩ.self_of_nhds.trans hra.symm) (hp hpr)
  obtain ⟨p, hpc, hpP⟩ := h.isStripMap.meets q
  have hp : p ∈ Ω := IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ hc hpc
  have h' : u p = a := hp.self_of_nhds
  exact h.notMem_boundary (h' ▸ hq) (h.punctures.2.1 (Or.inl (Or.inl hpP)))

/-- **Fibres off the curves are finite.** -/
theorem finite_fibre (h : IsWeakCurve H J Pm Pp E u v) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) : (u ⁻¹' {a}).Finite := by
  refine ((isClosed_singleton.preimage h.continuous.1).isCompact).finite
    (IsDiscrete.of_nhdsWithin fun r hr => ?_)
  have ha' : u r ∉ H.alphaSet ∪ H.betaSet := by rwa [show u r = a from hr]
  obtain ⟨h1, -⟩ := (h.local_cases hJ (h.notMem_boundary ha')).resolve_left
    (h.not_eventually_eq hJ ha')
  rw [le_pure_iff, mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨_, eventually_nhdsWithin_iff.1 h1,
    fun p hp => by_contra fun hne => hp.1 hne ((hp.2 : u p = a).trans (hr : u r = a).symm)⟩

/-- The values at which the surface projection is a local homeomorphism. -/
theorem eventually_regular_fibre (h : IsWeakCurve H J Pm Pp E u v) {a : H.Surface}
    (ha : a ∉ H.alphaSet ∪ H.betaSet) :
    ∀ᶠ b in 𝓝[≠] a, ∀ r, u r = b → (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 b := by
  have hr : ∀ r : u ⁻¹' {a}, ∃ O : Set X, IsOpen O ∧ (r : X) ∈ O ∧
      ∀ p ∈ O, p ≠ r → (∃ N ∈ 𝓝 p, InjOn u N) ∧ map u (𝓝 p) = 𝓝 (u p) := fun r => by
    have ha' : u r ∉ H.alphaSet ∪ H.betaSet := by rwa [show u r = a from r.2]
    obtain ⟨O, hO, hOo, hrO⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((h.local_cases hJ (h.notMem_boundary ha')).resolve_left
        (h.not_eventually_eq hJ ha')).2.2)
    exact ⟨O, hOo, hrO, hO⟩
  choose O hOo hrO hO using hr
  have haK : a ∉ u '' (⋃ r, O r)ᶜ := by
    rintro ⟨r, hr, hra⟩
    exact hr (mem_iUnion.2 ⟨⟨r, hra⟩, hrO _⟩)
  have hK : IsClosed (u '' (⋃ r, O r)ᶜ) :=
    ((isOpen_iUnion hOo).isClosed_compl.isCompact.image h.continuous.1).isClosed
  filter_upwards [nhdsWithin_le_nhds (hK.isOpen_compl.mem_nhds haK), self_mem_nhdsWithin]
    with b hb hba r hrb
  obtain ⟨r₀, hr₀⟩ := mem_iUnion.1 (not_not.1 fun hr => hb ⟨r, hr, hrb⟩)
  have hne : r ≠ r₀ := fun e => hba (by rw [mem_singleton_iff, ← hrb, e]; exact r₀.2)
  rw [← hrb]
  exact hO r₀ r hr₀ hne

/-- **Every curve has a domain**; it is non-negative, and zero at the points of every open
set of regions that the curve does not meet. -/
theorem exists_isDomain (h : IsWeakCurve H J Pm Pp E u v) :
    ∃ n : H.Surface → ℤ, H.IsDomain u n ∧ (∀ a, 0 ≤ n a) ∧
      ∀ a ∉ H.alphaSet ∪ H.betaSet, a ∉ range u → n a = 0 := by
  classical
  have : SecondCountableTopology H.Surface :=
    ChartedSpace.secondCountable_of_sigmaCompact ℂ H.Surface
  set C := H.alphaSet ∪ H.betaSet
  set reg := {b : H.Surface | b ∉ C ∧ ∀ r, u r = b → (∃ N ∈ 𝓝 r, InjOn u N) ∧ map u (𝓝 r) = 𝓝 b}
    with hreg
  set cnt : H.Surface → ℕ := fun b => (u ⁻¹' {b}).ncard
  have hcnt : ∀ b ∈ reg, ∀ᶠ b' in 𝓝 b, cnt b' = cnt b := fun b hb =>
    (eventually_ncard_fibre h.continuous.1 (h.finite_fibre hJ hb.1) hb.2).mono fun b' hb' => hb'.2
  have hCc : IsOpen Cᶜ := by
    refine IsClosed.isOpen_compl (self := ⟨?_⟩)
    rw [compl_union]
    refine (isOpen_compl_iff.2 ?_).inter (isOpen_compl_iff.2 ?_)
    · exact (isClosed_singleton.union (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed)).union
        (isClosed_iUnion_of_finite fun i =>
          (isCompact_range (H.arc_spec.1 i).1.continuous).isClosed)
    · exact isClosed_iUnion_of_finite fun j =>
        (isCompact_range (H.circle_spec.1 j).1.isEmbedding.continuous).isClosed
  have hpunct : ∀ a ∉ C, ∃ m, ∀ᶠ b in 𝓝[≠] a, b ∈ reg ∧ cnt b = m := by
    intro a ha
    have hev : ∀ᶠ b in 𝓝[≠] a, b ∈ reg :=
      ((eventually_mem_set.2 (nhdsWithin_le_nhds (hCc.mem_nhds ha))).and
        (h.eventually_regular_fibre hJ ha)).mono fun b hb => hb
    obtain ⟨hne, P, hP, hPc, hPreg⟩ := exists_punctured_preconnected a hev
    obtain ⟨b₀, hb₀⟩ := hne.nonempty_of_mem hP
    refine ⟨cnt b₀, mem_of_superset hP fun b hb => ⟨hPreg hb, ?_⟩⟩
    exact hPc.constant (fun c hc => (tendsto_nhds_of_eventually_eq
      (hcnt c (hPreg hc))).mono_left nhdsWithin_le_nhds) hb hb₀
  choose! m hm using hpunct
  refine ⟨fun a => if a ∈ C then 0 else (m a : ℤ), ⟨fun a ha b hb => ?_, ?_⟩,
    fun a => by dsimp only; split_ifs <;> simp, fun a ha hau => ?_⟩
  · have hb' : b ∉ C := connectedComponentIn_subset _ _ hb
    show (if b ∈ C then (0 : ℤ) else m b) = if a ∈ C then (0 : ℤ) else m a
    rw [if_neg hb', if_neg ha]
    refine congrArg Nat.cast (isPreconnected_connectedComponentIn.constant (f := m) (fun c hc => ?_)
      hb (mem_connectedComponentIn ha))
    have hc' : c ∉ C := connectedComponentIn_subset _ _ hc
    refine (tendsto_nhds_of_eventually_eq (?_ : ∀ᶠ c' in 𝓝 c, m c' = m c)).mono_left
      nhdsWithin_le_nhds
    obtain ⟨O, hO, hOo, hcO⟩ := eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hm c hc'))
    filter_upwards [hOo.mem_nhds hcO, hCc.mem_nhds hc'] with c' hc'O hc'C
    by_cases hcc : c' = c
    · rw [hcc]
    have hne := (exists_punctured_preconnected c' (univ_mem : univ ∈ 𝓝[≠] c')).1
    have h1 : ∀ᶠ d in 𝓝[≠] c', cnt d = m c :=
      nhdsWithin_le_nhds ((hOo.sdiff isClosed_singleton).eventually_mem ⟨hc'O, hcc⟩ |>.mono
        fun d hd => (hO d hd.1 hd.2).2)
    obtain ⟨d, hd1, hd2⟩ := (h1.and (hm c' hc'C)).exists
    exact hd2.2.symm.trans hd1
  · refine ⟨{a | a ∉ C ∧ a ∉ reg}, countable_of_isolated fun a ha => ?_, fun a ha => ?_⟩
    · exact (hm a ha.1).mono fun b hb hb' => hb'.2 hb.1
    · have haC : a ∉ C := fun h' => ha (Or.inl h')
      have hareg : a ∈ reg := by_contra fun h' => ha (Or.inr ⟨haC, h'⟩)
      have hne := (exists_punctured_preconnected a (univ_mem : univ ∈ 𝓝[≠] a)).1
      show (if a ∈ C then (0 : ℤ) else m a) = ((u ⁻¹' {a}).ncard : ℤ)
      rw [if_neg haC]
      obtain ⟨d, hd1, hd2⟩ :=
        (((hcnt a hareg).filter_mono nhdsWithin_le_nhds).and (hm a haC)).exists
      exact congrArg Nat.cast (hd2.2.symm.trans hd1)
  · have hev : ∀ᶠ b in 𝓝 a, cnt b = 0 := by
      have hcl : IsClosed (range u) := (isCompact_range h.continuous.1).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds hau] with b hb
      have he : u ⁻¹' {b} = ∅ := eq_empty_iff_forall_notMem.2 fun r hr => hb ⟨r, hr⟩
      simp only [cnt, he, ncard_empty]
    have hne := (exists_punctured_preconnected a (univ_mem : univ ∈ 𝓝[≠] a)).1
    show (if a ∈ C then (0 : ℤ) else m a) = 0
    rw [if_neg ha]
    obtain ⟨d, hd1, hd2⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and (hm a ha)).exists
    exact_mod_cast hd2.2.symm.trans hd1

end BorderedFloer.IsWeakCurve
