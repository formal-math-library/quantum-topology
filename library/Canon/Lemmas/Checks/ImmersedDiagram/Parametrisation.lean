/-
Every curve diagram is the image of immersed circles and intervals.
-/
import Canon.Lemmas.Checks.ImmersedDiagram.Arcs
import Canon.Lemmas.Checks.ImmersedDiagram.Curves
import Canon.Lemmas.MarkedSurface.ArcCurve.FromCurve

/-!
# Curve diagrams as immersed curves

Thurston (*A positive basis for surface skein algebras*, Definition 2.2) calls a curve diagram on a
marked surface `(S, M)` a compact one-dimensional manifold with boundary `X` with an immersion in
`S` that maps the boundary of `X`, and nothing else, to marked points, maps no interior point to the
boundary of `S`, and has only simple transverse crossings: `Checks.ImmersedDiagram.IsImmersed`.

`Checks.ImmersedDiagram.exists_isImmersed`: every set that is a curve diagram in the sense of
`MarkedSurface.IsCurveDiagram`, by local models, is the image of such an immersion.  The converse
is in `Canon.Lemmas.Checks.ImmersedDiagram.Image`.
-/

open Set Topology Filter MarkedSurface
open scoped Manifold

noncomputable section

namespace Checks.ImmersedDiagram

variable {S : Type*} [TopologicalSpace S] {M K : Set S}

/-- The map `φ` of circles and closed intervals is a curve diagram on the surface `S` with the
marked points `M`, in the sense of a map.  An immersion is a continuous map that is injective near
each point; that its image is locally flat is a theorem in dimension two. -/
structure IsImmersed [ChartedSpace (EuclideanHalfSpace 2) S] (M : Set S) {n m : ℕ}
    (φ : Curves n m → S) : Prop where
  /-- The map is continuous. -/
  continuous : Continuous φ
  /-- The ends of the intervals, and nothing else, go to marked points. -/
  mem_iff : ∀ x, φ x ∈ M ↔ x ∈ ends n m
  /-- Nothing else goes to the boundary of the surface. -/
  notMem_boundary : ∀ x ∉ ends n m, φ x ∉ (𝓡∂ 2).boundary S
  /-- The map is injective near each point. -/
  injOn_nhds : ∀ x, ∃ U ∈ 𝓝 x, InjOn φ U
  /-- A point outside `M` with two preimages has no third one, and there the two strands run along
  the axes of a chart. -/
  crossing : ∀ x ∉ ends n m, ∀ y, y ≠ x → φ y = φ x → (∀ z, φ z = φ x → z = x ∨ z = y) ∧
    ∃ e : OpenPartialHomeomorph S ℂ, φ x ∈ e.source ∧ e (φ x) = 0 ∧
      (∀ᶠ z in 𝓝 x, (e (φ z)).im = 0) ∧ ∀ᶠ z in 𝓝 y, (e (φ z)).re = 0
  /-- There are finitely many crossings. -/
  finite : {p | p ∉ M ∧ ∃ x y, x ≠ y ∧ φ x = p ∧ φ y = p}.Finite

variable [T2Space S] {ι : Type*} [Fintype ι]

/-- A marked point of the lifted diagram is a limit of points of it that are not marked. -/
theorem CrossCharts.mem_closure_lift_diff (C : CrossCharts M K ι) (hK : IsCurveDiagram M K)
    {z : S × ℝ} (hz : z ∈ C.lift ∩ Prod.fst ⁻¹' M) : z ∈ closure (C.lift \ Prod.fst ⁻¹' M) := by
  have hzK := C.fst_mem hz.1
  have hc : ¬ IsCrossing M K z.1 := fun h => h.2.1 hz.2
  have h1 : z.1 ∈ closure ((K \ M) ∩ {p | IsCrossing M K p}ᶜ) :=
    hK.finite_crossings.isClosed.isOpen_compl.closure_inter ⟨hK.mem_closure_diff ⟨hzK, hz.2⟩, hc⟩
  have h2 : z = (z.1, C.level z.1) := Prod.ext rfl ((C.mem_lift_iff hzK hc (s := z.2)).1 hz.1)
  rw [h2]
  refine closure_mono ?_ ((continuousAt_id.prodMk (C.continuousAt_level hc)).continuousWithinAt
    |>.mem_closure_image h1)
  rintro _ ⟨x, ⟨hx, hxc⟩, rfl⟩
  exact ⟨(C.mem_lift_iff hx.1 hxc).2 rfl, hx.2⟩

/-- A curve diagram with charts at its crossings is the image of an immersion of circles and closed
intervals whose strands run, in the charts, along the axes.  The two strands of a crossing run along
different axes. -/
theorem CrossCharts.exists_isImmersed [ChartedSpace (EuclideanHalfSpace 2) S]
    (C : CrossCharts M K ι) (hK : IsCurveDiagram M K) :
    ∃ (n m : ℕ) (φ : Curves n m → S), IsImmersed M φ ∧ range φ = K ∧
      (∀ x c, φ x ∈ (C.chart c).source → (∀ᶠ z in 𝓝 x, (C.chart c (φ z)).im = 0) ∨
        ∀ᶠ z in 𝓝 x, (C.chart c (φ z)).re = 0) ∧
      ∀ x ∉ ends n m, ∀ y, y ≠ x → φ y = φ x → ∃ c, φ x ∈ (C.chart c).source ∧
        C.chart c (φ x) = 0 ∧ ((∀ᶠ z in 𝓝 x, (C.chart c (φ z)).im = 0) ∧
          (∀ᶠ z in 𝓝 y, (C.chart c (φ z)).re = 0) ∨ (∀ᶠ z in 𝓝 x, (C.chart c (φ z)).re = 0) ∧
            ∀ᶠ z in 𝓝 y, (C.chart c (φ z)).im = 0) := by
  obtain ⟨F, hF, hemb, hcov⟩ := C.exists_finite_cover hK
  have hfin : (C.lift ∩ Prod.fst ⁻¹' M).Finite := by
    refine (hK.finite_marked.image fun x => (x, C.level x)).subset fun z hz => ?_
    have hzK := C.fst_mem hz.1
    exact ⟨z.1, ⟨hzK, hz.2⟩, Prod.ext rfl
      ((C.mem_lift_iff hzK (fun h => h.2.1 hz.2) (s := z.2)).1 hz.1).symm⟩
  obtain ⟨n, m, Φ, hΦ, hΦK, hΦM, hΦi⟩ := exists_curves (C.isCompact_lift hK.isCompact) hfin
    (fun z hz => C.mem_closure_lift_diff hK hz) hF hemb hcov
  let φ : Curves n m → S := fun x => (Φ x).1
  have hφ : Continuous φ := continuous_fst.comp hΦ
  have hmem : ∀ x, Φ x ∈ C.lift := fun x => hΦK ▸ mem_range_self x
  have hφK : ∀ x, φ x ∈ K := fun x => C.fst_mem (hmem x)
  have hsrc : ∀ {x c}, φ x ∈ (C.chart c).source → x ∉ ends n m := fun hx h =>
    C.notMem _ _ hx (hφK _) ((hΦM _).2 h)
  have hsame : ∀ {x y}, x ∉ ends n m → φ x = φ y → (Φ x).2 = (Φ y).2 → x = y :=
    fun hx h1 h2 => (hΦi _ _ (Prod.ext h1 h2)).resolve_right fun h => hx h.1
  have hlevel : ∀ x, ¬ IsCrossing M K (φ x) → (Φ x).2 = C.level (φ x) := fun x hx =>
    (C.mem_lift_iff (hφK x) hx (s := (Φ x).2)).1 (hmem x)
  have htwo : ∀ x, (Φ x).2 = 0 ∨ (Φ x).2 = C.height (φ x) := fun x =>
    (hmem x).imp And.right And.right
  -- the strands of a crossing
  have hor : ∀ {x c}, φ x ∈ (C.chart c).source → (Φ x).2 = 0 →
      ∀ᶠ z in 𝓝 x, φ z ∈ (C.chart c).source ∧ (C.chart c (φ z)).im = 0 ∧ (Φ z).2 = 0 :=
    fun {x c} hx h0 => by
      have h1 : (Φ x).2 < C.height (φ x) := h0 ▸ C.height_pos hx
      filter_upwards [hφ.continuousAt ((C.chart c).open_source.mem_nhds hx), (isOpen_lt
        (continuous_snd.comp hΦ) (C.continuous_height.comp hφ)).mem_nhds h1] with z hz hlt
      exact ⟨hz, (C.mem_lift_and_lt_iff hz).1 ⟨hmem z, hlt⟩⟩
  have ver : ∀ {x c}, φ x ∈ (C.chart c).source → (Φ x).2 = C.height (φ x) →
      ∀ᶠ z in 𝓝 x, φ z ∈ (C.chart c).source ∧ (C.chart c (φ z)).re = 0 ∧
        (Φ z).2 = C.height (φ z) :=
    fun {x c} hx h0 => by
      have h1 : 0 < (Φ x).2 := h0 ▸ C.height_pos hx
      filter_upwards [hφ.continuousAt ((C.chart c).open_source.mem_nhds hx),
        (isOpen_lt continuous_const (continuous_snd.comp hΦ)).mem_nhds h1] with z hz hlt
      exact ⟨hz, (C.mem_lift_and_pos_iff hz).1 ⟨hmem z, hlt⟩⟩
  have hcross : ∀ {x y}, x ∉ ends n m → y ≠ x → φ y = φ x → IsCrossing M K (φ x) :=
    fun {x y} hx hyx h => by
      by_contra hc
      exact hyx (hsame hx h.symm (by rw [hlevel x hc, hlevel y (h ▸ hc), h])).symm
  have hne : ∀ {x y}, x ∉ ends n m → y ≠ x → φ y = φ x → (Φ y).2 ≠ (Φ x).2 :=
    fun hx hyx h h1 => hyx (hsame hx h.symm h1.symm).symm
  have hstrands : ∀ x ∉ ends n m, ∀ y, y ≠ x → φ y = φ x → ∃ c, φ x ∈ (C.chart c).source ∧
      C.chart c (φ x) = 0 ∧ ((∀ᶠ z in 𝓝 x, (C.chart c (φ z)).im = 0) ∧
        (∀ᶠ z in 𝓝 y, (C.chart c (φ z)).re = 0) ∨ (∀ᶠ z in 𝓝 x, (C.chart c (φ z)).re = 0) ∧
          ∀ᶠ z in 𝓝 y, (C.chart c (φ z)).im = 0) := fun x hx y hyx h => by
    obtain ⟨c, hxc, h0⟩ := (C.isCrossing_iff _).1 (hcross hx hyx h)
    have hyc : φ y ∈ (C.chart c).source := h ▸ hxc
    refine ⟨c, hxc, h0, ?_⟩
    rcases htwo x with hx0 | hx0
    · have hy0 : (Φ y).2 = C.height (φ y) :=
        (htwo y).resolve_left fun h1 => hne hx hyx h (h1.trans hx0.symm)
      exact Or.inl ⟨(hor hxc hx0).mono fun z hz => hz.2.1, (ver hyc hy0).mono fun z hz => hz.2.1⟩
    · have hy0 : (Φ y).2 = 0 :=
        (htwo y).resolve_right fun h1 => hne hx hyx h (by rw [h1, hx0, h])
      exact Or.inr ⟨(ver hxc hx0).mono fun z hz => hz.2.1, (hor hyc hy0).mono fun z hz => hz.2.1⟩
  refine ⟨n, m, φ, ⟨hφ, hΦM, fun x hx => ?_, fun x => ?_, fun x hx y hyx h => ?_, ?_⟩, ?_,
    fun x c hxc => ?_, hstrands⟩
  · rcases hK.unmarked _ (hφK x) (fun h => hx ((hΦM x).1 h)) with ⟨e, he, -⟩ | ⟨e, he, -⟩
    exacts [notMem_boundary_of_planarChart e he, notMem_boundary_of_planarChart e he]
  · by_cases hc : IsCrossing M K (φ x)
    · obtain ⟨c, hxc, -⟩ := (C.isCrossing_iff _).1 hc
      rcases htwo x with h | h
      · exact ⟨_, hor hxc h, fun y hy z hz h => hsame (hsrc hy.1) h (hy.2.2.trans hz.2.2.symm)⟩
      · exact ⟨_, ver hxc h, fun y hy z hz h => hsame (hsrc hy.1) h
          (hy.2.2.trans (h ▸ hz.2.2.symm))⟩
    · refine ⟨φ ⁻¹' {p | IsCrossing M K p}ᶜ ∩ (ends n m \ {x})ᶜ, inter_mem
        (hφ.continuousAt (hK.finite_crossings.isClosed.isOpen_compl.mem_nhds hc))
        (((finite_ends n m).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
        fun y hy z hz h => ?_⟩
      have h1 : Φ y = Φ z := Prod.ext h (by rw [hlevel y hy.1, hlevel z hz.1]; exact congrArg _ h)
      refine (hΦi y z h1).elim id fun h2 => ?_
      have h3 : ∀ {w}, w ∈ ends n m → w ∈ (ends n m \ {x})ᶜ → w = x := fun hw hw' => by
        by_contra h
        exact hw' ⟨hw, h⟩
      rw [h3 h2.1 hy.2, h3 h2.2 hz.2]
  · obtain ⟨c, hxc, h0, hxy⟩ := hstrands x hx y hyx h
    refine ⟨fun z hz => ?_, ?_⟩
    · have hzc : φ z ∈ (C.chart c).source := hz ▸ hxc
      have h1 : (Φ z).2 = (Φ x).2 ∨ (Φ z).2 = (Φ y).2 := by
        have h2 : (Φ z).2 = 0 ∨ (Φ z).2 = C.height (φ x) := by rw [← hz]; exact htwo z
        have h3 : (Φ y).2 = 0 ∨ (Φ y).2 = C.height (φ x) := by rw [← h]; exact htwo y
        rcases htwo x with h4 | h4
        · have h5 := h3.resolve_left fun h' => hne hx hyx h (h'.trans h4.symm)
          exact h2.imp (·.trans h4.symm) (·.trans h5.symm)
        · have h5 := h3.resolve_right fun h' => hne hx hyx h (h'.trans h4.symm)
          exact h2.symm.imp (·.trans h4.symm) (·.trans h5.symm)
      exact h1.imp (hsame (hsrc hzc) hz) (hsame (hsrc hzc) (hz.trans h.symm))
    · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨C.chart c, hxc, h0, h1, h2⟩
      · refine ⟨(C.chart c).transHomeomorph (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero), hxc,
          ?_, h1.mono fun z hz => ?_, h2.mono fun z hz => ?_⟩
        · show Complex.I * C.chart c (φ x) = 0
          rw [h0, mul_zero]
        · show (Complex.I * C.chart c (φ z)).im = 0
          simpa using hz
        · show (Complex.I * C.chart c (φ z)).re = 0
          simpa using hz
  · refine hK.finite_crossings.subset ?_
    rintro _ ⟨hp, x, y, hxy, rfl, hy⟩
    exact hcross (fun h => hp ((hΦM x).2 h)) hxy.symm hy
  · refine Subset.antisymm (range_subset_iff.2 hφK) fun p hp => ?_
    rcases C.mem_horizontal_or_vertical hp with h | h
    · obtain ⟨x, hx⟩ : (p, (0 : ℝ)) ∈ range Φ := hΦK ▸ Or.inl ⟨h, rfl⟩
      exact ⟨x, congrArg Prod.fst hx⟩
    · obtain ⟨x, hx⟩ : (p, C.height p) ∈ range Φ := hΦK ▸ Or.inr ⟨h, rfl⟩
      exact ⟨x, congrArg Prod.fst hx⟩
  · exact (htwo x).imp (fun h => (hor hxc h).mono fun z hz => hz.2.1)
      fun h => (ver hxc h).mono fun z hz => hz.2.1

/-- **Every curve diagram is the image of an immersion** of circles and closed intervals. -/
theorem exists_isImmersed [ChartedSpace (EuclideanHalfSpace 2) S] (hK : IsCurveDiagram M K) :
    ∃ (n m : ℕ) (φ : Curves n m → S), IsImmersed M φ ∧ range φ = K := by
  obtain ⟨k, C, -⟩ := exists_crossCharts hK (P := fun _ => True) fun p hp O hO hpO => by
    simpa using exists_crossChart hp.2.2 hO hpO
  obtain ⟨n, m, φ, h, hr, -, -⟩ := C.exists_isImmersed hK
  exact ⟨n, m, φ, h, hr⟩

end Checks.ImmersedDiagram
