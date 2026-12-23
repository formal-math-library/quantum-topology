/-
Graphs of bordisms kept off closed sets and pulled back along gluing maps.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartGraph
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.Proofs.Local.ExtendedChart
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Graphs off a closed set and pulled back

The chart of a graph may be shrunk to avoid any closed set of inner points off the graph, and a
graph off a closed set comes, along a gluing map onto the complement of this set, from a graph
with the same drawing.

## Main results

* `SkeinStructure.GraphBasis.exists_chart_notMem`.
* `SkeinStructure.GraphBasis.figure_map_eq_part`.
* `SkeinStructure.GraphBasis.exists_pullback`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Function Filter

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- Two maps that agree about every boundary point of a collar agree on a collar band. -/
theorem exists_band_eq {F : ClosedOrientedManifold 2} {X : Type}
    {f g : EuclideanHalfSpace 1 × F.carrier → X}
    (h : ∀ y, f =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × F.carrier, q.1.1 0 < ε → f q = g q := by
  have h' : ∀ᶠ u in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set F.carrier),
      f (Manifold.halfLineMk u, y) = g (Manifold.halfLineMk u, y) := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    have hc : Continuous fun q : ℝ × F.carrier => (Manifold.halfLineMk q.1, q.2) :=
      (Manifold.continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd
    exact (hc.tendsto (0, y)).eventually (h y)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h'
  refine ⟨ε, hε, fun q hq => ?_⟩
  have hu : Manifold.halfLineCoord q.1 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (Manifold.halfLineCoord_nonneg _)]
    exact hq
  simpa [Manifold.halfLineMk_coord] using hball hu q.2 (mem_univ _)

/-- The inverse of an orientation-preserving embedding of an open set is one on its image. -/
theorem invFunOn_spec {M N M' N' : ClosedOrientedManifold 2} {V : BordismB M N}
    {W : BordismB M' N'} [Nonempty V.carrier] {ψ : V.carrier → W.carrier} {O : Set V.carrier}
    (hO : IsOpen O)
    (hl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ x) (hinj : InjOn ψ O)
    (hor : ∀ x ∈ O, V.orientation.PreservesAt W.orientation ψ x) {x : W.carrier}
    (hx : x ∈ ψ '' O) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (invFunOn ψ O) x ∧
      W.orientation.PreservesAt V.orientation (invFunOn ψ O) x := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hl' := Manifold.isLocalDiffeomorphAt_invFunOn hO hinj hy (hl _ hy)
  exact ⟨hl', Manifold.Orientation.PreservesAt.of_comp_right (hor _ hy)
    ((V.orientation.preservesAt_id _).congr_of_eventuallyEq
      (eventually_of_mem (hO.mem_nhds hy) fun z hz => (hinj.leftInvOn_invFunOn hz).symm))
    (hl'.mdifferentiableAt (by simp)) ((hl _ hy).mdifferentiableAt (by simp))⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface}

/-- **A chart that avoids a closed set.**  A graph off a closed set of inner points has the figure
of one whose chart takes no value there. -/
theorem exists_chart_notMem (T : CobordismGraph (S := S) (S' := S') W) {A : Set W.carrier}
    (hA : IsClosed A) (hint : ∀ x ∈ A, (𝓡∂ (2 + 1)).IsInteriorPoint x)
    (hd : Disjoint T.support A) :
    ∃ T' : CobordismGraph (S := S) (S' := S') W,
      T'.figure = T.figure ∧ ∀ h, ∀ p ∈ T'.nhd, T'.chart h p ∉ A := by
  by_cases hne : T.nhd.Nonempty
  swap
  · exact ⟨T, rfl, fun h => absurd h hne⟩
  set N := T.nhd ∩ T.chart hne ⁻¹' Aᶜ with hNdef
  have hN : IsOpen N :=
    (T.contMDiffOn_chart hne).continuousOn.isOpen_inter_preimage T.isOpen_nhd hA.isOpen_compl
  have hsub : T.diagram.support ∩ openCube ⊆ N := fun p hp =>
    ⟨T.support_subset_nhd hp, fun hm => disjoint_left.1 hd
      (Or.inl (Or.inl (mem_iUnion.2 ⟨hne, p, hp, rfl⟩))) hm⟩
  have hend : ∀ y, W.boundaryMap y ∉ A := fun y hy =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint _ hy)
      (show W.boundaryMap y ∈ (𝓡∂ (2 + 1)).boundary W.carrier by
        rw [← W.range_boundaryMap]; exact ⟨y, rfl⟩)
  have key : ∀ {top : Bool} {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {h : T.nhd.Nonempty}
      {F : ClosedOrientedManifold 2} {p : MarkedPoint C F}
      {c : EuclideanHalfSpace 1 × F.carrier → W.carrier},
      IsProductEnd c T.nhd (T.chart h) top a p → Continuous c →
      (∀ y, c (Manifold.halfLineMk 0, y) ∉ A) →
      IsProductEnd (C := C) c N (T.chart hne) top a p :=
    fun hp hc hy => hp.mono_off (N' := N) (φ' := T.chart hne) isCompact_empty (empty_subset _) hA
      hc hy
      fun x hx _ hxA => ⟨(⟨hx, hxA⟩ : x ∈ N), rfl⟩
  have hin := W.isLocalDiffeomorph_inCollar.contMDiff.continuous
  have hout := W.isLocalDiffeomorph_outCollar.contMDiff.continuous
  have hne' : ∀ {top : Bool} {a} {F : ClosedOrientedManifold 2} {p : MarkedPoint C F}
      {c : EuclideanHalfSpace 1 × F.carrier → W.carrier},
      IsProductEnd (C := C) c N (T.chart hne) top a p → N.Nonempty := by
    rintro top a F p c ⟨-, -, g, k, U, δ, -, haU, hδ, -, -, -, -, -, hq⟩
    exact ⟨_, (hq _ haU (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩).1⟩
  let T' : CobordismGraph (S := S) (S' := S') W :=
    { bottom := T.bottom
      top := T.top
      diagram := T.diagram
      nhd := N
      chart := fun _ => T.chart hne
      isOpen_nhd := hN
      support_subset_nhd := hsub
      contMDiffOn_chart := fun _ => (T.contMDiffOn_chart hne).mono inter_subset_left
      injOn_chart := fun _ => (T.injOn_chart hne).mono inter_subset_left
      preservesAt_chart := fun _ p hp => T.preservesAt_chart hne p hp.1
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, hpr⟩ := T.bottom_end a ha
        have := key hpr hin fun y => hend (Sum.inl y)
        exact ⟨p, hp, hne' this, this⟩
      marks_bottom := fun p hp => by
        obtain ⟨a, ha, h, hpr⟩ := T.marks_bottom p hp
        have := key hpr hin fun y => hend (Sum.inl y)
        exact ⟨a, ha, hne' this, this⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, hpr⟩ := T.top_end a ha
        have := key hpr hout fun y => hend (Sum.inr y)
        exact ⟨p, hp, hne' this, this⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, h, hpr⟩ := T.marks_top p hp
        have := key hpr hout fun y => hend (Sum.inr y)
        exact ⟨a, ha, hne' this, this⟩ }
  refine ⟨T', Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_), fun _ p hp => hp.2⟩
  · rw [T'.mem_figure_fst_iff, T.mem_figure_fst_iff]
    refine ⟨fun ⟨_, w, hw, hc, e⟩ => ⟨hne, w, hw, hc, e⟩, fun ⟨_, w, hw, hc, e⟩ => ?_⟩
    exact ⟨⟨_, hsub ⟨T.diagram.mem_support_of_mem_figure_fst hw, hc⟩⟩, w, hw, hc, e⟩
  · rw [T'.mem_figure_snd_iff, T.mem_figure_snd_iff]
    refine ⟨fun ⟨_, w, hw, e⟩ => ⟨hne, w, hw, e⟩, fun ⟨_, w, hw, e⟩ => ?_⟩
    obtain ⟨c, rfl⟩ := hw
    exact ⟨⟨_, hsub ⟨Or.inr (mem_iUnion.2 ⟨c, _, ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩,
      rfl⟩), T.diagram.plaque_mem_openCube c ((0 : ℝ), (0 : ℝ))
        ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩⟩⟩, _, ⟨c, rfl⟩, e⟩

variable {S₁ S₁' : DecoratedSurface C}

/-- **The figure of a lifted part.**  A graph whose drawing is the part of that of `T` in `K` and
whose chart lifts that of `T` has as image the part of the figure of `T` in the set to which the
chart carries `K`. -/
theorem figure_map_eq_part {V : BordismB S₁.surface S₁'.surface} {ψ : V.carrier → W.carrier}
    (T₀ : CobordismGraph (S := S₁) (S' := S₁') V) (T : CobordismGraph (S := S) (S' := S') W)
    {U : Set W.carrier} {K : Set (ℝ × ℝ × ℝ)}
    (hK : ∀ h, ∀ p ∈ T.diagram.support ∩ openCube, p ∈ K ↔ T.chart h p ∈ U)
    (hD : T₀.diagram.figure =
      ({z ∈ T.diagram.figure.1 | z.1 ∈ K}, {w ∈ T.diagram.figure.2 | ∀ q, w.1 q ∈ K}))
    (hψ : ∀ h, ∀ p ∈ T₀.nhd, MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ (T₀.chart h p))
    (hev : ∀ h₀ h, ∀ p ∈ T₀.nhd, ψ ∘ T₀.chart h₀ =ᶠ[𝓝 p] T.chart h) :
    T₀.figure.map ψ = T.figure.part U := by
  have hsq : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  have hplaque : ∀ w ∈ T.diagram.figure.2, ∀ q, w.1 q ∈ T.diagram.support ∩ openCube := by
    rintro _ ⟨c, rfl⟩ q
    exact ⟨Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, rfl⟩), T.diagram.plaque_mem_openCube c q.1 q.2⟩
  have hpush : ∀ h₀ h, ∀ w ∈ T₀.diagram.figure.1, w.1 ∈ openCube →
      (⟨ψ (pushPoint (T₀.chart h₀) w).1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ _ (pushPoint (T₀.chart h₀) w).2.1,
        mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ _ (pushPoint (T₀.chart h₀) w).2.2.1,
        w.2.2.2⟩ : Σ x : W.carrier,
          TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
        pushPoint (T.chart h) w := fun h₀ h w hw hc => by
    have hp := T₀.support_subset_nhd ⟨T₀.diagram.mem_support_of_mem_figure_fst hw, hc⟩
    exact (map_pushPoint w (hψ h₀ _ hp) (T₀.mdifferentiableAt_chart h₀ hp)).trans
      (pushPoint_congr w (hev h₀ h _ hp))
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨z', hz', rfl⟩
    obtain ⟨h₀, w, hw, hc, rfl⟩ := (T₀.mem_figure_fst_iff _).1 hz'
    have hw' : w ∈ T.diagram.figure.1 ∧ w.1 ∈ K := by rw [hD] at hw; exact hw
    have hm : w.1 ∈ T.diagram.support ∩ openCube :=
      ⟨T.diagram.mem_support_of_mem_figure_fst hw'.1, hc⟩
    let h : T.nhd.Nonempty := ⟨_, T.support_subset_nhd hm⟩
    have hin : pushPoint (T.chart h) w ∈ (T.figure.part U).1 :=
      ⟨(T.mem_figure_fst_iff _).2 ⟨h, w, hw'.1, hc, rfl⟩, (hK h _ hm).1 hw'.2⟩
    rw [← hpush h₀ h w hw hc] at hin
    exact hin
  · rintro ⟨hz, hzU⟩
    obtain ⟨h, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff _).1 hz
    have hw' : w ∈ T₀.diagram.figure.1 := by
      rw [hD]; exact ⟨hw, (hK h _ ⟨T.diagram.mem_support_of_mem_figure_fst hw, hc⟩).2 hzU⟩
    let h₀ : T₀.nhd.Nonempty :=
      ⟨_, T₀.support_subset_nhd ⟨T₀.diagram.mem_support_of_mem_figure_fst hw', hc⟩⟩
    exact ⟨_, (T₀.mem_figure_fst_iff _).2 ⟨h₀, w, hw', hc, rfl⟩, hpush h₀ h w hw' hc⟩
  · intro hz
    obtain ⟨h₀, w, hw, e, hs⟩ := (T₀.mem_figure_map_snd_iff ψ z).1 hz
    have hw' : w ∈ T.diagram.figure.2 ∧ ∀ q, w.1 q ∈ K := by rw [hD] at hw; exact hw
    let h : T.nhd.Nonempty := ⟨_, T.support_subset_nhd (hplaque w hw'.1 ⟨_, hsq⟩)⟩
    obtain ⟨c, hc⟩ := hw
    have he : ψ ∘ T₀.chart h₀ ∘ w.1 = T.chart h ∘ w.1 := funext fun q =>
      (hev h₀ h _ (T₀.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, congrArg
        (fun v : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => v.1 q) hc⟩),
          (hplaque w hw'.1 q).2⟩)).self_of_nhds
    rw [he] at hs
    refine ⟨(T.mem_figure_snd_iff z).2 ⟨h, w, hw'.1, e, hs⟩, fun q => ?_⟩
    obtain ⟨q', hq'⟩ := hs.range_eq.subset (mem_range_self (f := z.1) q)
    exact hq' ▸ (hK h _ (hplaque w hw'.1 q')).1 (hw'.2 q')
  · rintro ⟨hz, hzU⟩
    obtain ⟨h, w, hw, e, hs⟩ := (T.mem_figure_snd_iff z).1 hz
    have hwK : ∀ q, w.1 q ∈ K := fun q => by
      obtain ⟨q', hq'⟩ := hs.range_eq.superset (mem_range_self (f := T.chart h ∘ w.1) q)
      exact (hK h _ (hplaque w hw q)).2 (show T.chart h (w.1 q) ∈ U from
        by rw [show T.chart h (w.1 q) = z.1 q' from hq'.symm]; exact hzU q')
    have hw' : w ∈ T₀.diagram.figure.2 := by rw [hD]; exact ⟨hw, hwK⟩
    obtain ⟨c, hc⟩ := hw'
    have hp : ∀ q : unitSquare, w.1 q ∈ T₀.nhd := fun q => T₀.support_subset_nhd
      ⟨Or.inr (mem_iUnion.2 ⟨c, q.1, q.2, congrArg
        (fun v : (unitSquare → ℝ × ℝ × ℝ) × Arrow C => v.1 q) hc⟩), (hplaque w hw q).2⟩
    let h₀ : T₀.nhd.Nonempty := ⟨_, hp ⟨_, hsq⟩⟩
    refine (T₀.mem_figure_map_snd_iff ψ z).2 ⟨h₀, w, ⟨c, hc⟩, e, ?_⟩
    rwa [show ψ ∘ T₀.chart h₀ ∘ w.1 = T.chart h ∘ w.1 from
      funext fun q => (hev h₀ h _ (hp q)).self_of_nhds]

variable {V : BordismB S.surface S'.surface}

/-- **A pulled back graph.**  Let `ψ` carry the open set `O` diffeomorphically and keeping
orientations onto the complement of `A` and the collars onto the collars near the boundary.  A
graph with a chart off `A` is the image of a graph with a chart in `O`. -/
theorem exists_pullback [Nonempty V.carrier] {ψ : V.carrier → W.carrier} {O : Set V.carrier}
    {A : Set W.carrier}
    (hO : IsOpen O) (hl : ∀ x ∈ O, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ x)
    (hinj : InjOn ψ O) (hor : ∀ x ∈ O, V.orientation.PreservesAt W.orientation ψ x)
    (himg : ψ '' O = Aᶜ) (hOin : ∀ y, V.boundaryMap y ∈ O)
    (hin : ∀ y, ψ ∘ V.inCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] W.inCollar)
    (hout : ∀ y, ψ ∘ V.outCollar =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] W.outCollar)
    (T : CobordismGraph (S := S) (S' := S') W) (hT : ∀ h, ∀ p ∈ T.nhd, T.chart h p ∉ A) :
    ∃ T₀ : CobordismGraph (S := S) (S' := S') V, T₀.figure.map ψ = T.figure ∧
      T₀.diagram.figure = T.diagram.figure ∧
      ∀ h, ∀ p ∈ T₀.nhd, T₀.chart h p ∈ O := by
  set g := invFunOn ψ O
  have hgO : ∀ x ∉ A, g x ∈ O ∧ ψ (g x) = x := fun x hx =>
    have hx' : ∃ y ∈ O, ψ y = x := himg.ge hx
    ⟨invFunOn_mem hx', invFunOn_eq hx'⟩
  have hgl : ∀ x ∉ A, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ g x := fun x hx =>
    (invFunOn_spec hO hl hinj hor (himg.ge hx)).1
  have hgor : ∀ x ∉ A, W.orientation.PreservesAt V.orientation g x := fun x hx =>
    (invFunOn_spec hO hl hinj hor (himg.ge hx)).2
  have hTd : ∀ h, ∀ p ∈ T.nhd, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) p :=
    fun h p hp => T.mdifferentiableAt_chart h hp
  have band : ∀ {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → V.carrier}
      {c' : EuclideanHalfSpace 1 × F.carrier → W.carrier}, Continuous c →
      (∀ y, c (Manifold.halfLineMk 0, y) ∈ O) →
      (∀ y, ψ ∘ c =ᶠ[𝓝 (Manifold.halfLineMk 0, y)] c') →
      ∃ ε : ℝ, 0 < ε ∧ ∀ q : EuclideanHalfSpace 1 × F.carrier, q.1.1 0 < ε → g (c' q) = c q :=
    fun {F c c'} hc hy h => exists_band_eq fun y => by
      filter_upwards [h y, hc.continuousAt.preimage_mem_nhds (hO.mem_nhds (hy y))] with q hq hqO
      show g (c' q) = c q
      rw [← hq]
      exact hinj.leftInvOn_invFunOn hqO
  obtain ⟨ε₁, hε₁, hg₁⟩ := band V.isLocalDiffeomorph_inCollar.contMDiff.continuous
    (fun y => hOin (Sum.inl y)) hin
  obtain ⟨ε₂, hε₂, hg₂⟩ := band V.isLocalDiffeomorph_outCollar.contMDiff.continuous
    (fun y => hOin (Sum.inr y)) hout
  let T₀ : CobordismGraph (S := S) (S' := S') V :=
    { bottom := T.bottom
      top := T.top
      diagram := T.diagram
      nhd := T.nhd
      chart := fun h => g ∘ T.chart h
      isOpen_nhd := T.isOpen_nhd
      support_subset_nhd := T.support_subset_nhd
      contMDiffOn_chart := fun h p hp => ((hgl _ (hT h p hp)).contMDiffAt.comp p
        ((T.contMDiffOn_chart h).contMDiffAt (T.isOpen_nhd.mem_nhds hp))).contMDiffWithinAt
      injOn_chart := fun h p hp q hq e => T.injOn_chart h hp hq (by
        rw [← (hgO _ (hT h p hp)).2, ← (hgO _ (hT h q hq)).2]
        exact congrArg ψ e)
      preservesAt_chart := fun h p hp => (hgor _ (hT h p hp)).comp (T.preservesAt_chart h p hp)
        ((hgl _ (hT h p hp)).mdifferentiableAt (by simp)) (hTd h p hp)
      bottom_end := fun a ha => by
        obtain ⟨p, hp, h, hpr⟩ := T.bottom_end a ha
        exact ⟨p, hp, h, hpr.comp g hε₁ hg₁⟩
      marks_bottom := fun p hp => by
        obtain ⟨a, ha, h, hpr⟩ := T.marks_bottom p hp
        exact ⟨a, ha, h, hpr.comp g hε₁ hg₁⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, h, hpr⟩ := T.top_end a ha
        exact ⟨p, hp, h, hpr.comp g hε₂ hg₂⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, h, hpr⟩ := T.marks_top p hp
        exact ⟨a, ha, h, hpr.comp g hε₂ hg₂⟩ }
  have hev : ∀ h, ∀ p ∈ T.nhd, ψ ∘ (g ∘ T.chart h) =ᶠ[𝓝 p] T.chart h := fun h p hp =>
    eventually_of_mem (T.isOpen_nhd.mem_nhds hp) fun q hq => (hgO _ (hT h q hq)).2
  refine ⟨T₀, ?_, rfl, fun h p hp => (hgO _ (hT h p hp)).1⟩
  rw [figure_map_eq_part T₀ T (U := univ) (K := univ) (fun _ _ _ => iff_of_true trivial trivial)
    (by simp [T₀])
    (fun h p hp => (hl _ (hgO _ (hT h p hp)).1).mdifferentiableAt (by simp))
    fun _ h p hp => hev h p hp, BordismFigure.part_univ]

end SkeinStructure.GraphBasis

end
