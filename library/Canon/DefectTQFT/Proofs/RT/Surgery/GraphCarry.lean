/-
Graphs carried by a map that is a local diffeomorphism about them.
-/
import Canon.DGGPR.Proofs.LawsHold.Support
import Canon.DGGPR.Proofs.LawsHold.SupportClosed
import Canon.DGGPR.Proofs.Local.Redraw

/-!
# Carried graphs

A map of bordisms which near a graph is an injective orientation-preserving local diffeomorphism
and near the ends carries collar to collar carries the graph to a graph.

## Main results

* `DefectTQFT.RT.exists_collar_avoiding`: a compact set of interior points is off thin collars.
* `DefectTQFT.RT.exists_graphCarry`: the carried graph.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold BordismB DGGPR
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.RT

/-- Thin collars miss a compact set of interior points. -/
theorem exists_collar_avoiding {M N : ClosedOrientedManifold 2} {W : BordismB M N}
    {K : Set W.carrier} (hK : IsCompact K) (hKi : K ⊆ (𝓡∂ (2 + 1)).interior W.carrier) :
    ∃ ε : ℝ, 0 < ε ∧ (∀ q : EuclideanHalfSpace 1 × M.carrier, q.1.1 0 < ε → W.inCollar q ∉ K) ∧
      ∀ q : EuclideanHalfSpace 1 × N.carrier, q.1.1 0 < ε → W.outCollar q ∉ K := by
  have key : ∀ {F : ClosedOrientedManifold 2} (c : EuclideanHalfSpace 1 × F.carrier → W.carrier),
      Continuous c → (∀ y, c (halfLineMk 0, y) ∈ (𝓡∂ (2 + 1)).boundary W.carrier) →
      ∀ᶠ u in 𝓝 (0 : ℝ), ∀ y ∈ (univ : Set F.carrier), c (halfLineMk u, y) ∉ K := by
    intro F c hc hb
    refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
    refine (show Continuous fun q : ℝ × F.carrier => c (halfLineMk q.1, q.2) from
      hc.comp ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd)).continuousAt
      |>.eventually_mem (hK.isClosed.isOpen_compl.mem_nhds fun hy => ?_)
    have hint := hKi hy
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint (hb y)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    ((key W.inCollar W.isLocalDiffeomorph_inCollar.contMDiff.continuous
      fun y => W.boundary_eq.symm ▸ Or.inl ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩).and
    (key W.outCollar W.isLocalDiffeomorph_outCollar.contMDiff.continuous
      fun y => W.boundary_eq.symm ▸ Or.inr ⟨_, halfLineCoord_mk_of_nonneg le_rfl, rfl⟩))
  have hu : ∀ u : EuclideanHalfSpace 1, u.1 0 < ε → halfLineCoord u ∈ Metric.ball (0 : ℝ) ε :=
    fun u hu => by
      rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg (halfLineCoord_nonneg _)]
      exact hu
  exact ⟨ε, hε, fun q hq => by simpa [halfLineMk_coord] using (hball (hu _ hq)).1 q.2 (mem_univ _),
    fun q hq => by simpa [halfLineMk_coord] using (hball (hu _ hq)).2 q.2 (mem_univ _)⟩

variable {C : Type u}

/-- A product end carried by a map. -/
theorem isProductEnd_carry {F : ClosedOrientedManifold 2} {X Y : Type*}
    {c : EuclideanHalfSpace 1 × F.carrier → X} {c' : EuclideanHalfSpace 1 × F.carrier → Y}
    {N N' : Set (ℝ × ℝ × ℝ)} {φ : ℝ × ℝ × ℝ → X} {top : Bool}
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} {p : MarkedPoint C F}
    (h : IsProductEnd c N φ top a p) {U : Set X} (j : X → Y) {ε : ℝ} (hε : 0 < ε)
    (hj : ∀ q : EuclideanHalfSpace 1 × F.carrier, q.1.1 0 < ε → c q ∈ U ∧ j (c q) = c' q)
    (hN' : ∀ x ∈ N, φ x ∈ U → x ∈ N') :
    IsProductEnd c' N' (j ∘ φ) top a p ∧ N'.Nonempty := by
  obtain ⟨hc, hs, g, k, V, δ, hV, haV, hδ, hk, hk01, hklim, hg, hdg, hq⟩ := h
  have key : ∀ q ∈ V, ∀ u ∈ Ioo (0 : ℝ) (min δ ε),
      ((q.1, q.2, k u) : ℝ × ℝ × ℝ) ∈ N' ∧
        (j ∘ φ) (q.1, q.2, k u) = c' (Manifold.halfLineMk u, g q) := by
    intro q hqV u hu
    obtain ⟨hm, he⟩ := hq q hqV u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
    have hu' : (Manifold.halfLineMk u).1 0 < ε := by
      rw [show (Manifold.halfLineMk u).1 0 = max u 0 from Manifold.halfLineCoord_mk u,
        max_eq_left hu.1.le]
      exact hu.2.trans_le (min_le_right _ _)
    obtain ⟨h1, h2⟩ := hj (Manifold.halfLineMk u, g q) hu'
    exact ⟨hN' _ hm (he ▸ h1), (congrArg j he).trans h2⟩
  have hm : min δ ε / 2 ∈ Ioo (0 : ℝ) (min δ ε) :=
    ⟨half_pos (lt_min hδ hε), half_lt_self (lt_min hδ hε)⟩
  exact ⟨⟨hc, hs, g, k, V, min δ ε, hV, haV, lt_min hδ hε,
    hk.mono (Ioo_subset_Ioo_right (min_le_left _ _)),
    fun u hu => hk01 u ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩, hklim, hg, hdg, key⟩,
    ⟨_, (key _ haV _ hm).1⟩⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {P Q : DecoratedSurface C} {W W' : BordismB P.surface Q.surface}

/-- **The carried graph.** -/
theorem exists_graphCarry (T : CobordismGraph (S := P) (S' := Q) W) {j : W.carrier → W'.carrier}
    {U : Set W.carrier} (hU : IsOpen U)
    (hj : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ j x)
    (hjo : ∀ x ∈ U, W.orientation.PreservesAt W'.orientation j x) (hinj : InjOn j U)
    (hsup : T.support ⊆ U) {ε : ℝ} (hε : 0 < ε)
    (hin : ∀ q : EuclideanHalfSpace 1 × P.surface.carrier, q.1.1 0 < ε →
      W.inCollar q ∈ U ∧ j (W.inCollar q) = W'.inCollar q)
    (hout : ∀ q : EuclideanHalfSpace 1 × Q.surface.carrier, q.1.1 0 < ε →
      W.outCollar q ∈ U ∧ j (W.outCollar q) = W'.outCollar q) :
    ∃ T' : CobordismGraph (S := P) (S' := Q) W',
      T'.figure = T.figure.map j ∧ ∀ h, ∀ p ∈ T'.nhd, T'.chart h p ∈ j '' U := by
  let N : Set (ℝ × ℝ × ℝ) := {p ∈ T.nhd | ∀ h, T.chart h p ∈ U}
  have hN : IsOpen N := by
    by_cases h : T.nhd.Nonempty
    · rw [show N = T.nhd ∩ T.chart h ⁻¹' U from
        Set.ext fun p => ⟨fun hp => ⟨hp.1, hp.2 h⟩, fun hp => ⟨hp.1, fun _ => hp.2⟩⟩]
      exact (T.contMDiffOn_chart h).continuousOn.isOpen_inter_preimage T.isOpen_nhd hU
    · rw [show N = ∅ from eq_empty_of_forall_notMem fun p hp => h ⟨p, hp.1⟩]
      exact isOpen_empty
  have hne : N.Nonempty → T.nhd.Nonempty := fun h => h.mono (sep_subset _ _)
  have hsupN : ∀ p ∈ T.diagram.support ∩ openCube, p ∈ N := fun p hp =>
    ⟨T.support_subset_nhd hp, fun h =>
      hsup (Or.inl (Or.inl (mem_iUnion.2 ⟨h, mem_image_of_mem _ hp⟩)))⟩
  have hend : ∀ {F : ClosedOrientedManifold 2} {c : EuclideanHalfSpace 1 × F.carrier → W.carrier}
      {c' : EuclideanHalfSpace 1 × F.carrier → W'.carrier} {top : Bool} {a} {p : MarkedPoint C F}
      {h : T.nhd.Nonempty}, IsProductEnd c T.nhd (T.chart h) top a p →
      (∀ q : EuclideanHalfSpace 1 × F.carrier, q.1.1 0 < ε → c q ∈ U ∧ j (c q) = c' q) →
      ∃ h' : N.Nonempty, IsProductEnd c' N (j ∘ T.chart (hne h')) top a p :=
    fun he hc => by
      obtain ⟨h1, h2⟩ := isProductEnd_carry (N' := N) he j hε hc fun x hx hx' => ⟨hx, fun _ => hx'⟩
      exact ⟨h2, h1⟩
  let T' : CobordismGraph (S := P) (S' := Q) W' :=
    { bottom := T.bottom
      top := T.top
      diagram := T.diagram
      nhd := N
      chart := fun h => j ∘ T.chart (hne h)
      isOpen_nhd := hN
      support_subset_nhd := hsupN
      contMDiffOn_chart := fun h p hp => ((hj _ (hp.2 _)).contMDiffAt.comp p
        ((T.contMDiffOn_chart (hne h)).contMDiffAt
          (T.isOpen_nhd.mem_nhds hp.1))).contMDiffWithinAt
      injOn_chart := fun h p hp q hq e =>
        T.injOn_chart (hne h) hp.1 hq.1 (hinj (hp.2 _) (hq.2 _) e)
      preservesAt_chart := fun h p hp => (hjo _ (hp.2 _)).comp
        (T.preservesAt_chart (hne h) p hp.1) ((hj _ (hp.2 _)).mdifferentiableAt (by simp))
        (T.mdifferentiableAt_chart _ hp.1)
      bottom_end := fun a ha => by
        obtain ⟨p, hp, _, he⟩ := T.bottom_end a ha
        exact ⟨p, hp, hend he hin⟩
      marks_bottom := fun p hp => by
        obtain ⟨a, ha, _, he⟩ := T.marks_bottom p hp
        exact ⟨a, ha, hend he hin⟩
      top_end := fun a ha => by
        obtain ⟨p, hp, _, he⟩ := T.top_end a ha
        exact ⟨p, hp, hend he hout⟩
      marks_top := fun p hp => by
        obtain ⟨a, ha, _, he⟩ := T.marks_top p hp
        exact ⟨a, ha, hend he hout⟩ }
  refine ⟨T', Prod.ext (Set.ext fun z => ?_) (Set.ext fun z => ?_),
    fun h p hp => ⟨_, hp.2 (hne h), rfl⟩⟩
  · have key : ∀ h : T.nhd.Nonempty, ∀ w ∈ T.diagram.figure.1, w.1 ∈ openCube →
        w.1 ∈ N ∧ (⟨j (T.chart h w.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (T.chart h w.1)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w.1 w.2.1),
          mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j (T.chart h w.1)
            (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (T.chart h) w.1 w.2.2.1), w.2.2.2⟩ :
          Σ x : W'.carrier, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C) =
          pushPoint (j ∘ T.chart h) w := by
      intro h w hw hc
      have hm : w.1 ∈ N :=
        hsupN _ ⟨T.diagram.support_eq_figure.ge (Or.inl (mem_image_of_mem _ hw)), hc⟩
      exact ⟨hm, map_pushPoint w ((hj _ (hm.2 h)).mdifferentiableAt (by simp))
        (T.mdifferentiableAt_chart h hm.1)⟩
    rw [T'.mem_figure_fst_iff]
    constructor
    · rintro ⟨h, w, hw, hc, rfl⟩
      exact ⟨_, (T.mem_figure_fst_iff _).2 ⟨hne h, w, hw, hc, rfl⟩, (key (hne h) w hw hc).2⟩
    · rintro ⟨z₀, hz₀, rfl⟩
      obtain ⟨h, w, hw, hc, rfl⟩ := (T.mem_figure_fst_iff z₀).1 hz₀
      exact ⟨⟨_, (key h w hw hc).1⟩, w, hw, hc, (key h w hw hc).2.symm⟩
  · rw [T'.mem_figure_snd_iff, T.mem_figure_map_snd_iff]
    constructor
    · rintro ⟨h, w, hw, he, hs⟩
      exact ⟨hne h, w, hw, he, hs⟩
    · rintro ⟨h, w, ⟨c, rfl⟩, he, hs⟩
      have h00 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := ⟨left_mem_Icc.2 zero_le_one,
        left_mem_Icc.2 zero_le_one⟩
      exact ⟨⟨_, hsupN _ ⟨T.diagram.plaque_mem_support c h00,
        T.diagram.plaque_mem_openCube c _ h00⟩⟩, _, ⟨c, rfl⟩, he, hs⟩

end DefectTQFT.RT

end
